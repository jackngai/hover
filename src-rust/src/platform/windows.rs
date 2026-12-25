mod rules;

use super::*;
use crate::guard::{private_frame, private_window};
use ::windows::{
    core::{w, Interface, PCWSTR, PWSTR},
    Graphics::Imaging::{BitmapPixelFormat, SoftwareBitmap},
    Media::Ocr::OcrEngine,
    Storage::Streams::DataWriter,
    Win32::{
        Foundation::{CloseHandle, HINSTANCE, HMODULE, HWND, LPARAM, LRESULT, POINT, RECT, WPARAM},
        Graphics::{
            Direct3D::D3D_DRIVER_TYPE_HARDWARE,
            Direct3D11::*,
            Dwm::{DwmGetWindowAttribute, DWMWA_CLOAKED, DWMWA_EXTENDED_FRAME_BOUNDS},
            Dxgi::*,
        },
        System::{Com::*, LibraryLoader::GetModuleHandleW, Threading::*},
        UI::{Accessibility::*, Input::KeyboardAndMouse::*, WindowsAndMessaging::*},
    },
};
use anyhow::{bail, Context};
use base64::{engine::general_purpose::STANDARD, Engine};
use image::{codecs::jpeg::JpegEncoder, RgbImage};
use std::{
    mem::size_of,
    sync::{
        atomic::{AtomicBool, Ordering},
        OnceLock,
    },
    thread,
    time::{Duration, Instant},
};

/// How long Windows may take to move focus from one window to another.
const FOCUS_SETTLE: Duration = Duration::from_millis(500);
/// How many controls and pieces of text one scan reads.
const MAX_ELEMENTS: usize = 2000;

static LOCK: OnceLock<Arc<Interlock>> = OnceLock::new();
static RUNNING: AtomicBool = AtomicBool::new(false);
static ESC_HELD: AtomicBool = AtomicBool::new(false);
const TAG: usize = 0x52444658;
pub(crate) fn region() -> String {
    ::windows::Globalization::GeographicRegion::new()
        .and_then(|r| r.CodeTwoLetter())
        .map(|code| code.to_string_lossy())
        .unwrap_or_default()
}
#[derive(Default)]
pub struct Native;
fn hwnd(w: &WindowInfo) -> HWND {
    HWND(w.id as usize as *mut _)
}
fn control(kind: UIA_CONTROLTYPE_ID) -> rules::Control {
    if kind == UIA_EditControlTypeId {
        rules::Control::Edit
    } else if kind == UIA_ComboBoxControlTypeId {
        rules::Control::ComboBox
    } else if kind == UIA_DocumentControlTypeId {
        rules::Control::Document
    } else {
        rules::Control::Other
    }
}
/// Whether the value of a document can be written. Only a document needs the
/// extra request: edit boxes and combo boxes take text whatever it says.
unsafe fn read_only(e: &IUIAutomationElement, kind: rules::Control) -> Option<bool> {
    (kind == rules::Control::Document)
        .then(|| e.GetCurrentPatternAs::<IUIAutomationValuePattern>(UIA_ValuePatternId))?
        .and_then(|p| p.CurrentIsReadOnly())
        .ok()
        .map(|b| b.as_bool())
}
fn rect(r: RECT) -> Rect {
    Rect {
        x: r.left as f64,
        y: r.top as f64,
        w: (r.right - r.left) as f64,
        h: (r.bottom - r.top) as f64,
    }
}
/// The visible frame of a window. `GetWindowRect` includes an invisible
/// resize border, which puts a maximized window a few pixels off its display.
unsafe fn frame_rect(w: HWND) -> Option<RECT> {
    let mut r = RECT::default();
    if DwmGetWindowAttribute(
        w,
        DWMWA_EXTENDED_FRAME_BOUNDS,
        (&mut r as *mut RECT).cast(),
        size_of::<RECT>() as u32,
    )
    .is_ok()
        && r.right > r.left
        && r.bottom > r.top
    {
        return Some(r);
    }
    GetWindowRect(w, &mut r).is_ok().then_some(r)
}
/// Cloaked windows (other virtual desktops, suspended store apps) are listed
/// as visible but draw nothing.
unsafe fn cloaked(w: HWND) -> bool {
    let mut state = 0u32;
    DwmGetWindowAttribute(
        w,
        DWMWA_CLOAKED,
        (&mut state as *mut u32).cast(),
        size_of::<u32>() as u32,
    )
    .is_ok()
        && state != 0
}
unsafe fn click_through(w: HWND) -> bool {
    let style = GetWindowLongW(w, GWL_EXSTYLE) as u32;
    style & WS_EX_TRANSPARENT.0 != 0 && style & WS_EX_LAYERED.0 != 0
}
unsafe fn pid(w: HWND) -> u32 {
    let mut p = 0;
    GetWindowThreadProcessId(w, Some(&mut p));
    p
}
unsafe fn process_name(id: u32) -> Option<String> {
    let mut buf = [0u16; 2048];
    let mut len = buf.len() as u32;
    let h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, false, id).ok()?;
    let ok = QueryFullProcessImageNameW(h, PROCESS_NAME_WIN32, PWSTR(buf.as_mut_ptr()), &mut len);
    let _ = CloseHandle(h);
    ok.ok()?;
    let path = String::from_utf16_lossy(&buf[..len as usize]);
    Some(path.rsplit('\\').next().unwrap_or("Application").to_owned())
}
unsafe fn class_name(w: HWND) -> String {
    let mut buf = [0u16; 256];
    let len = GetClassNameW(w, &mut buf);
    String::from_utf16_lossy(&buf[..len as usize])
}
unsafe fn owner(w: HWND) -> String {
    let id = pid(w);
    let Some(name) = process_name(id) else {
        return class_name(w);
    };
    if rules::hosts_store_apps(&name) {
        // The app itself is a child window that belongs to its own process.
        let app = FindWindowExW(Some(w), None, w!("Windows.UI.Core.CoreWindow"), None)
            .ok()
            .map(|child| pid(child))
            .filter(|child| *child != 0 && *child != id)
            .and_then(|child| process_name(child));
        return app.unwrap_or(name);
    }
    name
}
unsafe fn foreground() -> Result<WindowInfo> {
    front_window(None)
}
/// The window in use, or the one behind Hover while Hover has focus.
/// `expected` still counts when it is always on top, unless an ordinary
/// window is above it.
unsafe fn front_window(expected: Option<HWND>) -> Result<WindowInfo> {
    let mut w = GetForegroundWindow();
    let mut spare = None;
    for step in 0..512 {
        let id = pid(w);
        if id != 0 && id != GetCurrentProcessId() && IsWindowVisible(w).as_bool() {
            if let Some(r) = frame_rect(w).map(rect) {
                let style = GetWindowLongW(w, GWL_EXSTYLE) as u32;
                let choice = rules::choose(
                    &rules::Surface {
                        own: false,
                        visible: true,
                        minimized: IsIconic(w).as_bool(),
                        cloaked: cloaked(w),
                        click_through: click_through(w),
                        helper: style & (WS_EX_TOOLWINDOW.0 | WS_EX_NOACTIVATE.0) != 0,
                        topmost: style & WS_EX_TOPMOST.0 != 0,
                        class: &class_name(w),
                        width: r.w,
                        height: r.h,
                    },
                    step == 0 || expected == Some(w),
                );
                let info = || {
                    let mut buf = [0; 1024];
                    let count = GetWindowTextW(w, &mut buf);
                    WindowInfo {
                        id: w.0 as u64,
                        pid: id,
                        title: String::from_utf16_lossy(&buf[..count as usize]),
                        app: owner(w),
                        bounds: r,
                    }
                };
                match choice {
                    rules::Choice::Take => return Ok(info()),
                    rules::Choice::Spare if spare.is_none() => spare = Some(info()),
                    _ => {}
                }
            }
        }
        let Ok(next) = GetWindow(w, GW_HWNDNEXT) else {
            break;
        };
        w = next;
    }
    spare.context("Choose an application window")
}
struct Apartment {
    owned: bool,
}
impl Apartment {
    unsafe fn open() -> Result<Self> {
        Self::enter(COINIT_MULTITHREADED)
    }
    unsafe fn enter(kind: COINIT) -> Result<Self> {
        let hr = CoInitializeEx(None, kind);
        if hr.is_ok() {
            Ok(Self { owned: true })
        } else if hr == ::windows::Win32::Foundation::RPC_E_CHANGED_MODE {
            Ok(Self { owned: false })
        } else {
            Err(anyhow::anyhow!(hr.message()))
        }
    }
}
impl Drop for Apartment {
    fn drop(&mut self) {
        if self.owned {
            unsafe { CoUninitialize() }
        }
    }
}

// Read only the visible browser document in the pinned foreground window.
// Address fields can contain an unsubmitted draft. Never use one as proof.
unsafe fn browser_document(win: &WindowInfo) -> Result<String> {
    let _init = Apartment::open()?;
    let api: IUIAutomation = CoCreateInstance(&CUIAutomation, None, CLSCTX_INPROC_SERVER)?;
    let root = api.ElementFromHandle(hwnd(win))?;
    let walker = api.ControlViewWalker()?;
    let start = Instant::now();
    let mut queue = std::collections::VecDeque::from([root]);
    let mut remaining = 320;
    while let Some(e) = queue.pop_front() {
        if start.elapsed() > Duration::from_millis(220) {
            break;
        }
        let Ok(kind) = e.CurrentControlType() else {
            continue;
        };
        if kind == UIA_DocumentControlTypeId {
            if e.CurrentIsOffscreen()?.as_bool()
                || !rect(e.CurrentBoundingRectangle()?).contains(win.bounds.center())
            {
                continue;
            }
            let value = e
                .GetCurrentPatternAs::<IUIAutomationValuePattern>(UIA_ValuePatternId)
                .and_then(|p| p.CurrentValue())
                .or_else(|_| {
                    e.GetCurrentPatternAs::<IUIAutomationLegacyIAccessiblePattern>(
                        UIA_LegacyIAccessiblePatternId,
                    )?
                    .CurrentValue()
                })?
                .to_string();
            ensure!(
                GetForegroundWindow() == hwnd(win) && pid(hwnd(win)) == win.pid,
                "Focus changed"
            );
            if value.starts_with("https://") || value.starts_with("http://") {
                return Ok(value);
            }
            break;
        }
        if [
            UIA_ToolBarControlTypeId,
            UIA_TabItemControlTypeId,
            UIA_MenuControlTypeId,
            UIA_ButtonControlTypeId,
            UIA_EditControlTypeId,
            UIA_ComboBoxControlTypeId,
        ]
        .contains(&kind)
        {
            continue;
        }
        let mut next = walker.GetFirstChildElement(&e);
        while let Ok(child) = next {
            if remaining == 0 || start.elapsed() > Duration::from_millis(220) {
                break;
            }
            remaining -= 1;
            next = walker.GetNextSiblingElement(&child);
            queue.push_back(child);
        }
    }
    Ok(String::new())
}

unsafe fn scan(win: &WindowInfo) -> Result<Frame> {
    rules::reread(
        |e: &anyhow::Error| {
            e.downcast_ref::<::windows::core::Error>()
                .is_some_and(|e| e.code().0 as u32 == UIA_E_ELEMENTNOTAVAILABLE)
        },
        || scan_once(win),
    )
}
/// Chromium has not published the page in this window yet.
unsafe fn page_pending(f: &Frame) -> bool {
    let controls = f.targets.iter().map(|t| t.rect);
    let text = f.spans.iter().map(|s| s.rect);
    !f.restricted
        && rules::page_pending(
            &class_name(hwnd(&f.window)),
            f.document,
            controls.chain(text).filter(|r| Some(*r) != f.document),
        )
}
/// Whether this is the first look at a process, which is the only time worth
/// waiting for its page.
fn first_look(id: u32) -> bool {
    static SEEN: std::sync::Mutex<Vec<u32>> = std::sync::Mutex::new(Vec::new());
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    let new = !seen.contains(&id);
    if new {
        seen.push(id);
    }
    new
}
unsafe fn scan_once(win: &WindowInfo) -> Result<Frame> {
    let _init = Apartment::open()?;
    let now = Instant::now();
    let api: IUIAutomation = CoCreateInstance(&CUIAutomation, None, CLSCTX_INPROC_SERVER)?;
    let root = api.ElementFromHandle(hwnd(win))?;
    // Read every property in one request. A separate call for each control is
    // slow, and fails for a control that disappears in between.
    let cache = api.CreateCacheRequest()?;
    for property in [
        UIA_IsPasswordPropertyId,
        UIA_ControlTypePropertyId,
        UIA_NamePropertyId,
        UIA_BoundingRectanglePropertyId,
        UIA_IsEnabledPropertyId,
        UIA_IsOffscreenPropertyId,
    ] {
        cache.AddProperty(property)?;
    }
    let elements =
        root.FindAllBuildCache(TreeScope_Descendants, &api.CreateTrueCondition()?, &cache)?;
    let mut f = Frame {
        window: win.clone(),
        source: "UI Automation".into(),
        ..Default::default()
    };
    // Every control is checked for a password, including those past the limit
    // and those scrolled out of view.
    let mut found = Vec::new();
    let mut offscreen = Vec::new();
    for i in 0..elements.Length()? {
        let Ok(e) = elements.GetElement(i) else {
            f.restricted = true;
            continue;
        };
        if e.CachedIsPassword().ok().is_none_or(|b| b.as_bool()) {
            f.restricted = true;
            continue;
        }
        offscreen.push(e.CachedIsOffscreen().is_ok_and(|b| b.as_bool()));
        found.push(e);
    }
    let (order, partial) = rules::reading_order(&offscreen, MAX_ELEMENTS);
    for (position, i) in order.into_iter().enumerate() {
        let e = &found[i];
        if position >= MAX_ELEMENTS {
            // Too much to describe, but planted instructions still count.
            let name = e.CachedName().unwrap_or_default().to_string();
            if crate::guard::injected(&name) {
                f.spans.push(Span {
                    text: short(&name, 1600),
                    rect: rect(e.CachedBoundingRectangle().unwrap_or_default()),
                });
            }
            continue;
        }
        let kind = e.CachedControlType().unwrap_or_default();
        let name = e.CachedName().unwrap_or_default().to_string();
        let b = rect(e.CachedBoundingRectangle().unwrap_or_default());
        let inside = b.valid() && win.bounds.contains(b.center());
        if f.document.is_none() && kind == UIA_DocumentControlTypeId && inside {
            f.document = Some(b);
        }
        let class = control(kind);
        // Only a document on screen inside the window is worth the extra request.
        let writable = if inside && !offscreen[i] {
            read_only(e, class)
        } else {
            None
        };
        let edit = rules::takes_text(class, writable);
        if edit && inside {
            if let Ok(field) =
                e.GetCurrentPatternAs::<IUIAutomationValuePattern>(UIA_ValuePatternId)
            {
                if let Ok(value) = field.CurrentValue() {
                    f.field_values.push(short(&value.to_string(), 1600));
                }
            }
        }
        let interactive = edit
            || [
                UIA_ButtonControlTypeId,
                UIA_RadioButtonControlTypeId,
                UIA_ListItemControlTypeId,
                UIA_HyperlinkControlTypeId,
                UIA_TreeItemControlTypeId,
                UIA_SplitButtonControlTypeId,
                UIA_TabItemControlTypeId,
                UIA_CheckBoxControlTypeId,
                UIA_MenuItemControlTypeId,
                UIA_SliderControlTypeId,
            ]
            .contains(&kind);
        if interactive
            && b.valid()
            && win.bounds.contains(b.center())
            && e.CachedIsEnabled().is_ok_and(|b| b.as_bool())
            && !offscreen[i]
        {
            let role = if edit {
                rules::text_role(class)
            } else if kind == UIA_HyperlinkControlTypeId {
                "link"
            } else {
                "button"
            };
            f.targets.push(Target {
                role: role.into(),
                label: if name.is_empty() && edit {
                    "Text field".into()
                } else {
                    short(&name, 420)
                },
                rect: b,
                editable: edit,
                ..Default::default()
            })
        } else if !name.is_empty() {
            f.spans.push(Span {
                text: short(&name, 1600),
                rect: b,
            });
        }
    }
    if partial {
        f.source.push_str(" (partial)")
    }
    f.clocks.ax_scan = elapsed(now);
    Ok(f)
}

struct FrameLease(IDXGIOutputDuplication);
impl Drop for FrameLease {
    fn drop(&mut self) {
        unsafe {
            let _ = self.0.ReleaseFrame();
        }
    }
}
unsafe fn picture(win: &WindowInfo) -> Result<(Vec<u8>, i32, i32)> {
    // Refuse a crop if a foreign window is above the target. The app's own windows
    // are excluded with display affinity when they are created.
    let mut w = GetTopWindow(None)?;
    for _ in 0..256 {
        if w == hwnd(win) {
            break;
        }
        if pid(w) != GetCurrentProcessId() {
            if let Some(other) = frame_rect(w) {
                ensure!(
                    !covers(
                        rect(other),
                        win.bounds,
                        IsWindowVisible(w).as_bool() && !IsIconic(w).as_bool(),
                        cloaked(w),
                        click_through(w),
                    ),
                    "Move covering windows away before screen capture"
                );
            }
        }
        w = GetWindow(w, GW_HWNDNEXT)?;
    }
    ensure!(w == hwnd(win), "Target unavailable");
    let mut device = None;
    let mut ctx = None;
    D3D11CreateDevice(
        None,
        D3D_DRIVER_TYPE_HARDWARE,
        HMODULE::default(),
        D3D11_CREATE_DEVICE_BGRA_SUPPORT,
        None,
        D3D11_SDK_VERSION,
        Some(&mut device),
        None,
        Some(&mut ctx),
    )?;
    let dev = device.context("No graphics device")?;
    let ctx = ctx.context("No graphics context")?;
    let adapter = dev.cast::<IDXGIDevice>()?.GetAdapter()?;
    let b = win.bounds;
    for index in 0..16 {
        let Ok(output) = adapter.EnumOutputs(index) else {
            break;
        };
        let desc = output.GetDesc()?;
        let screen = rect(desc.DesktopCoordinates);
        if !screen.contains(b.center()) {
            continue;
        }
        let (left, top, width, height) =
            capture_crop(b, screen).context("Keep the target window on one display")?;
        let duplication = output.cast::<IDXGIOutput1>()?.DuplicateOutput(&dev)?;
        let mut info = DXGI_OUTDUPL_FRAME_INFO::default();
        let mut res = None;
        duplication.AcquireNextFrame(480, &mut info, &mut res)?;
        let _lease = FrameLease(duplication);
        let src: ID3D11Texture2D = res.context("No desktop frame")?.cast()?;
        let mut td = D3D11_TEXTURE2D_DESC::default();
        src.GetDesc(&mut td);
        ensure!(
            td.Width == screen.w as u32 && td.Height == screen.h as u32,
            "Unsupported display rotation"
        );
        td.Width = width as u32;
        td.Height = height as u32;
        td.Usage = D3D11_USAGE_STAGING;
        td.CPUAccessFlags = D3D11_CPU_ACCESS_READ.0 as u32;
        td.BindFlags = 0;
        td.MiscFlags = 0;
        let mut sm = None;
        dev.CreateTexture2D(&td, None, Some(&mut sm))?;
        let dst = sm.context("Missing staging surface")?;
        let region = D3D11_BOX {
            left: left as u32,
            top: top as u32,
            front: 0,
            right: (left + width) as u32,
            bottom: (top + height) as u32,
            back: 1,
        };
        ctx.CopySubresourceRegion(&dst, 0, 0, 0, 0, &src, 0, Some(&region));
        let mut map = D3D11_MAPPED_SUBRESOURCE::default();
        ctx.Map(&dst, 0, D3D11_MAP_READ, 0, Some(&mut map))?;
        let mut pixels = Vec::with_capacity(width as usize * height as usize * 4);
        for y in 0..height as usize {
            let ptr = map.pData.cast::<u8>().add(y * map.RowPitch as usize);
            pixels.extend_from_slice(std::slice::from_raw_parts(ptr, width as usize * 4));
        }
        ctx.Unmap(&dst, 0);
        return Ok((pixels, width, height));
    }
    bail!("Display unavailable")
}
fn ocr(f: &mut Frame, bytes: &[u8], w: i32, h: i32) -> Result<()> {
    let _com = unsafe { Apartment::open()? };
    // The reader refuses a picture larger than its own limit.
    let scale = rules::shrink(w as u32, h as u32, OcrEngine::MaxImageDimension()?);
    let small;
    let (bytes, w, h) = if scale < 1. {
        let full = image::RgbaImage::from_raw(w as u32, h as u32, bytes.to_vec())
            .context("Invalid texture")?;
        let (sw, sh) = (
            ((w as f64 * scale) as u32).max(1),
            ((h as f64 * scale) as u32).max(1),
        );
        // The filter treats every channel alike, so BGRA stays BGRA.
        small = image::imageops::resize(&full, sw, sh, image::imageops::FilterType::Triangle);
        (small.as_raw().as_slice(), sw as i32, sh as i32)
    } else {
        (bytes, w, h)
    };
    let writer = DataWriter::new()?;
    writer.WriteBytes(bytes)?;
    let bitmap = SoftwareBitmap::CreateCopyFromBuffer(
        &writer.DetachBuffer()?,
        BitmapPixelFormat::Bgra8,
        w,
        h,
    )?;
    let result = OcrEngine::TryCreateFromUserProfileLanguages()?
        .RecognizeAsync(&bitmap)?
        .join()?;
    for line in result.Lines()? {
        let (mut x, mut y, mut right, mut bottom) = (f64::MAX, f64::MAX, 0_f64, 0_f64);
        for word in line.Words()? {
            let r = word.BoundingRect()?;
            x = x.min(r.X as f64);
            y = y.min(r.Y as f64);
            right = right.max((r.X + r.Width) as f64);
            bottom = bottom.max((r.Y + r.Height) as f64);
        }
        let rect = Rect {
            x: f.window.bounds.x + x / scale,
            y: f.window.bounds.y + y / scale,
            w: (right - x) / scale,
            h: (bottom - y) / scale,
        };
        add_word(
            f,
            Target {
                role: "ocr".into(),
                rect,
                label: line.Text()?.to_string(),
                ..Default::default()
            },
        );
    }
    f.source.push_str(" + OCR");
    Ok(())
}
fn jpeg(bytes: &[u8], w: i32, h: i32) -> Result<String> {
    let rgb = RgbImage::from_raw(
        w as u32,
        h as u32,
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .flat_map(|b| [b[2], b[1], b[0]])
            .collect(),
    )
    .context("Invalid texture")?;
    let small = image::DynamicImage::ImageRgb8(rgb).thumbnail(1024, 1024);
    let mut buf = Vec::new();
    JpegEncoder::new_with_quality(&mut buf, 65).encode_image(&small)?;
    Ok(STANDARD.encode(buf))
}
unsafe extern "system" fn keyboard(code: i32, w: WPARAM, l: LPARAM) -> LRESULT {
    if code >= 0 {
        let e = &*(l.0 as *const KBDLLHOOKSTRUCT);
        if e.dwExtraInfo != TAG {
            let esc = e.vkCode == VK_ESCAPE.0 as u32;
            if matches!(w.0 as u32, WM_KEYDOWN | WM_SYSKEYDOWN) {
                if !esc || !ESC_HELD.swap(true, Ordering::SeqCst) {
                    if let Some(k) = LOCK.get() {
                        k.event(esc);
                    }
                }
            } else if esc {
                ESC_HELD.store(false, Ordering::SeqCst);
            }
        }
    }
    CallNextHookEx(None, code, w, l)
}
unsafe extern "system" fn pointer(code: i32, w: WPARAM, l: LPARAM) -> LRESULT {
    if code >= 0 && (*(l.0 as *const MSLLHOOKSTRUCT)).dwExtraInfo != TAG {
        if let Some(k) = LOCK.get() {
            // The cursor has not moved yet when the hook runs.
            let at = (*(l.0 as *const MSLLHOOKSTRUCT)).pt;
            let mut from = POINT::default();
            if w.0 as u32 == WM_MOUSEMOVE && GetCursorPos(&mut from).is_ok() {
                k.pointer((at.x - from.x) as f64, (at.y - from.y) as f64);
            } else {
                k.event(false);
            }
        }
    }
    CallNextHookEx(None, code, w, l)
}
unsafe fn listen() -> Result<()> {
    let module = HINSTANCE(GetModuleHandleW(None)?.0);
    let keys = SetWindowsHookExW(WH_KEYBOARD_LL, Some(keyboard), Some(module), 0)?;
    let pointer = match SetWindowsHookExW(WH_MOUSE_LL, Some(pointer), Some(module), 0) {
        Ok(hook) => hook,
        Err(err) => {
            let _ = UnhookWindowsHookEx(keys);
            return Err(err.into());
        }
    };
    RUNNING.store(true, Ordering::Release);
    let mut m = MSG::default();
    while GetMessageW(&mut m, None, 0, 0).0 > 0 {
        let _ = TranslateMessage(&m);
        DispatchMessageW(&m);
    }
    RUNNING.store(false, Ordering::Release);
    if let Some(l) = LOCK.get() {
        l.stop()
    }
    let _ = UnhookWindowsHookEx(keys);
    let _ = UnhookWindowsHookEx(pointer);
    Ok(())
}

/// Menus and drop-down lists are windows of their own, owned by the window
/// they belong to. One may take the click only when the control under the
/// pointer is the chosen one, so a dialog over the target still blocks it.
unsafe fn in_own_popup(
    w: &WindowInfo,
    top: HWND,
    point: POINT,
    label: &str,
    r: Rect,
) -> Result<bool> {
    if GetAncestor(top, GA_ROOTOWNER) != hwnd(w) || pid(top) != w.pid {
        return Ok(false);
    }
    let _com = Apartment::open()?;
    let api: IUIAutomation = CoCreateInstance(&CUIAutomation, None, CLSCTX_INPROC_SERVER)?;
    let walker = api.ControlViewWalker()?;
    // The pointer is often over text or an icon inside the control.
    let mut e = api.ElementFromPoint(point)?;
    for _ in 0..4 {
        let name = e.CurrentName()?.to_string();
        if rules::same_control(
            label,
            r,
            &short(&name, 420),
            rect(e.CurrentBoundingRectangle()?),
        ) {
            return Ok(true);
        }
        e = walker.GetParentElement(&e)?;
    }
    Ok(false)
}
fn send(inputs: &[INPUT]) -> Result<()> {
    ensure!(
        unsafe { SendInput(inputs, size_of::<INPUT>() as i32) } == inputs.len() as u32,
        "Input blocked by desktop privileges"
    );
    Ok(())
}
fn key(code: VIRTUAL_KEY, unicode: u16, up: bool) -> INPUT {
    let mut flag = KEYBD_EVENT_FLAGS(0);
    if up {
        flag |= KEYEVENTF_KEYUP
    }
    if unicode != 0 {
        flag |= KEYEVENTF_UNICODE
    }
    INPUT {
        r#type: INPUT_KEYBOARD,
        Anonymous: INPUT_0 {
            ki: KEYBDINPUT {
                wVk: code,
                wScan: unicode,
                dwFlags: flag,
                time: 0,
                dwExtraInfo: TAG,
            },
        },
    }
}
fn mouse(flags: MOUSE_EVENT_FLAGS, x: f64, y: f64, data: i32) -> INPUT {
    let (ox, oy, w, h) = unsafe {
        (
            GetSystemMetrics(SM_XVIRTUALSCREEN),
            GetSystemMetrics(SM_YVIRTUALSCREEN),
            GetSystemMetrics(SM_CXVIRTUALSCREEN),
            GetSystemMetrics(SM_CYVIRTUALSCREEN),
        )
    };
    let value =
        |v: f64, o: i32, n: i32| ((v - o as f64) * 65535. / (n - 1).max(1) as f64).round() as i32;
    INPUT {
        r#type: INPUT_MOUSE,
        Anonymous: INPUT_0 {
            mi: MOUSEINPUT {
                dx: value(x, ox, w),
                dy: value(y, oy, h),
                mouseData: data as u32,
                dwFlags: flags | MOUSEEVENTF_ABSOLUTE | MOUSEEVENTF_VIRTUALDESK,
                time: 0,
                dwExtraInfo: TAG,
            },
        },
    }
}
// Hand URLs to the Windows shell as one Unicode argument. Never put a
// search query, application name or URL into a command interpreter.
fn valid_http_url(url: &str) -> Result<()> {
    let parsed = reqwest::Url::parse(url).context("Invalid URL")?;
    ensure!(
        matches!(parsed.scheme(), "http" | "https")
            && !url.starts_with('-')
            && !url.contains('"')
            && !url.chars().any(|c| c.is_control() || c.is_whitespace()),
        "Use an http or https URL"
    );
    Ok(())
}
/// `SHELLEXECUTEINFOW` as 64-bit Windows lays it out. The `windows` crate
/// offers it only with its registry feature, which nothing else here needs.
#[repr(C)]
struct ShellExecuteInfo {
    size: u32,
    mask: u32,
    hwnd: HWND,
    verb: PCWSTR,
    file: PCWSTR,
    parameters: PCWSTR,
    directory: PCWSTR,
    show: i32,
    instance: HINSTANCE,
    id_list: *mut std::ffi::c_void,
    class: PCWSTR,
    class_key: *mut std::ffi::c_void,
    hot_key: u32,
    icon: *mut std::ffi::c_void,
    process: *mut std::ffi::c_void,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<ShellExecuteInfo>() == 112);
::windows::core::link!("shell32.dll" "system" fn ShellExecuteExW(info: *mut ShellExecuteInfo) -> ::windows::core::BOOL);

const OPEN_FAILED: &str =
    "Windows could not open that destination. Check the selected application.";

/// Opens a file, program or address. `Ok(false)` means Windows has nothing by
/// that name, so nothing was started.
fn launch(name: &str, arg: Option<&str>) -> Result<bool> {
    use ::windows::Win32::{
        Foundation::{ERROR_FILE_NOT_FOUND, ERROR_PATH_NOT_FOUND},
        UI::Shell::{SEE_MASK_FLAG_NO_UI, SEE_MASK_NOASYNC},
    };
    ensure!(
        !name.contains('\0') && !name.chars().any(|c| c.is_control()),
        "Invalid destination"
    );
    let file: Vec<u16> = name.encode_utf16().chain([0]).collect();
    let params = match arg {
        Some(value) => {
            ensure!(
                !value.contains('"') && !value.chars().any(|c| c.is_control()),
                "Invalid destination argument"
            );
            Some(
                format!("\"{value}\"")
                    .encode_utf16()
                    .chain([0])
                    .collect::<Vec<_>>(),
            )
        }
        None => None,
    };
    let _com = unsafe { Apartment::enter(COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE)? };
    let mut info = ShellExecuteInfo {
        size: size_of::<ShellExecuteInfo>() as u32,
        // Without NO_UI, Windows shows its own error box and waits for it.
        mask: SEE_MASK_FLAG_NO_UI | SEE_MASK_NOASYNC,
        hwnd: HWND::default(),
        verb: PCWSTR::null(),
        file: PCWSTR(file.as_ptr()),
        parameters: params
            .as_ref()
            .map_or(PCWSTR::null(), |s| PCWSTR(s.as_ptr())),
        directory: PCWSTR::null(),
        show: SW_SHOWNORMAL.0,
        instance: HINSTANCE::default(),
        id_list: std::ptr::null_mut(),
        class: PCWSTR::null(),
        class_key: std::ptr::null_mut(),
        hot_key: 0,
        icon: std::ptr::null_mut(),
        process: std::ptr::null_mut(),
    };
    match unsafe { ShellExecuteExW(&mut info) }.ok() {
        Ok(()) => Ok(true),
        Err(e)
            if [ERROR_FILE_NOT_FOUND, ERROR_PATH_NOT_FOUND]
                .iter()
                .any(|missing| e.code() == missing.to_hresult()) =>
        {
            Ok(false)
        }
        Err(_) => bail!(OPEN_FAILED),
    }
}
fn start_menus() -> Vec<std::path::PathBuf> {
    ["APPDATA", "ProgramData"]
        .iter()
        .filter_map(std::env::var_os)
        .map(|root| std::path::Path::new(&root).join(r"Microsoft\Windows\Start Menu\Programs"))
        .collect()
}
impl DesktopDriver for Native {
    fn permissions(&self) -> Permissions {
        // Windows has no switch for these. Asking for the window in front
        // would report them off for a moment on every change of window.
        Permissions {
            capture: true,
            accessibility: true,
            monitor: RUNNING.load(Ordering::Acquire),
            monitor_allowed: true,
            microphone: false,
        }
    }
    fn permissions_page(&self, kind: &str) -> Result<()> {
        let uri = match kind {
            "microphone" => "ms-settings:privacy-microphone",
            "capture" => "ms-settings:privacy-graphicscaptureprogrammatic",
            "monitor" | "accessibility" => "ms-settings:easeofaccess-keyboard",
            _ => bail!("Unknown permission"),
        };
        std::process::Command::new("explorer.exe")
            .arg(uri)
            .spawn()?;
        Ok(())
    }
    fn monitor(&self, lock: Arc<Interlock>) -> Result<()> {
        static STARTING: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let _guard = STARTING.lock().unwrap();
        if let Some(existing) = LOCK.get() {
            ensure!(Arc::ptr_eq(&lock, existing), "Monitor already attached");
            if self.permissions().monitor {
                return Ok(());
            }
        } else {
            let _ = LOCK.set(lock);
        }
        thread::spawn(|| unsafe {
            let _ = listen();
        });
        for _ in 0..120 {
            if self.permissions().monitor {
                return Ok(());
            }
            thread::sleep(Duration::from_millis(4))
        }
        bail!("Keyboard and mouse hooks unavailable")
    }
    fn observe(&self, pixels: bool) -> Result<Frame> {
        let win = unsafe { foreground()? };
        ensure!(
            !private_window(&win),
            "Incognito or private window excluded"
        );
        // Never fall back to pixels when UI Automation could not check
        // for password fields. Partial trees can still supply known labels.
        let mut f = unsafe { scan(&win) }.context("Windows could not inspect this window")?;
        if unsafe { page_pending(&f) } && first_look(win.pid) {
            rules::poll(
                Duration::from_millis(700),
                Duration::from_millis(100),
                || {
                    f = unsafe { scan(&win) }.ok()?;
                    (!unsafe { page_pending(&f) }).then_some(())
                },
            );
        }
        ensure!(!private_frame(&f), "Incognito or private window excluded");
        let weak = needs_ocr(&f);
        if !f.restricted && !f.source.contains("(partial)") && (pixels || weak) {
            let start = Instant::now();
            match unsafe { picture(&win) } {
                Ok((bytes, w, h)) => {
                    let encoded = jpeg(&bytes, w, h)?;
                    if weak {
                        if ocr(&mut f, &bytes, w, h).is_err() {
                            f.source.push_str(" (OCR unavailable)");
                        }
                        f.observe_visual(&encoded);
                    }
                    if pixels {
                        f.jpeg = encoded;
                    }
                }
                Err(e) if f.targets.is_empty() => return Err(e),
                Err(_) => f.source.push_str(" (pixels withheld)"),
            }
            f.clocks.capture = elapsed(start);
        }
        ensure!(
            same_window(&unsafe { foreground()? }, &win),
            "Window changed during scan"
        );
        grid(&mut f);
        annotate(&mut f);
        f.index()?;
        Ok(f)
    }
    fn focus(&self, w: &WindowInfo) -> Result<()> {
        let target = hwnd(w);
        let step = Duration::from_millis(15);
        // No window has focus for a moment while Windows changes from one to
        // another, such as when Hover's own review card closes.
        rules::poll(FOCUS_SETTLE, step, || {
            (!unsafe { GetForegroundWindow() }.is_invalid()).then_some(())
        });
        ensure!(
            same_window(&unsafe { front_window(Some(target))? }, w),
            "Window changed"
        );
        if unsafe { GetForegroundWindow() } != target {
            ensure!(
                unsafe { SetForegroundWindow(target) }.as_bool(),
                "Return to the selected window"
            );
            // Windows answers before the change is finished.
            let settled = rules::poll(FOCUS_SETTLE, step, || {
                (unsafe { GetForegroundWindow() } == target).then_some(())
            });
            ensure!(settled.is_some(), "Return to the selected window");
        }
        Ok(())
    }
    fn open_url(&self, url: &str) -> Result<()> {
        valid_http_url(url)?;
        ensure!(launch(url, None)?, OPEN_FAILED);
        Ok(())
    }
    fn open_url_in(&self, url: &str, browser: Option<&str>) -> Result<()> {
        valid_http_url(url)?;
        if let Some(browser) = browser {
            ensure!(
                launch(&windows_executable(browser)?, Some(url))?,
                OPEN_FAILED
            );
            Ok(())
        } else {
            self.open_url(url)
        }
    }
    fn launch_info_auto(&self) -> Result<LaunchInfo> {
        let win = unsafe { foreground()? };
        if unsafe { GetForegroundWindow() } != hwnd(&win) {
            return Ok(LaunchInfo::default());
        }
        let read = crate::navigation::is_browser(&win.app);
        let document = if read && !private_window(&win) {
            unsafe { browser_document(&win) }.unwrap_or_default()
        } else {
            String::new()
        };
        Ok(LaunchInfo {
            app: win.app,
            pid: win.pid,
            title: if read { win.title } else { String::new() },
            document,
            window: 0,
        })
    }
    fn launch_info(&self, expected_browser: Option<u32>) -> Result<LaunchInfo> {
        let win = unsafe { foreground()? };
        if unsafe { GetForegroundWindow() } != hwnd(&win) {
            return Ok(LaunchInfo::default());
        }
        let read = expected_browser == Some(win.pid) && crate::navigation::is_browser(&win.app);
        let document = if read && !private_window(&win) {
            unsafe { browser_document(&win) }.unwrap_or_default()
        } else {
            String::new()
        };
        Ok(LaunchInfo {
            app: win.app,
            pid: win.pid,
            title: if read { win.title } else { String::new() },
            document,
            window: 0,
        })
    }
    fn open_app(&self, app: &str) -> Result<()> {
        let exe = windows_executable(app)?;
        for name in rules::programs(&exe) {
            if launch(name, None)? {
                return Ok(());
            }
        }
        // Only a name Windows does not know gets this far. Many apps installed
        // for one user are known only by their Start menu shortcut.
        let link = rules::shortcut(&start_menus(), &exe);
        let link = link.as_deref().and_then(std::path::Path::to_str);
        ensure!(
            link.map_or(Ok(false), |link| launch(link, None))?,
            "Windows could not find that app. Open it yourself, then ask again."
        );
        Ok(())
    }
    fn dispatch(&self, w: &WindowInfo, a: &Action, l: &Interlock, t: u64) -> Result<()> {
        match &a.gesture {
            Gesture::OpenUrl { url } => {
                ensure!(l.live(t), "Input stopped");
                return self.open_url(url);
            }
            Gesture::OpenApp { app } => {
                ensure!(l.live(t), "Input stopped");
                return self.open_app(app);
            }
            _ => {}
        }
        let check = || -> Result<()> {
            ensure!(
                l.live(t)
                    && RUNNING.load(Ordering::Acquire)
                    && unsafe { GetForegroundWindow() } == hwnd(w),
                "Stopped, paused or focus changed"
            );
            Ok(())
        };
        let hit = |r: Rect, label: Option<&str>| -> Result<()> {
            let (x, y) = r.center();
            let point = POINT {
                x: x.round() as i32,
                y: y.round() as i32,
            };
            let clear = unsafe {
                let top = WindowFromPoint(point);
                GetAncestor(top, GA_ROOT) == hwnd(w)
                    || label
                        .is_some_and(|label| in_own_popup(w, top, point, label, r).unwrap_or(false))
            };
            ensure!(clear, "Target covered");
            Ok(())
        };
        check()?;
        hit(a.target.rect, Some(&a.target.label))?;
        let (x, y) = a.target.rect.center();
        let (button_down, button_up) =
            rules::primary_button(unsafe { GetSystemMetrics(SM_SWAPBUTTON) } != 0);
        let (button_down, button_up) =
            (MOUSE_EVENT_FLAGS(button_down), MOUSE_EVENT_FLAGS(button_up));
        let click = || -> Result<()> {
            check()?;
            send(&[
                mouse(MOUSEEVENTF_MOVE, x, y, 0),
                mouse(button_down, x, y, 0),
                mouse(button_up, x, y, 0),
            ])
        };
        match &a.gesture {
            Gesture::Click => click()?,
            Gesture::Double => {
                click()?;
                thread::sleep(Duration::from_millis(36));
                click()?;
            }
            Gesture::Enter => send(&[key(VK_RETURN, 0, false), key(VK_RETURN, 0, true)])?,
            Gesture::Scroll { lines } => send(&[
                mouse(MOUSEEVENTF_MOVE, x, y, 0),
                mouse(MOUSEEVENTF_WHEEL, x, y, lines * 120),
            ])?,
            Gesture::Type { text, submit } => {
                click()?;
                thread::sleep(Duration::from_millis(45));
                check()?;
                let _com = unsafe { Apartment::open()? };
                let validate_field = || -> Result<()> {
                    unsafe {
                        let api: IUIAutomation =
                            CoCreateInstance(&CUIAutomation, None, CLSCTX_INPROC_SERVER)?;
                        let focused = api.GetFocusedElement()?;
                        let kind = control(focused.CurrentControlType()?);
                        ensure!(
                            rules::takes_text(kind, read_only(&focused, kind))
                                && !focused.CurrentIsPassword()?.as_bool()
                                && rect(focused.CurrentBoundingRectangle()?).contains((x, y)),
                            "Typing destination changed"
                        );
                        Ok(())
                    }
                };
                // Some apps move focus well after the click. A pause or a change
                // of window still ends this at once.
                let ready = rules::poll(
                    Duration::from_millis(400),
                    Duration::from_millis(40),
                    || match check() {
                        Err(e) => Some(Err(e)),
                        Ok(()) => validate_field().ok().map(Ok),
                    },
                );
                ready.unwrap_or_else(&validate_field)?;
                for (i, c) in text.encode_utf16().enumerate() {
                    check()?;
                    if i > 0 && i % 16 == 0 {
                        validate_field()?;
                    }
                    send(&[key(VIRTUAL_KEY(0), c, false), key(VIRTUAL_KEY(0), c, true)])?;
                }
                if *submit {
                    thread::sleep(Duration::from_millis(35));
                    check()?;
                    validate_field()?;
                    send(&[key(VK_RETURN, 0, false), key(VK_RETURN, 0, true)])?;
                }
            }
            Gesture::Drag { to } => {
                hit(*to, None)?;
                let (tx, ty) = to.center();
                send(&[
                    mouse(MOUSEEVENTF_MOVE, x, y, 0),
                    mouse(button_down, x, y, 0),
                ])?;
                let mut error = None;
                let mut last = (x, y);
                for i in 1..=12 {
                    let u = i as f64 / 12.;
                    let next = (x + (tx - x) * u, y + (ty - y) * u);
                    if let Err(e) =
                        check().and_then(|_| send(&[mouse(MOUSEEVENTF_MOVE, next.0, next.1, 0)]))
                    {
                        error = Some(e);
                        break;
                    }
                    last = next;
                    thread::sleep(Duration::from_millis(6));
                }
                send(&[mouse(button_up, last.0, last.1, 0)])?;
                if let Some(e) = error {
                    return Err(e);
                }
            }
            Gesture::Shortcut { key: name } => {
                let (k, ctrl, alt) = match name.as_str() {
                    "copy" => (VK_C, true, false),
                    "paste" => (VK_V, true, false),
                    "select_all" => (VK_A, true, false),
                    "save" => (VK_S, true, false),
                    "undo" => (VK_Z, true, false),
                    "find" => (VK_F, true, false),
                    "address_bar" => (VK_L, true, false),
                    "new_tab" => (VK_T, true, false),
                    "close_tab" => (VK_W, true, false),
                    "reload" => (VK_R, true, false),
                    "back" => (VK_LEFT, false, true),
                    "forward" => (VK_RIGHT, false, true),
                    "tab" => (VK_TAB, false, false),
                    "escape" => (VK_ESCAPE, false, false),
                    "enter" => (VK_RETURN, false, false),
                    "backspace" => (VK_BACK, false, false),
                    "space" => (VK_SPACE, false, false),
                    "up" => (VK_UP, false, false),
                    "down" => (VK_DOWN, false, false),
                    "left" => (VK_LEFT, false, false),
                    "right" => (VK_RIGHT, false, false),
                    _ => bail!("Unknown shortcut"),
                };
                let mut keys = vec![];
                if ctrl {
                    keys.push(key(VK_CONTROL, 0, false))
                }
                if alt {
                    keys.push(key(VK_MENU, 0, false))
                }
                keys.extend([key(k, 0, false), key(k, 0, true)]);
                if alt {
                    keys.push(key(VK_MENU, 0, true))
                }
                if ctrl {
                    keys.push(key(VK_CONTROL, 0, true))
                }
                send(&keys)?;
            }
            Gesture::OpenUrl { .. } | Gesture::OpenApp { .. } => {}
        }
        Ok(())
    }
}
