//! Decisions the Windows adapter makes, kept apart from the Windows calls so
//! `tests/windows_rules.rs` can check them on every platform.
use crate::model::Rect;
use std::{
    path::{Path, PathBuf},
    thread,
    time::{Duration, Instant},
};

/// What one top-level window says about itself.
#[derive(Clone, Copy, Debug, Default)]
pub struct Surface<'a> {
    pub own: bool,
    pub visible: bool,
    pub minimized: bool,
    pub cloaked: bool,
    pub click_through: bool,
    /// A tool window, or one that never takes focus.
    pub helper: bool,
    pub topmost: bool,
    pub class: &'a str,
    pub width: f64,
    pub height: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Take,
    /// Use this window only when no ordinary window follows it.
    Spare,
    Skip,
}

/// Whether a window in the stacking order can be the one the user means.
/// `front` is the window that has focus. While Hover itself has focus, the
/// windows below it are read instead, and those start with the taskbar and
/// anything else that is always on top.
pub fn choose(s: &Surface, front: bool) -> Choice {
    let shell = matches!(
        s.class,
        "Shell_TrayWnd" | "Shell_SecondaryTrayWnd" | "Progman" | "WorkerW"
    );
    if s.own
        || !s.visible
        || s.minimized
        || s.cloaked
        || s.click_through
        || shell
        || s.width <= 96.
        || s.height <= 60.
    {
        Choice::Skip
    } else if front {
        Choice::Take
    } else if s.helper {
        Choice::Skip
    } else if s.topmost {
        Choice::Spare
    } else {
        Choice::Take
    }
}

/// Repeats `probe` until it has an answer or `limit` passes. It always asks
/// at least once.
pub fn poll<T>(limit: Duration, step: Duration, mut probe: impl FnMut() -> Option<T>) -> Option<T> {
    let end = Instant::now() + limit;
    loop {
        if let Some(found) = probe() {
            return Some(found);
        }
        if Instant::now() >= end {
            return None;
        }
        thread::sleep(step);
    }
}

/// Runs `read` again once when the first try failed only because a control
/// disappeared while it was being read.
pub fn reread<T, E>(
    gone: impl Fn(&E) -> bool,
    mut read: impl FnMut() -> Result<T, E>,
) -> Result<T, E> {
    match read() {
        Err(e) if gone(&e) => read(),
        first => first,
    }
}

/// The order to read controls in, and whether any on the screen fall outside
/// `limit`. Controls on the screen come first, in tree order, then the ones
/// scrolled out of view.
pub fn reading_order(offscreen: &[bool], limit: usize) -> (Vec<usize>, bool) {
    let part = |hidden: bool| (0..offscreen.len()).filter(move |&i| offscreen[i] == hidden);
    let visible = offscreen.iter().filter(|hidden| !**hidden).count();
    (part(false).chain(part(true)).collect(), visible > limit)
}

/// Whether the control under the pointer is the one Hover chose. `Text field`
/// is the name Hover gives a field that has none.
pub fn same_control(label: &str, rect: Rect, name: &str, at: Rect) -> bool {
    let near = |a: f64, b: f64| (a - b).abs() <= 1.5;
    let named = if name.trim().is_empty() {
        label == "Text field"
    } else {
        label.trim() == name.trim()
    };
    named
        && rect.valid()
        && at.valid()
        && near(rect.x, at.x)
        && near(rect.y, at.y)
        && near(rect.w, at.w)
        && near(rect.h, at.h)
}

/// The kinds of UI Automation control that can hold typed text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    Edit,
    ComboBox,
    Document,
    Other,
}

/// Whether Hover may type into a control. `read_only` is what its value
/// pattern says, or `None` when it has none. Edit boxes and combo boxes take
/// text as before. A document takes text only when its value can be written:
/// the text area of the current Notepad is such a document, while a browser
/// page is a document whose value, the address, is read-only.
pub fn takes_text(control: Control, read_only: Option<bool>) -> bool {
    match control {
        Control::Edit | Control::ComboBox => true,
        Control::Document => read_only == Some(false),
        Control::Other => false,
    }
}

/// The role Hover gives a control that takes text. A document keeps its own
/// role so text read from its pixels stays visible, as it was before it could
/// be typed into.
pub fn text_role(control: Control) -> &'static str {
    if control == Control::Document {
        "document"
    } else {
        "textbox"
    }
}

/// `MOUSEEVENTF` down and up flags for the button that clicks. Input is sent
/// as a physical button, so a swapped mouse clicks with the right one.
pub fn primary_button(swapped: bool) -> (u32, u32) {
    if swapped {
        (0x0008, 0x0010)
    } else {
        (0x0002, 0x0004)
    }
}

/// Store apps draw inside a window that belongs to this process.
pub fn hosts_store_apps(process: &str) -> bool {
    process.eq_ignore_ascii_case("ApplicationFrameHost.exe")
}

/// Chromium builds the tree for a page only after something asks for it, so the
/// first read shows a toolbar around an empty page. `controls` are the
/// rectangles of everything read except the page itself.
pub fn page_pending(
    class: &str,
    document: Option<Rect>,
    mut controls: impl Iterator<Item = Rect>,
) -> bool {
    class.starts_with("Chrome_WidgetWin")
        && document.is_none_or(|page| !controls.any(|r| r.valid() && page.contains(r.center())))
}

/// How much to shrink a picture so its longest side fits `limit`.
pub fn shrink(width: u32, height: u32, limit: u32) -> f64 {
    let longest = width.max(height).max(1);
    if limit == 0 || longest <= limit {
        1.
    } else {
        limit as f64 / longest as f64
    }
}

/// Program names to try, in order, for one recognized application.
pub fn programs(exe: &str) -> Vec<&str> {
    match exe {
        // The current Teams. The older name is kept for machines that have it.
        "teams.exe" => vec!["ms-teams.exe", exe],
        _ => vec![exe],
    }
}

/// Start menu names for a recognized application that Windows cannot find by
/// its program name. Many apps installed for one user register only these.
fn shortcut_names(exe: &str) -> Vec<&str> {
    let stem = exe.strip_suffix(".exe").unwrap_or(exe);
    match stem {
        "code" => vec!["Visual Studio Code"],
        "zoom" => vec!["Zoom Workplace", "Zoom"],
        "teams" => vec!["Microsoft Teams"],
        _ => vec![stem],
    }
}

/// The Start menu shortcut for `exe` under `roots`, by exact name.
pub fn shortcut(roots: &[PathBuf], exe: &str) -> Option<PathBuf> {
    fn find(dir: &Path, name: &str, depth: usize) -> Option<PathBuf> {
        let mut folders = Vec::new();
        for entry in std::fs::read_dir(dir).ok()?.flatten().take(512) {
            let (path, Ok(kind)) = (entry.path(), entry.file_type()) else {
                continue;
            };
            let is = |part: Option<&std::ffi::OsStr>, wanted: &str| {
                part.and_then(|s| s.to_str())
                    .is_some_and(|s| s.eq_ignore_ascii_case(wanted))
            };
            if kind.is_file() && is(path.extension(), "lnk") && is(path.file_stem(), name) {
                return Some(path);
            }
            if kind.is_dir() && depth > 0 {
                folders.push(path);
            }
        }
        folders.iter().find_map(|f| find(f, name, depth - 1))
    }
    shortcut_names(exe)
        .iter()
        .find_map(|name| roots.iter().find_map(|root| find(root, name, 2)))
}
