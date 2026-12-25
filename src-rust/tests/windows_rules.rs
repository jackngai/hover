//! The Windows adapter only compiles on Windows. Its decisions are plain
//! functions, checked here on every platform.
use reflexdesk::model;

#[path = "../src/platform/windows/rules.rs"]
mod rules;

use model::Rect;
use rules::*;
use std::time::Duration;

fn app(class: &str) -> Surface<'_> {
    Surface {
        visible: true,
        class,
        width: 1200.,
        height: 800.,
        ..Default::default()
    }
}
/// The window picked from a stacking order, as the adapter walks it.
fn front(windows: &[Surface]) -> Option<usize> {
    let mut spare = None;
    for (i, w) in windows.iter().enumerate() {
        match choose(w, i == 0) {
            Choice::Take => return Some(i),
            Choice::Spare => spare = spare.or(Some(i)),
            Choice::Skip => {}
        }
    }
    spare
}

#[test]
fn the_taskbar_is_never_the_app_behind_hover_at_any_scale() {
    let hover = Surface {
        own: true,
        topmost: true,
        ..app("Tauri Window")
    };
    // 48 pixels tall at 100 percent, 72 at 150 and 96 at 200.
    for height in [48., 60., 72., 96.] {
        let taskbar = Surface {
            topmost: true,
            width: 2880.,
            height,
            ..app("Shell_TrayWnd")
        };
        assert_eq!(front(&[hover, taskbar, app("Notepad")]), Some(2));
        assert_eq!(front(&[taskbar, app("Notepad")]), Some(1));
    }
    assert_eq!(front(&[hover, app("Progman")]), None);
}

#[test]
fn windows_nobody_can_use_are_not_the_app_behind_hover() {
    let hover = Surface {
        own: true,
        ..app("Tauri Window")
    };
    let suspended = Surface {
        cloaked: true,
        ..app("ApplicationFrameWindow")
    };
    let overlay = Surface {
        click_through: true,
        topmost: true,
        ..app("CEF-OSC-WIDGET")
    };
    let palette = Surface {
        helper: true,
        ..app("Palette")
    };
    assert_eq!(
        front(&[hover, overlay, suspended, palette, app("Notepad")]),
        Some(4)
    );
    // The window that has focus is used even if it is a tool window.
    assert_eq!(front(&[palette, app("Notepad")]), Some(0));
}

#[test]
fn an_always_on_top_window_is_used_only_with_focus_or_alone() {
    let hover = Surface {
        own: true,
        ..app("Tauri Window")
    };
    let pinned = Surface {
        topmost: true,
        ..app("Video")
    };
    assert_eq!(front(&[hover, pinned, app("Notepad")]), Some(2));
    assert_eq!(front(&[pinned, app("Notepad")]), Some(0));
    assert_eq!(front(&[hover, pinned]), Some(1));
}

#[test]
fn waiting_for_a_focus_switch_ends_on_success_or_time() {
    let step = Duration::from_millis(1);
    let mut left = 3;
    let found = poll(Duration::from_secs(5), step, || {
        left -= 1;
        (left == 0).then_some("target")
    });
    assert_eq!(found, Some("target"));
    assert_eq!(poll(Duration::from_millis(5), step, || None::<()>), None);
    assert_eq!(poll(Duration::ZERO, step, || Some(1)), Some(1));
}

#[test]
fn a_control_that_vanishes_mid_scan_is_read_again_once() {
    let mut runs = 0;
    let read = reread(
        |e| *e == "gone",
        || {
            runs += 1;
            if runs == 1 {
                Err("gone")
            } else {
                Ok("frame")
            }
        },
    );
    assert_eq!((read, runs), (Ok("frame"), 2));
    for (error, expected) in [("gone", 2), ("denied", 1)] {
        let mut runs = 0;
        let read: Result<(), _> = reread(
            |e| *e == "gone",
            || {
                runs += 1;
                Err(error)
            },
        );
        assert_eq!((read, runs), (Err(error), expected));
    }
}

#[test]
fn a_control_on_the_screen_is_read_on_a_long_scrolled_page() {
    // 3000 rows above the view, then the one button the user sees.
    let mut offscreen = vec![true; 3000];
    offscreen.push(false);
    let (order, partial) = reading_order(&offscreen, 2000);
    assert_eq!((order[0], order.len(), partial), (3000, 3001, false));
    assert_eq!(&order[1..4], [0, 1, 2]);
    // A short window keeps tree order for what is visible.
    assert_eq!(
        reading_order(&[false, true, false], 2000),
        (vec![0, 2, 1], false)
    );
    assert!(!reading_order(&vec![false; 2000], 2000).1);
    assert!(reading_order(&vec![false; 2001], 2000).1);
}

#[test]
fn a_menu_item_is_clicked_only_when_it_is_the_chosen_control() {
    let r = Rect {
        x: 40.,
        y: 60.,
        w: 180.,
        h: 24.,
    };
    assert!(same_control("Save", r, "Save ", Rect { x: 41., ..r }));
    assert!(same_control("Text field", r, "", r));
    // A dialog button over the chosen control.
    assert!(!same_control("Save", r, "Delete", r));
    assert!(!same_control("Save", r, "", r));
    assert!(!same_control("Save", r, "Save", Rect { y: 90., ..r }));
    assert!(!same_control(
        "Save",
        Rect::default(),
        "Save",
        Rect::default()
    ));
}

#[test]
fn a_swapped_mouse_still_clicks() {
    assert_eq!(primary_button(false), (2, 4));
    assert_eq!(primary_button(true), (8, 16));
}

#[test]
fn store_app_frames_are_recognized() {
    assert!(hosts_store_apps("ApplicationFrameHost.exe"));
    assert!(!hosts_store_apps("Notepad.exe"));
}

#[test]
fn the_first_read_of_a_chromium_page_waits_for_its_content() {
    let page = Rect {
        x: 0.,
        y: 100.,
        w: 1200.,
        h: 700.,
    };
    let toolbar = Rect {
        y: 10.,
        w: 40.,
        h: 40.,
        ..page
    };
    let link = Rect { y: 300., ..toolbar };
    let pending =
        |class, doc, controls: &[Rect]| page_pending(class, doc, controls.iter().copied());
    assert!(pending("Chrome_WidgetWin_1", None, &[toolbar]));
    assert!(pending("Chrome_WidgetWin_1", Some(page), &[toolbar]));
    assert!(!pending("Chrome_WidgetWin_1", Some(page), &[toolbar, link]));
    assert!(!pending("Notepad", None, &[]));
}

#[test]
fn a_large_picture_fits_the_text_reader() {
    assert_eq!(shrink(1920, 1080, 2600), 1.);
    assert_eq!(shrink(5200, 1000, 2600), 0.5);
    assert_eq!(shrink(1000, 5200, 2600), 0.5);
    assert_eq!(shrink(10, 10, 0), 1.);
}

#[test]
fn a_recognized_app_is_found_by_its_start_menu_name() {
    let menu = tempfile::tempdir().unwrap();
    let nested = menu.path().join("Discord Inc");
    std::fs::create_dir(&nested).unwrap();
    for file in ["Slack.lnk", "Slack Helper.lnk", "Cursor.txt"] {
        std::fs::write(menu.path().join(file), "").unwrap();
    }
    std::fs::write(nested.join("Discord.lnk"), "").unwrap();
    std::fs::write(menu.path().join("Visual Studio Code.lnk"), "").unwrap();
    let roots = [menu.path().join("missing"), menu.path().to_owned()];
    let found = |exe| shortcut(&roots, exe).map(|p| p.file_name().unwrap().to_owned());
    assert_eq!(found("slack.exe").unwrap(), "Slack.lnk");
    assert_eq!(found("discord.exe").unwrap(), "Discord.lnk");
    assert_eq!(found("code.exe").unwrap(), "Visual Studio Code.lnk");
    assert!(found("cursor.exe").is_none());
    assert_eq!(programs("teams.exe"), ["ms-teams.exe", "teams.exe"]);
    assert_eq!(programs("slack.exe"), ["slack.exe"]);
}

#[test]
fn a_writable_document_such_as_notepad_takes_text_and_a_browser_page_does_not() {
    // Edit boxes and combo boxes take text whatever their value pattern says.
    for read_only in [None, Some(true), Some(false)] {
        assert!(takes_text(Control::Edit, read_only));
        assert!(takes_text(Control::ComboBox, read_only));
        assert!(!takes_text(Control::Other, read_only));
    }
    // The Notepad text area is a document with a value that can be written.
    assert!(takes_text(Control::Document, Some(false)));
    // A browser page is a document whose value, the address, is read-only.
    assert!(!takes_text(Control::Document, Some(true)));
    // A document that cannot say is never typed into.
    assert!(!takes_text(Control::Document, None));
    assert_eq!(text_role(Control::Document), "document");
    assert_eq!(text_role(Control::Edit), "textbox");
    assert_eq!(text_role(Control::ComboBox), "textbox");
}
