//! Stopping a check (`Session::set_interrupt`, issues/wasm-check-cancellation.md):
//! the page sets a flag when an edit supersedes a running check, and the
//! check answers soon, marked `interrupted`, without spoiling the session.
//! A counting callback stands in for the flag, so the interrupt lands at a
//! chosen point inside the check.

use std::cell::Cell;
use std::rc::Rc;

use heather_web::{Interrupt, Session};

/// `n` theorems, each a statement proof with its own goal after `rewrite`.
fn theorems(n: usize) -> String {
    (0..n)
        .map(|i| format!("theorem t{i}(x: Nat, y: Nat, h: x = y): Succ(x) = Succ(y) {{\n    rewrite h;\n}}\n"))
        .collect()
}

/// An interrupt that answers `true` once it has been asked more than
/// `after` times, counting into `asked`.
fn counting(asked: &Rc<Cell<usize>>, after: &Rc<Cell<usize>>) -> Interrupt {
    let (asked, after) = (asked.clone(), after.clone());
    Rc::new(move || {
        asked.set(asked.get() + 1);
        asked.get() > after.get()
    })
}

#[test]
fn an_interrupted_check_stops_early_and_the_next_one_is_whole() {
    let src = theorems(20);
    let (asked, after) = (Rc::new(Cell::new(0)), Rc::new(Cell::new(usize::MAX)));
    let mut session = Session::new();
    session.set_interrupt(Some(counting(&asked, &after)));

    let whole = session.check_text("main", &src);
    assert!(whole.ok() && !whole.interrupted, "{whole:?}");
    let per_check = asked.get();
    assert!(per_check > 20, "asked only {per_check} times in 20 theorems");
    let goal = session.goal_at(src.find(';').unwrap() + 1).expect("a goal after the rewrite");

    asked.set(0);
    after.set(per_check / 2);
    let stopped = session.check_text("main", &src);
    assert!(stopped.interrupted && !stopped.ok(), "{stopped:?}");
    assert!(asked.get() < per_check, "asked {} of {per_check} times: it did not stop early", asked.get());
    // Queries still read the last complete check.
    assert_eq!(session.goal_at(src.find(';').unwrap() + 1), Some(goal));

    asked.set(0);
    after.set(usize::MAX);
    let again = session.check_text("main", &src);
    assert!(again.ok() && !again.interrupted, "{again:?}");
}

#[test]
fn an_import_prefix_built_while_interrupted_is_not_kept() {
    let (asked, after) = (Rc::new(Cell::new(0)), Rc::new(Cell::new(usize::MAX)));
    let mut session = Session::new();
    session.set_file("lemmas", &theorems(20));
    let main = "import lemmas;\ntheorem uses(a: Nat, b: Nat, e: a = b): Succ(a) = Succ(b) { t3(a, b, e) }\n";

    // Measure the import alone: the root's own checks come after it.
    let mut alone = Session::new();
    let alone_asked = Rc::new(Cell::new(0));
    alone.set_interrupt(Some(counting(&alone_asked, &Rc::new(Cell::new(usize::MAX)))));
    alone.set_file("lemmas", &theorems(20));
    assert!(alone.check("lemmas").ok());
    let in_import = alone_asked.get();

    // Stopped halfway through the import.
    session.set_interrupt(Some(counting(&asked, &after)));
    after.set(in_import / 2);
    let stopped = session.check_text("main", main);
    assert!(stopped.interrupted, "{stopped:?}");

    // Not stopped: a half-built prefix would leave `t3` unbound.
    after.set(usize::MAX);
    let report = session.check_text("main", main);
    assert!(report.ok() && !report.interrupted, "{report:?}");
}

#[test]
fn an_interrupted_check_is_never_ok() {
    let mut session = Session::new();
    session.set_interrupt(Some(Rc::new(|| true)));
    let report = session.check_text("main", "theorem t(): Zero = Zero { refl }\n");
    assert!(report.interrupted && !report.ok());
    assert!(report.to_json().render().contains("\"interrupted\":true"));
}
