//! The in-memory session: imports resolved among the modules it holds, the
//! diagnostics a page renders, and the cached import prefix.

use heather_web::{Session, Severity};

const NUMBERS: &str = "inductive Two { A, B }\n\nfn flip(t: Two) → Two {\n    match t {\n        A => B,\n        B => A,\n    }\n}\n";

#[test]
fn imports_resolve_among_session_modules() {
    let mut s = Session::new();
    s.set_file("numbers", NUMBERS);
    s.set_file("main", "import numbers;\n\ntheorem flip_a(): flip(A) = B { refl }\n");
    let report = s.check("main");
    assert!(report.ok(), "{report:?}");
    assert_eq!(report.modules, vec!["numbers", "main"]);
}

#[test]
fn a_missing_import_is_reported_at_its_name() {
    let mut s = Session::new();
    let src = "import nowhere;\n";
    let report = s.check_text("main", src);
    let [d] = report.diagnostics.as_slice() else { panic!("{report:?}") };
    assert!(d.message.contains("no module `nowhere`"), "{}", d.message);
    assert_eq!(&src[d.start.byte..d.end.byte], "nowhere");
}

#[test]
fn an_import_cycle_is_named() {
    let mut s = Session::new();
    s.set_file("a", "import b;\n");
    s.set_file("b", "import a;\n");
    let report = s.check("a");
    assert!(report.diagnostics[0].message.contains("import cycle: a → b → a"), "{report:?}");
}

#[test]
fn a_hole_reports_its_goal_and_context() {
    let mut s = Session::new();
    s.set_file("numbers", NUMBERS);
    let src = "import numbers;\n\ntheorem flip_flip(t: Two): flip(flip(t)) = t {\n    match t {\n        A => refl,\n        B => ?rest,\n    }\n}\n";
    let report = s.check_text("main", src);
    let errors: Vec<_> = report.errors().collect();
    let [d] = errors.as_slice() else { panic!("{report:?}") };
    let [goal] = d.goals.as_slice() else { panic!("{d:?}") };
    assert_eq!(goal.name, "rest");
    assert!(goal.statement.contains("= B"), "{}", goal.statement);
    assert!(goal.context.iter().any(|(name, _)| name == "t"), "{:?}", goal.context);
    assert_eq!(&src[goal.start.byte..goal.end.byte], "?rest");
    assert_eq!(goal.start.line, 6);
}

#[test]
fn an_edited_import_is_checked_again() {
    let mut s = Session::new();
    s.set_file("numbers", NUMBERS);
    let main = "import numbers;\n\ntheorem flip_a(): flip(A) = B { refl }\n";
    assert!(s.check_text("main", main).ok());
    // Same imports, new buffer: the cached prefix answers.
    assert!(!s.check_text("main", "import numbers;\n\ntheorem flip_a(): flip(A) = A { refl }\n").ok());
    // A changed import is a new prefix, and its meaning changes the verdict.
    s.set_file("numbers", &NUMBERS.replace("A => B", "A => A"));
    let report = s.check_text("main", main);
    assert!(!report.ok(), "{report:?}");
    assert!(report.errors().all(|d| d.module == "main"));
}

#[test]
fn errors_in_an_import_are_attributed_to_it() {
    let mut s = Session::new();
    s.set_file("broken", "fn f() → Nat { undefined_name }\n");
    let report = s.check_text("main", "import broken;\n");
    assert!(report.errors().any(|d| d.module == "broken" && d.message.contains("undefined_name")), "{report:?}");
}

#[test]
fn positions_are_utf16_for_the_page() {
    let mut s = Session::new();
    let src = "// λ🙂\nfn f() → Nat { nope }\n";
    let report = s.check_text("main", src);
    let d = report.errors().next().expect("an error");
    assert_eq!(d.severity, Severity::Error);
    let utf16_start = src[..d.start.byte].encode_utf16().count();
    assert_eq!(d.start.utf16, utf16_start);
    assert_eq!(d.start.line, 2);
}
