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

/// Modules known only by their manifest entry (imports, no source yet), as
/// the page holds a bundled library before fetching it: a check whose
/// closure reaches them lists all of them at once, in dependency order,
/// through the manifest's imports, and checks nothing until they are set.
#[test]
fn modules_known_only_by_their_manifest_entry_are_listed_missing() {
    let mut s = Session::new();
    s.set_imports("numbers", Vec::new());
    s.set_imports("more", vec!["numbers".to_string()]);
    s.set_imports("unused", Vec::new());
    let main = "import numbers;\nimport more;\n\ntheorem twice_a(): flip_twice(A) = A { refl }\n";
    let report = s.check_text("main", main);
    assert_eq!(report.missing, vec!["numbers", "more"], "{report:?}");
    assert!(!report.ok());
    assert!(report.diagnostics[0].message.contains("not loaded yet: `numbers`, `more`"), "{report:?}");
    // One fetched, the other still missing.
    s.set_file("more", "import numbers;\n\nfn flip_twice(t: Two) → Two { flip(flip(t)) }\n");
    assert_eq!(s.check_text("main", main).missing, vec!["numbers"]);
    s.set_file("numbers", NUMBERS);
    let report = s.check_text("main", main);
    assert!(report.ok(), "{report:?}");
    assert_eq!(report.modules, vec!["numbers", "more", "main"]);
    // A qualified path names a module the same way, as the loader's rules
    // say for a module on disk.
    s.set_imports("other", Vec::new());
    let qualified = "theorem t(): other::thing = other::thing { refl }\n";
    assert_eq!(s.check_text("main", qualified).missing, vec!["other"]);
}

/// The common prelude, known only by its manifest entry, is imported
/// implicitly as when its source is held: a buffer with no imports at all
/// asks for it.
#[test]
fn an_unfetched_common_prelude_is_still_imported_implicitly() {
    let mut s = Session::new();
    s.set_imports("numbers", Vec::new());
    s.set_imports(heather_elab::COMMON_MODULE, vec!["numbers".to_string()]);
    let report = s.check_text("main", "theorem t(): Zero = Zero { refl }\n");
    assert_eq!(report.missing, vec!["numbers".to_string(), heather_elab::COMMON_MODULE.to_string()]);
    // `numbers` is in common's closure, so it does not import common.
    s.set_file("numbers", NUMBERS);
    let report = s.check("numbers");
    assert!(report.ok(), "{report:?}");
}

/// A level imports what its world's `import` lines name and nothing else:
/// with the common prelude in the session, a playground buffer gets it
/// implicitly and a level does not, nor a module its body names.
#[test]
fn a_level_does_not_import_the_common_prelude() {
    let world = heather_web::parse_world(
        "//! # W\n\ninductive N { Z, S(N) }\n\n// @level One\ntheorem z(): Z = Z {\n    refl\n}\n",
    )
    .unwrap();
    let mut s = Session::new();
    s.set_imports(heather_elab::COMMON_MODULE, Vec::new());
    let level = s.check_level(&world.levels[0], "refl");
    assert!(level.solved, "{level:?}");
    assert_eq!(level.report.modules, vec![heather_web::SCRATCH_MODULE]);
    assert_eq!(s.check_text("main", "theorem t(): Zero = Zero { refl }\n").missing, vec![heather_elab::COMMON_MODULE]);
    // Nor a module a qualified path in the body names: the level checks
    // without it, and the path does not resolve.
    s.set_imports("automation", Vec::new());
    let level = s.check_level(&world.levels[0], "automation::prove()");
    assert!(level.report.missing.is_empty() && !level.solved, "{level:?}");
    assert_eq!(level.report.modules, vec![heather_web::SCRATCH_MODULE]);
}

#[test]
fn a_level_builds_on_the_worlds_its_world_imports_and_nothing_else() {
    let first = "//! # First\n\ninductive N { Z, S(N) }\n\n// @level One\ntheorem z(): Z = Z {\n    refl\n}\n";
    let second = heather_web::parse_world(
        "//! # Second\nimport first;\n\n// @level Two\ntheorem zz(): Z = Z {\n    z()\n}\n",
    )
    .unwrap();
    assert_eq!(second.imports, ["first"]);
    let mut s = Session::new();
    // The library's prelude is known, so a playground buffer would fetch it.
    s.set_imports(heather_elab::COMMON_MODULE, Vec::new());
    s.set_file("first", first);
    let level = s.check_level(&second.levels[0], "z()");
    assert!(level.solved, "{level:?}");
    // The imported world gets no prelude either: nothing to fetch.
    assert!(level.report.missing.is_empty(), "{level:?}");
    assert_eq!(level.report.modules, vec!["first".to_string(), heather_web::SCRATCH_MODULE.to_string()]);
}
