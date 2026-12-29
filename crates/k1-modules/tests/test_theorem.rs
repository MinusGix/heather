#![forbid(unsafe_code)]

use heather_k1_modules::editor::{CheckControl, EditorSession, check_document};
use heather_k1_modules::{Build, build_files, check_files, files};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

struct Project(PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-mod-test-thm-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir.canonicalize().unwrap())
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(format!("{name}.hthr"));
        fs::write(&path, text).unwrap();
        path
    }

    fn discover(&self, entries: &[&str]) -> Vec<files::Source> {
        let paths: Vec<PathBuf> = entries.iter().map(|e| self.0.join(format!("{e}.hthr"))).collect();
        let refs: Vec<&Path> = paths.iter().map(PathBuf::as_path).collect();
        files::discover_all(&refs, &self.0).unwrap()
    }

    fn check(&self, entries: &[&str]) -> Result<Build, String> {
        let sources = self.discover(entries);
        check_files(&self.0.join("cache"), &sources).map_err(|e| e.to_string())
    }

    fn build(&self, entries: &[&str]) -> Result<Build, String> {
        let sources = self.discover(entries);
        build_files(&self.0.join("cache"), &sources).map_err(|e| e.to_string())
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn names<'a>(items: impl IntoIterator<Item = &'a String>) -> Vec<&'a str> {
    items.into_iter().map(String::as_str).collect()
}

#[test]
fn dep_check_then_direct_check_and_reverse_cache_reuse() {
    let a = "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem ok_priv: secret == 2 { Refl() }\n";
    let b = "import a;\ntheorem ok: pub_val == 2 { Refl() }\n";

    // Direction 1: dependency check first, then direct check.
    let p1 = Project::new("dep-then-direct");
    p1.write("a", a);
    p1.write("b", b);

    let dep_run = p1.check(&["b"]).unwrap();
    assert_eq!(names(&dep_run.checked), ["a", "b"]);
    assert_eq!(dep_run.declared["a"].count, 2);
    assert_eq!(dep_run.declared["a"].tests, 1);

    let dep_warm = p1.check(&["b"]).unwrap();
    assert!(dep_warm.checked.is_empty() && dep_warm.modules.is_empty());

    // Direct check on `a` must NOT reuse `a`'s no-test receipt (`tests_checked == false`).
    let direct_run = p1.check(&["a"]).unwrap();
    assert_eq!(names(&direct_run.checked), ["a"]);
    assert_eq!(direct_run.declared["a"].count, 2);
    assert_eq!(direct_run.declared["a"].tests, 1);

    // Second direct check hits receipt cache.
    let direct_warm = p1.check(&["a"]).unwrap();
    assert!(direct_warm.checked.is_empty() && direct_warm.modules.is_empty());

    // Direction 2: direct check first, then dependency check reuses warm full check.
    let p2 = Project::new("direct-then-dep");
    p2.write("a", a);
    p2.write("b", b);

    let first = p2.check(&["a"]).unwrap();
    assert_eq!(names(&first.checked), ["a"]);

    let dep_after = p2.check(&["b"]).unwrap();
    assert_eq!(names(&dep_after.checked), ["b"], "warm path_withtest should be reused on dep check");

    // Dep check must not downgrade `a`'s receipt.
    let direct_again = p2.check(&["a"]).unwrap();
    assert!(direct_again.checked.is_empty() && direct_again.modules.is_empty());
}

#[test]
fn broken_test_ignored_on_dep_caught_on_direct_and_multi_entry() {
    let p = Project::new("broken-test");
    p.write(
        "a",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntest theorem bad: secret == 3 { Refl() }\n",
    );
    p.write("b", "import a;\ntheorem ok: pub_val == 2 { Refl() }\n");

    // Dep check ignores `a`'s broken `test theorem`.
    let dep = p.check(&["b"]).unwrap();
    assert_eq!(names(&dep.checked), ["a", "b"]);
    let dep_build = p.build(&["b"]).unwrap();
    assert!(dep_build.checked.is_empty());

    // Direct check catches `a`'s broken `test theorem`.
    let err = p.check(&["a"]).unwrap_err();
    assert!(err.contains("a.hthr:3:"), "{err}");
    let err_build = p.build(&["a"]).unwrap_err();
    assert!(err_build.contains("a.hthr:3:"), "{err_build}");

    // Multi-entry checks catch `a` regardless of argument order (`entry = true` before dedup).
    let err_ab = p.check(&["a", "b"]).unwrap_err();
    assert!(err_ab.contains("a.hthr:3:"), "{err_ab}");
    let err_ba = p.check(&["b", "a"]).unwrap_err();
    assert!(err_ba.contains("a.hthr:3:"), "{err_ba}");
}

#[test]
fn valid_test_edit_keeps_downstream_offer_and_position_move_invalidates_direct() {
    let p = Project::new("offer-and-position");
    p.write(
        "a",
        "fn f -> Nat { 1 }\nfn g -> Nat { 2 }\ntest theorem t: g == 2 { Refl() }\n",
    );
    p.write("b", "import a;\ntheorem use_g: g == 2 { Refl() }\n");

    let first = p.build(&["b"]).unwrap();
    let offer_before = first.modules["a"].interface();
    assert_eq!(names(&first.checked), ["a", "b"]);

    // Direct check `a` to warm `path_withtest`.
    let direct = p.check(&["a"]).unwrap();
    assert_eq!(names(&direct.checked), ["a"]);

    // Edit `a`'s `test theorem` (different statement, proof, and an extra test):
    // `a`'s Offer stays bit-for-bit identical and `b` is not rechecked.
    p.write(
        "a",
        "fn f -> Nat { 1 }\nfn g -> Nat { 2 }\ntest theorem t: f == 1 { Refl() }\ntest theorem t2: g == 2 { Refl() }\n",
    );
    let after_edit = p.build(&["b"]).unwrap();
    assert_eq!(after_edit.modules["a"].interface(), offer_before);
    assert!(!after_edit.checked.contains("b"), "test-only edit must not invalidate importer");

    // Re-warm `a` directly with `test theorem t: g == 2 { Refl() }` after `g`.
    p.write(
        "a",
        "fn f -> Nat { 1 }\nfn g -> Nat { 2 }\ntest theorem t: g == 2 { Refl() }\n",
    );
    assert!(p.check(&["a"]).is_ok());

    // Move the exact same `test theorem t: g == 2 { Refl() }` BEFORE `fn g`:
    // non-test tokens and test-theorem tokens are individually identical, only lexical
    // position changed. Direct check MUST invalidate and reject unknown `g`.
    p.write(
        "a",
        "fn f -> Nat { 1 }\ntest theorem t: g == 2 { Refl() }\nfn g -> Nat { 2 }\n",
    );
    let moved_err = p.check(&["a"]).unwrap_err();
    assert!(moved_err.contains("a.hthr:2:"), "{moved_err}");

    // Meanwhile dep check of `b` still succeeds without rechecking `b`.
    let dep_ok = p.check(&["b"]).unwrap();
    assert!(!dep_ok.checked.contains("b"));
}

#[test]
fn transitive_dependency_used_only_by_test_invalidates_direct_check() {
    let p = Project::new("transitive-test-read");
    let make_d = |d2: usize, mark: usize| {
        format!(
            "fn d1 -> Nat {{ 1 }}\nfn d2 -> Nat {{ {d2} }}\nclass Mark<A> {{ mark: A }}\nfn get_mark<A: Mark>(x: A) -> A {{ A.mark }}\ninst fn mark_nat -> Mark<Nat> {{ Mark {{ mark: {mark} }} }}\n"
        )
    };
    p.write("d", &make_d(2, 5));
    p.write("m", "export import d;\nfn m1 -> Nat { d1 }\n");
    p.write(
        "a",
        "import m;\nfn a1 -> Nat { m1 }\ntest theorem t_val: d2 == 2 { Refl() }\ntest theorem t_inst: get_mark(0) == 5 { Refl() }\n",
    );
    p.write("b", "import a;\ntheorem b1: a1 == 1 { Refl() }\n");

    // Warm direct check on `a`, then dep check via `b`.
    assert_eq!(names(&p.check(&["a"]).unwrap().checked), ["a", "d", "m"]);
    assert_eq!(names(&p.check(&["b"]).unwrap().checked), ["b"]);

    // Change only `d2` (used ONLY by `a`'s `test theorem t_val`):
    // `b` still checks, while direct check of `a` MUST invalidate and fail!
    p.write("d", &make_d(3, 5));
    assert!(p.check(&["b"]).is_ok());
    let err_val = p.check(&["a"]).unwrap_err();
    assert!(err_val.contains("a.hthr:3:"), "{err_val}");

    // Restore `d2` and re-warm `a`.
    p.write("d", &make_d(2, 5));
    assert!(p.check(&["a"]).is_ok());

    // Change only `mark_nat`'s body (instance search used ONLY by `a`'s `test theorem t_inst`):
    // `b` still checks, while direct check of `a` MUST invalidate and fail!
    p.write("d", &make_d(2, 9));
    assert!(p.check(&["b"]).is_ok());
    let err_inst = p.check(&["a"]).unwrap_err();
    assert!(err_inst.contains("a.hthr:4:"), "{err_inst}");
}

#[test]
fn duplicate_test_theorem_names_rejected() {
    let p = Project::new("dup-test");

    // Two `test theorem`s with the same name.
    p.write(
        "two_tests",
        "test theorem dup: 0 == 0 { Refl() }\ntest theorem dup: 1 == 1 { Refl() }\n",
    );
    let err1 = p.check(&["two_tests"]).unwrap_err();
    assert!(err1.contains("dup"), "{err1}");

    // `test theorem` before a non-test declaration of the same name.
    p.write(
        "test_before_fn",
        "test theorem dup: 0 == 0 { Refl() }\nfn dup -> Nat { 0 }\n",
    );
    let err2 = p.check(&["test_before_fn"]).unwrap_err();
    assert!(err2.contains("dup"), "{err2}");

    // Non-test declaration before a `test theorem` of the same name.
    p.write(
        "fn_before_test",
        "fn dup -> Nat { 0 }\ntest theorem dup: 0 == 0 { Refl() }\n",
    );
    let err3 = p.check(&["fn_before_test"]).unwrap_err();
    assert!(err3.contains("dup"), "{err3}");
}

#[test]
fn zero_wire_segment_and_read_back_footprint() {
    let p = Project::new("zero-footprint");
    p.write(
        "a",
        "priv fn secret -> Nat { 2 }\nfn pub_val -> Nat { 2 }\ntheorem pub_ok: pub_val == 2 { Refl() }\ntest theorem t1: secret == 2 { Refl() }\ntest theorem t2: pub_val == 2 { Refl() }\n",
    );

    let build = p.build(&["a"]).unwrap();
    let seg = &build.modules["a"];
    assert_eq!(seg.declarations().len(), 3);
    assert_eq!(build.declared["a"].count, 3);
    assert_eq!(build.declared["a"].tests, 2);
    assert!(seg.id("a", "t1").is_none());
    assert!(seg.id("a", "t2").is_none());

    let linked = build.link(["a"]).unwrap();
    assert_eq!(linked.decls.len(), 3);
    build.verify_project_arena(10_000_000).unwrap();
    build.verify_project_k1(10_000_000).unwrap();

    let stmts = build.statements().unwrap();
    let read_back = stmts.read_back("a").unwrap();
    let rb_names: Vec<&str> = read_back.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(rb_names, ["secret", "pub_ok"]);
    assert!(read_back.iter().all(|(_, r)| r.problem.is_none()));
}

#[test]
fn editor_session_checks_isolates_edits_and_reports_info_for_test_theorems() {
    let p = Project::new("editor");
    let cache = p.0.join("cache");
    let roots = files::Roots::from(&p.0);
    let overlays = BTreeMap::new();
    let skip = BTreeSet::new();
    let control = CheckControl::default();

    let v1 = "priv fn secret -> Nat { 2 }\ntest theorem t: secret == 2 { Refl() }\nfn after -> Nat { secret }\ntheorem use_after: after == 2 { Refl() }\n";
    let path = p.write("mod_a", v1);

    let mut session = EditorSession::default();
    let mut visited = Vec::new();
    let r1 = session.check(&cache, &path, v1, &roots, &overlays, &skip, &control, &mut |n| {
        visited.push(n.name.to_owned());
    });
    assert!(r1.diagnostics.is_empty(), "{:?}", r1.diagnostics);
    assert_eq!(visited, ["secret", "t", "after", "use_after"]);

    // Break `test theorem t` (changing its statement too!):
    // only `t` is rechecked; `after` and `use_after` reuse checkpoints and get no cascading error.
    let v2 = "priv fn secret -> Nat { 2 }\ntest theorem t: secret == 3 { Refl() }\nfn after -> Nat { secret }\ntheorem use_after: after == 2 { Refl() }\n";
    visited.clear();
    let r2 = session.check(&cache, &path, v2, &roots, &overlays, &skip, &control, &mut |n| {
        visited.push(n.name.to_owned());
    });
    assert_eq!(visited, ["t"], "editing a test theorem should reuse following checkpoints");
    assert_eq!(r2.diagnostics.len(), 1, "{:?}", r2.diagnostics);
    let fresh_r2 = check_document(&cache, &path, v2, &roots, &overlays, &skip, &mut |_| {});
    assert_eq!(r2.diagnostics, fresh_r2.diagnostics);

    // Renaming `t` to collide with later `after` reports a duplicate declaration diagnostic
    // while still reusing following checkpoints.
    let v_dup = "priv fn secret -> Nat { 2 }\ntest theorem after: secret == 2 { Refl() }\nfn after -> Nat { secret }\ntheorem use_after: after == 2 { Refl() }\n";
    visited.clear();
    let r_dup = session.check(&cache, &path, v_dup, &roots, &overlays, &skip, &control, &mut |n| {
        visited.push(n.name.to_owned());
    });
    assert_eq!(visited, ["after"]);
    assert!(
        r_dup.diagnostics.iter().any(|d| d.message.contains("already declared")),
        "{:?}",
        r_dup.diagnostics
    );

    // Change `test theorem` to a valid renamed test with a different statement:
    // again only `t2` runs; `after` and `use_after` stay cached.
    let v3 = "priv fn secret -> Nat { 2 }\ntest theorem t2: secret == 2 { Refl() }\nfn after -> Nat { secret }\ntheorem use_after: after == 2 { Refl() }\n";
    visited.clear();
    let r3 = session.check(&cache, &path, v3, &roots, &overlays, &skip, &control, &mut |n| {
        visited.push(n.name.to_owned());
    });
    assert_eq!(visited, ["t2"]);
    assert!(r3.diagnostics.is_empty(), "{:?}", r3.diagnostics);

    // Hover / goal info works inside a `test theorem`.
    let pos = v3.find("Refl()").unwrap() as u32;
    let info = session.info_at(v3, pos, &heather_k1_modules::editor::Stop::default());
    assert!(!info.is_empty(), "info_at should return items inside a test theorem");

    // Edit `use_after` after `t2`: `pass_by` skips `t2`, `on_decl` only visits `use_after`.
    let v4 = "priv fn secret -> Nat { 2 }\ntest theorem t2: secret == 2 { Refl() }\nfn after -> Nat { secret }\ntheorem use_after: after == 2 { let x = after; Refl() }\n";
    visited.clear();
    let r4 = session.check(&cache, &path, v4, &roots, &overlays, &skip, &control, &mut |n| {
        visited.push(n.name.to_owned());
    });
    assert_eq!(visited, ["use_after"]);
    assert!(r4.diagnostics.is_empty(), "{:?}", r4.diagnostics);
}
