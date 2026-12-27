#![forbid(unsafe_code)]

use heather_k1_modules::files::Roots;
use heather_k1_modules::{build_files, failures};
use heather_k1_refactor::{
    FindOptions, RefactorError, RenameOptions, TargetSpec, WorkspaceSnapshot, find_usages,
    plan_batch_rename, plan_prefix_rename, plan_rename,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

struct TempWorkspace {
    dir: PathBuf,
    src: PathBuf,
    cache: PathBuf,
}

impl TempWorkspace {
    fn new(label: &str, files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "heather-k1-refactor-{label}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let src = dir.join("src");
        let cache = dir.join("cache");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&cache).unwrap();
        for (rel, body) in files {
            let p = src.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&p, body).unwrap();
        }
        let dir = dir.canonicalize().unwrap();
        Self {
            src: dir.join("src"),
            cache: dir.join("cache"),
            dir,
        }
    }

    fn roots(&self) -> Roots {
        let lib = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../lib")
            .canonicalize()
            .map_err(|e| e.to_string());
        Roots::new(&self.src, &lib).unwrap()
    }

    fn snapshot(&self) -> WorkspaceSnapshot {
        WorkspaceSnapshot::load(self.roots(), self.cache.clone(), BTreeMap::new(), &[]).unwrap()
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.src.join(rel).canonicalize().unwrap()
    }

    fn read(&self, rel: &str) -> String {
        fs::read_to_string(self.src.join(rel)).unwrap()
    }

    /// Assert every workspace module still elaborates and kernel-checks cleanly!
    fn assert_all_check(&self) {
        let snap = self.snapshot();
        let mods: Vec<String> = snap.workspace_modules().iter().cloned().collect();
        let sources = snap.sources_for(&mods).unwrap();
        if let Err(e) = build_files(&self.cache, &sources) {
            let msg = match failures(e) {
                Ok(f) => f.report(),
                Err(s) => s,
            };
            panic!("workspace failed to check after rename:\n{msg}");
        }
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn byte_of(src: &str, needle: &str, nth: usize) -> u32 {
    src.match_indices(needle)
        .nth(nth)
        .unwrap_or_else(|| panic!("missing occurrence {nth} of `{needle}` in:\n{src}"))
        .0 as u32
}

#[test]
fn cross_file_find_usages_through_transitive_facade_ignores_unrelated() {
    let ws = TempWorkspace::new(
        "facade-usages",
        &[
            ("core.hthr", "fn magic(n: Nat) -> Nat { Succ(n) }\n"),
            ("facade.hthr", "export import core;\n"),
            (
                "user.hthr",
                "import facade;\nfn run(x: Nat) -> Nat { magic(magic(x)) }\n",
            ),
            // Unrelated module declaring and calling its own `magic`!
            (
                "unrelated.hthr",
                "fn magic(n: Nat) -> Nat { n }\nfn other() -> Nat { magic(0) }\n",
            ),
        ],
    );
    let mut snap = ws.snapshot();

    // SymbolPath with `--in core` resolves uniquely to `core::magic`.
    let spec = TargetSpec::SymbolPath {
        path: "magic".into(),
        in_filter: Some("core".into()),
    };
    let report = find_usages(&mut snap, &spec, &FindOptions::default(), None).unwrap();
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);

    // Must find: 1 def in core.hthr + 2 calls in user.hthr = 3 usages total.
    // Must NOT include anything from unrelated.hthr!
    assert_eq!(report.usages.len(), 3, "{:#?}", report.usages);
    assert!(
        report.usages.iter().all(|u| u.path != ws.path("unrelated.hthr")),
        "unrelated module matched: {:#?}",
        report.usages
    );
    assert_eq!(
        report
            .usages
            .iter()
            .filter(|u| u.path == ws.path("user.hthr"))
            .count(),
        2
    );

    // Ambiguous `magic` without `--in` returns helpful disambiguation error listing both modules.
    let ambig = TargetSpec::SymbolPath {
        path: "magic".into(),
        in_filter: None,
    };
    let err = find_usages(&mut snap, &ambig, &FindOptions::default(), None).unwrap_err();
    let msg = err.to_string();
    assert!(
        matches!(err, RefactorError::AmbiguousTarget(_))
            && msg.contains("core::magic")
            && msg.contains("unrelated::magic"),
        "expected helpful ambiguity error, got: {msg}"
    );
}

#[test]
fn local_rename_respects_shadowing_and_struct_punning() {
    let src = "\
struct Point { x: Nat, y: Nat }
fn demo(p: Point) -> Nat {
    match p {
        Point { x, y } => {
            let inner := {
                let x := p.x;
                x + 1
            };
            let q := Point { x: x, y };
            x + inner + q.x
        },
    }
}
";
    let ws = TempWorkspace::new("local-pun", &[("main.hthr", src)]);
    let main_path = ws.path("main.hthr");
    let mut snap = ws.snapshot();

    // 1. Rename outer local `x` (bound by punned `Point { x, y }`) -> `px`.
    let outer_x_pos = byte_of(src, "x + inner", 0);
    let spec = TargetSpec::ByteOffset {
        path: main_path.clone(),
        offset: outer_x_pos,
    };
    let plan = plan_rename(&mut snap, &spec, "px", &RenameOptions::default(), None).unwrap();
    plan.apply().unwrap();

    let after = ws.read("main.hthr");
    assert!(after.contains("Point { x := px, y } =>"), "pattern punning:\n{after}");
    assert!(after.contains("let q := Point { x: px, y };"), "literal value:\n{after}");
    assert!(after.contains("px + inner + q.x"), "outer ref:\n{after}");
    assert!(after.contains("let x := p.x;\n                x + 1"), "inner shadowed x untouched:\n{after}");
    ws.assert_all_check();

    // 2. Now rename struct field `Point::y` -> `coord_y` (punned pattern AND punned literal!).
    let mut snap2 = ws.snapshot();
    let field_spec = TargetSpec::SymbolPath {
        path: "Point::y".into(),
        in_filter: None,
    };
    let plan2 = plan_rename(&mut snap2, &field_spec, "coord_y", &RenameOptions::default(), None).unwrap();
    plan2.apply().unwrap();

    let after2 = ws.read("main.hthr");
    assert!(after2.contains("struct Point { x: Nat, coord_y: Nat }"), "{after2}");
    assert!(after2.contains("Point { x := px, coord_y := y } =>"), "{after2}");
    assert!(after2.contains("let q := Point { x: px, coord_y: y };"), "{after2}");
    ws.assert_all_check();
}

#[test]
fn global_rename_updates_dot_calls_fields_and_selective_imports() {
    let ws = TempWorkspace::new(
        "global-dot-field",
        &[
            (
                "geo.hthr",
                "\
struct Point { x: Nat, y: Nat }
fn Point::sum(p: Point) -> Nat { p.x + p.y }
",
            ),
            (
                "app.hthr",
                "\
import geo::{ Point, Point::sum };
fn run(p: Point) -> Nat {
    let a := p.sum();
    let b := Point::sum(Point { x: p.x, y: 1 });
    a + b
}
",
            ),
        ],
    );

    // Rename method `Point::sum` -> `total` (keeps `Point::` owner).
    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "Point::sum".into(),
            in_filter: None,
        },
        "total",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    plan.apply().unwrap();

    assert!(ws.read("geo.hthr").contains("fn Point::total("));
    let app = ws.read("app.hthr");
    assert!(app.contains("import geo::{ Point, Point::total };"), "{app}");
    assert!(app.contains("p.total()"), "{app}");
    assert!(app.contains("Point::total(Point { x: p.x, y: 1 })"), "{app}");
    ws.assert_all_check();

    // Rename field `Point::x` -> `px`.
    let mut snap2 = ws.snapshot();
    let plan2 = plan_rename(
        &mut snap2,
        &TargetSpec::SymbolPath {
            path: "Point::x".into(),
            in_filter: None,
        },
        "px",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    plan2.apply().unwrap();

    assert!(ws.read("geo.hthr").contains("struct Point { px: Nat, y: Nat }"));
    assert!(ws.read("geo.hthr").contains("p.px + p.y"));
    assert!(ws.read("app.hthr").contains("Point { px: p.px, y: 1 }"));
    ws.assert_all_check();
}

#[test]
fn move_into_namespace_with_to_method_rewrites_call_sites() {
    let ws = TempWorkspace::new(
        "to-method",
        &[
            (
                "point.hthr",
                "\
struct Point { x: Nat, y: Nat }
fn bump(p: Point, dx: Nat) -> Point {
    Point { x: p.x + dx, y: p.y }
}
fn norm(p: Point) -> Nat { p.x + p.y }
",
            ),
            (
                "caller.hthr",
                "\
import point;
fn run(p: Point) -> Nat {
    let q := bump(bump(p, 1), 2);
    norm(q)
}
",
            ),
        ],
    );

    let mut snap = ws.snapshot();
    let opts = RenameOptions {
        to_method: true,
        ..Default::default()
    };
    let plan = plan_batch_rename(
        &mut snap,
        &[
            (
                TargetSpec::SymbolPath {
                    path: "bump".into(),
                    in_filter: Some("point".into()),
                },
                "Point::bump".into(),
            ),
            (
                TargetSpec::SymbolPath {
                    path: "norm".into(),
                    in_filter: Some("point".into()),
                },
                "Point::norm".into(),
            ),
        ],
        &opts,
    )
    .unwrap();
    assert_eq!(plan.summary.dot_calls_rewritten, 3, "{:?}", plan.summary);
    plan.apply().unwrap();

    let pt = ws.read("point.hthr");
    assert!(pt.contains("fn Point::bump("), "{pt}");
    assert!(pt.contains("fn Point::norm("), "{pt}");

    let caller = ws.read("caller.hthr");
    assert!(caller.contains("p.bump(1).bump(2)"), "nested dot-call:\n{caller}");
    assert!(caller.contains("q.norm()"), "single-arg dot-call:\n{caller}");
    ws.assert_all_check();
}

#[test]
fn type_rename_cascades_across_namespace_methods_ctors_and_callers() {
    let ws = TempWorkspace::new(
        "type-cascade",
        &[
            (
                "types.hthr",
                "\
struct Foo { x: Nat }
namespace Foo {
    fn double(self: Foo) -> Nat { self.x + self.x }
}
fn Foo::inc(self: Foo) -> Nat { self.x + 1 }
",
            ),
            (
                "use_types.hthr",
                "\
import types::{ Foo, Foo::inc };
fn run(f: Foo) -> Nat {
    let a := Foo::mk(1);
    let b := Foo { x: 2 };
    let c := Foo::inc(a);
    let d := b.inc() + f.double();
    c + d
}
",
            ),
        ],
    );

    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "Foo".into(),
            in_filter: Some("types".into()),
        },
        "Bar",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    plan.apply().unwrap();

    let types = ws.read("types.hthr");
    assert!(types.contains("struct Bar { x: Nat }"), "{types}");
    assert!(types.contains("namespace Bar {"), "{types}");
    assert!(types.contains("fn Bar::inc(self: Bar)"), "{types}");

    let use_t = ws.read("use_types.hthr");
    assert!(use_t.contains("import types::{ Bar, Bar::inc };"), "{use_t}");
    assert!(use_t.contains("let a := Bar::mk(1);"), "{use_t}");
    assert!(use_t.contains("let b := Bar { x: 2 };"), "{use_t}");
    assert!(use_t.contains("let c := Bar::inc(a);"), "{use_t}");
    assert!(use_t.contains("b.inc() + f.double()"), "{use_t}");
    ws.assert_all_check();
}

#[test]
fn prefix_rename_moves_group_atomically_and_updates_comments_when_opted_in() {
    let ws = TempWorkspace::new(
        "prefix-comments",
        &[
            (
                "space.hthr",
                "\
struct Space { len: Nat }
// space_size returns the length
fn space_size(s: Space) -> Nat { s.len }
fn space_grow(s: Space, k: Nat) -> Space { Space { len: space_size(s) + k } }
",
            ),
            (
                "main.hthr",
                "\
import space;
// Calls space_grow and space_size
fn test(s: Space) -> Nat {
    space_size(space_grow(s, 5))
}
",
            ),
        ],
    );

    // Without `--comments`, comments stay untouched.
    let mut snap = ws.snapshot();
    let dry = plan_prefix_rename(
        &mut snap,
        "space_",
        "Space::",
        "space",
        &RenameOptions {
            to_method: true,
            comments: false,
            allow_errors: false,
        },
    )
    .unwrap();
    assert_eq!(dry.summary.comments_updated, 0);

    // With `--comments` + `--to-method`, both code and `//` comments update atomically!
    let plan = plan_prefix_rename(
        &mut snap,
        "space_",
        "Space::",
        "space",
        &RenameOptions {
            to_method: true,
            comments: true,
            allow_errors: false,
        },
    )
    .unwrap();
    assert_eq!(plan.summary.targets_renamed, 2);
    assert!(plan.summary.comments_updated >= 3, "{:?}", plan.summary);
    plan.apply().unwrap();

    let sp = ws.read("space.hthr");
    assert!(sp.contains("// Space::size returns the length"), "{sp}");
    assert!(sp.contains("fn Space::size("), "{sp}");
    assert!(sp.contains("fn Space::grow("), "{sp}");
    assert!(sp.contains("s.size() + k"), "{sp}");

    let main = ws.read("main.hthr");
    assert!(main.contains("// Calls Space::grow and Space::size"), "{main}");
    assert!(main.contains("s.grow(5).size()"), "{main}");
    ws.assert_all_check();
}

#[test]
fn broken_candidate_aborts_by_default_and_succeeds_with_allow_errors() {
    let ws = TempWorkspace::new(
        "broken-policy",
        &[
            ("lib_a.hthr", "fn helper(n: Nat) -> Nat { n }\n"),
            (
                "broken_caller.hthr",
                "import lib_a;\nfn good(n: Nat) -> Nat { helper(n) }\ntheorem bad: 1 == 2 { Refl() }\n",
            ),
        ],
    );
    let mut snap = ws.snapshot();
    let spec = TargetSpec::SymbolPath {
        path: "helper".into(),
        in_filter: Some("lib_a".into()),
    };

    // Default (`allow_errors: false`) MUST abort with BrokenFile!
    let err = plan_rename(&mut snap, &spec, "assist", &RenameOptions::default(), None).unwrap_err();
    assert!(
        matches!(err, RefactorError::BrokenFile { .. }),
        "expected BrokenFile abort, got: {err}"
    );

    // With `allow_errors: true`, succeeds and attaches warnings!
    let opts = RenameOptions {
        allow_errors: true,
        ..Default::default()
    };
    let plan = plan_rename(&mut snap, &spec, "assist", &opts, None).unwrap();
    assert!(!plan.warnings.is_empty(), "expected warning on broken file");
    assert_eq!(plan.summary.files_modified, 2);
    plan.apply().unwrap();
    assert!(ws.read("lib_a.hthr").contains("fn assist("));
    assert!(ws.read("broken_caller.hthr").contains("assist(n)"));
}

#[test]
fn namespace_move_detects_shadowed_callee_and_qualifies() {
    let ws = TempWorkspace::new(
        "scope-collision",
        &[
            (
                "mod_a.hthr",
                "\
struct Ns { v: Nat }
fn Ns::tag() -> Nat { 99 }
fn tag() -> Nat { 1 }
fn caller() -> Nat { tag() }
",
            ),
        ],
    );
    let mut snap = ws.snapshot();
    // Moving top-level `caller` into `Ns::caller`: inside `Ns::caller`, bare `tag()`
    // would now resolve to `Ns::tag` instead of top-level `tag`!
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "caller".into(),
            in_filter: Some("mod_a".into()),
        },
        "Ns::caller",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    assert!(
        !plan.warnings.is_empty(),
        "expected collision/shadowing warning: {:#?}",
        plan.edits
    );
    plan.apply().unwrap();
    let text = ws.read("mod_a.hthr");
    assert!(text.contains("fn Ns::caller()"), "{text}");
    assert!(text.contains("mod_a::tag()"), "expected qualified tag:\n{text}");
    ws.assert_all_check();
}

#[test]
fn to_method_parenthesizes_low_precedence_receiver_and_inductive_cascade() {
    let ws = TempWorkspace::new(
        "parens-inductive",
        &[
            (
                "nat_ext.hthr",
                "\
inductive Tree { Leaf(v: Nat), Branch(l: Tree, r: Tree) }
fn Tree::depth(t: Tree) -> Nat {
    match t {
        Tree::Leaf(_) => 0,
        Tree::Branch(l, r) => Succ(Tree::depth(l) + Tree::depth(r)),
    }
}
fn bump_by(n: Nat, k: Nat) -> Nat { n + k }
fn use_all(a: Nat, b: Nat) -> Nat {
    let t := Tree::Branch(Tree::Leaf(a), Tree::Leaf(b));
    bump_by(a + b, Tree::depth(t))
}
",
            ),
        ],
    );

    // 1. Move `bump_by` -> `Nat::bump_by --to-method`: `bump_by(a + b, ...)` -> `(a + b).bump_by(...)`!
    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "bump_by".into(),
            in_filter: Some("nat_ext".into()),
        },
        "Nat::bump_by",
        &RenameOptions {
            to_method: true,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    plan.apply().unwrap();
    let after1 = ws.read("nat_ext.hthr");
    assert!(after1.contains("fn Nat::bump_by("), "{after1}");
    assert!(after1.contains("(a + b).bump_by(Tree::depth(t))"), "{after1}");
    ws.assert_all_check();

    // 2. Rename inductive `Tree` -> `Node`: cascades to `Tree::Leaf`, `Tree::Branch`, `Tree::depth`!
    let mut snap2 = ws.snapshot();
    let plan2 = plan_rename(
        &mut snap2,
        &TargetSpec::SymbolPath {
            path: "Tree".into(),
            in_filter: Some("nat_ext".into()),
        },
        "Node",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    plan2.apply().unwrap();
    let after2 = ws.read("nat_ext.hthr");
    assert!(after2.contains("inductive Node {"), "{after2}");
    assert!(after2.contains("fn Node::depth(t: Node)"), "{after2}");
    assert!(after2.contains("Node::Branch(Node::Leaf(a), Node::Leaf(b))"), "{after2}");
    assert!(after2.contains("(a + b).bump_by(Node::depth(t))"), "{after2}");
    ws.assert_all_check();
}

#[test]
fn cross_file_move_into_namespace_qualifies_shadowed_calls_in_preexisting_decls() {
    let ws = TempWorkspace::new(
        "cross-file-shadow-bug4",
        &[
            (
                "other.hthr",
                "fn either(n: Nat) -> Nat { Succ(n) }\n",
            ),
            (
                "span_mod.hthr",
                "\
import other;
struct Span { lo: Nat, hi: Nat }
fn span_either(s: Span) -> Nat { s.lo }
fn Span::same_file_existing(s: Span) -> Nat { either(s.hi) }
",
            ),
            // Note: `user.hthr` never mentions `span_either` at all!
            (
                "user.hthr",
                "\
import span_mod;
import other;
fn Span::apart_sound(s: Span) -> Nat { either(s.hi) }
namespace Span {
    fn in_block(s: Span) -> Nat { either(s.lo) }
}
fn top_level(n: Nat) -> Nat { either(n) }
",
            ),
        ],
    );

    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "span_either".into(),
            in_filter: Some("span_mod".into()),
        },
        "Span::either",
        &RenameOptions {
            to_method: true,
            ..Default::default()
        },
        None,
    )
    .unwrap();

    assert!(
        plan.warnings.iter().any(|w| w.contains("user.hthr") && w.contains("shadowed")),
        "expected cross-file shadowing warning for user.hthr, got: {:#?}",
        plan.warnings
    );
    assert!(
        plan.warnings.iter().any(|w| w.contains("span_mod.hthr") && w.contains("shadowed")),
        "expected same-file shadowing warning for span_mod.hthr, got: {:#?}",
        plan.warnings
    );

    plan.apply().unwrap();

    let span_after = ws.read("span_mod.hthr");
    assert!(span_after.contains("fn Span::either(s: Span)"), "{span_after}");
    assert!(
        span_after.contains("fn Span::same_file_existing(s: Span) -> Nat { other::either(s.hi) }"),
        "expected same-file pre-existing Span decl to qualify `either`:\n{span_after}"
    );

    let user_after = ws.read("user.hthr");
    assert!(
        user_after.contains("fn Span::apart_sound(s: Span) -> Nat { other::either(s.hi) }"),
        "expected cross-file `Span::apart_sound` to qualify `either`:\n{user_after}"
    );
    assert!(
        user_after.contains("fn in_block(s: Span) -> Nat { other::either(s.lo) }"),
        "expected cross-file `namespace Span` block to qualify `either`:\n{user_after}"
    );
    assert!(
        user_after.contains("fn top_level(n: Nat) -> Nat { either(n) }"),
        "top-level `either(n)` outside `Span` should remain unqualified:\n{user_after}"
    );
    ws.assert_all_check();
}

#[test]
fn cross_module_ambiguity_qualifies_existing_calls_to_other_module_symbol() {
    let ws = TempWorkspace::new(
        "cross-mod-ambig-bug5",
        &[
            (
                "m1.hthr",
                "\
struct Holder { x: Nat }
fn old_bar(h: Holder) -> Nat { h.x }
",
            ),
            (
                "facade.hthr",
                "export import m1;\n",
            ),
            (
                "m2.hthr",
                "\
struct Tag { y: Nat }
fn Tag::bar(n: Nat) -> Nat { Succ(n) }
",
            ),
            // `m3.hthr` imports `m1` transitively via `facade` and `m2` directly;
            // it never mentions `old_bar`, only `m2`'s `Tag::bar`.
            (
                "m3.hthr",
                "\
import facade;
import m2;
fn use_bar(n: Nat) -> Nat { Tag::bar(n) }
",
            ),
        ],
    );

    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "old_bar".into(),
            in_filter: Some("m1".into()),
        },
        "Tag::bar",
        &RenameOptions::default(),
        None,
    )
    .unwrap();

    assert!(
        plan.warnings.iter().any(|w| w.contains("m3.hthr") && w.contains("ambiguous")),
        "expected ambiguity warning for m3.hthr, got: {:#?}",
        plan.warnings
    );

    plan.apply().unwrap();

    let m1_after = ws.read("m1.hthr");
    assert!(m1_after.contains("fn Tag::bar(h: Holder)"), "{m1_after}");

    let m3_after = ws.read("m3.hthr");
    assert!(
        m3_after.contains("fn use_bar(n: Nat) -> Nat { m2::Tag::bar(n) }"),
        "expected `Tag::bar` in m3.hthr to be qualified as `m2::Tag::bar`:\n{m3_after}"
    );
    ws.assert_all_check();
}

#[test]
fn rename_updates_function_hints_in_ground_and_rw() {
    let ws = TempWorkspace::new(
        "rename-ground-rw",
        &[
            (
                "m.hthr",
                "\
import std::tactic::ground;
fn helper(n: Nat) -> Nat { n + 1 }
theorem by_rw(n: Nat): helper(n) = n + 1 { by rw(helper) }
theorem by_ground(n: Nat): helper(n) = n + 1 { by ground(helper) }
",
            ),
        ],
    );

    let mut snap = ws.snapshot();
    let plan = plan_rename(
        &mut snap,
        &TargetSpec::SymbolPath {
            path: "helper".into(),
            in_filter: Some("m".into()),
        },
        "bump",
        &RenameOptions::default(),
        None,
    )
    .unwrap();
    plan.apply().unwrap();

    let after = ws.read("m.hthr");
    assert!(after.contains("fn bump(n: Nat)"), "{after}");
    assert!(after.contains("by rw(bump)"), "expected `rw(bump)`:\n{after}");
    assert!(after.contains("by ground(bump)"), "expected `ground(bump)`:\n{after}");
    ws.assert_all_check();
}
