//! Acceptance tests for semantic unused-import linting
//! (`issues/lint-unused-imports.md`) and its forward presentation layer
//! `explain-import` (`issues/explain-why-an-import-is-needed.md`).

use std::sync::OnceLock;

use heather_elab::{
    Elaborator, ImportExplanation, ImportUseReason, Lint, SemanticImage, Warning,
};

use crate::support;

fn apply_fixes(src: &str, warnings: &[Warning]) -> String {
    let mut edits: Vec<(usize, usize, &str)> = warnings
        .iter()
        .filter_map(|w| w.fix.as_ref().map(|f| (f.span.start, f.span.end, f.replacement.as_str())))
        .collect();
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    for pair in edits.windows(2) {
        assert!(
            pair[0].1 <= pair[1].0,
            "overlapping LintFix edits: {:?} vs {:?}",
            pair[0],
            pair[1]
        );
    }
    let mut out = src.to_string();
    for (start, end, repl) in edits.into_iter().rev() {
        out.replace_range(start..end, repl);
    }
    out
}

fn unused_import_warnings(e: &mut Elaborator) -> Vec<Warning> {
    e.take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::UnusedImport)
        .collect()
}

fn build_world(deps: &[(&str, &str)]) -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    for &(name, src) in deps {
        e.elab_module_source(name, src)
            .unwrap_or_else(|err| panic!("dependency `{name}` failed: {err}"));
        let _ = e.take_warnings();
    }
    e
}

fn check_and_explain(
    deps: &[(&str, &str)],
    name: &str,
    src: &str,
) -> (Vec<Warning>, ImportExplanation) {
    let mut e = build_world(deps);
    let exp = e
        .explain_module_imports(name, src)
        .unwrap_or_else(|err| panic!("module `{name}` failed: {err}"));
    let ws = unused_import_warnings(&mut e);
    (ws, exp)
}

#[test]
fn import_used_before_a_forward_demand_survives_later_items() {
    let src = "import dep;\nimport spare;\n\
               fn first() -> Nat { value() }\n\
               fn middle() -> Nat { later() }\n\
               fn later() -> Nat { 1 }\n\
               fn last() -> Nat { 2 }\n";
    for recover in [false, true] {
        let mut e = build_world(&[
            ("dep", "fn value() -> Nat { 7 }"),
            ("spare", "fn unused() -> Nat { 8 }"),
        ]);
        if recover {
            assert!(e.check_module_source("client", src).is_empty());
        } else {
            e.elab_module_source("client", src).unwrap();
        }
        let exp = e.last_import_explanation("client", src);
        assert!(exp.imports[0].required, "{exp:?}");
        assert!(!exp.imports[1].required, "{exp:?}");
        let warnings = unused_import_warnings(&mut e);
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert_eq!(apply_fixes(src, &warnings), src.replace("import spare;\n", ""));
    }
}

#[test]
fn completely_unused_import_is_flagged_with_working_fix_and_explain() {
    let deps = [
        ("live", "fn answer() -> Nat { 42 }\n"),
        ("dead", "fn nope() -> Nat { 0 }\n"),
    ];
    let src = "import dead;\nimport live;\nfn main_val() -> Nat { answer() }\n";
    let (ws, exp) = check_and_explain(&deps, "client", src);

    assert_eq!(ws.len(), 1, "expected 1 unused-import warning, got {ws:?}");
    assert!(ws[0].msg.contains("unused import `dead`"), "{}", ws[0].msg);
    let fixed = apply_fixes(src, &ws);
    assert_eq!(fixed, "import live;\nfn main_val() -> Nat { answer() }\n");

    // Re-checking the fixed source succeeds with zero unused-import warnings.
    let (ws_after, _) = check_and_explain(&deps, "client", &fixed);
    assert!(ws_after.is_empty(), "expected 0 warnings after fix, got {ws_after:?}");

    assert_eq!(exp.imports.len(), 2);
    assert_eq!(exp.imports[0].module, "dead");
    assert!(!exp.imports[0].required);
    assert!(exp.imports[0].reasons.is_empty());
    assert_eq!(exp.imports[1].module, "live");
    assert!(exp.imports[1].required);
    assert!(exp.imports[1]
        .reasons
        .iter()
        .any(|r| matches!(r, ImportUseReason::Name { name, .. } if name == "answer")));
}

#[test]
fn selected_import_flags_only_unused_member_with_working_fix() {
    let deps = [(
        "m",
        "fn used() -> Nat { 1 }\nfn unused() -> Nat { 2 }\nfn extra() -> Nat { 3 }\n",
    )];

    // 1. One used, one unused at end: leaves `import m::{used};`.
    let src1 = "import m::{used, unused};\nfn f() -> Nat { used() }\n";
    let (ws1, exp1) = check_and_explain(&deps, "c1", src1);
    assert_eq!(ws1.len(), 1, "got {ws1:?}");
    assert!(ws1[0].msg.contains("unused imported name `unused`"), "{}", ws1[0].msg);
    let fixed1 = apply_fixes(src1, &ws1);
    assert_eq!(fixed1, "import m::{used};\nfn f() -> Nat { used() }\n");
    let (ws1_after, _) = check_and_explain(&deps, "c1", &fixed1);
    assert!(ws1_after.is_empty(), "after fix: {ws1_after:?}");
    assert!(exp1.imports[0].required);
    assert_eq!(exp1.imports[0].used_listed, vec!["used"]);
    assert_eq!(exp1.imports[0].unused_listed, vec!["unused"]);

    // 2. Multiple unused members around a used member: disjoint single-pass fixes.
    let src2 = "import m::{unused, used, extra};\nfn f() -> Nat { used() }\n";
    let (ws2, _) = check_and_explain(&deps, "c2", src2);
    assert_eq!(ws2.len(), 2, "got {ws2:?}");
    let fixed2 = apply_fixes(src2, &ws2);
    assert_eq!(fixed2, "import m::{used};\nfn f() -> Nat { used() }\n");
    let (ws2_after, _) = check_and_explain(&deps, "c2", &fixed2);
    assert!(ws2_after.is_empty(), "after fix: {ws2_after:?}");

    // 3. All listed names unused, but module itself is still used via another symbol.
    let src3 = "import m::{unused};\nfn f() -> Nat { m::extra() }\n";
    let (ws3, exp3) = check_and_explain(&deps, "c3", src3);
    assert_eq!(ws3.len(), 1, "got {ws3:?}");
    assert!(exp3.imports[0].required);
    let fixed3 = apply_fixes(src3, &ws3);
    assert_eq!(fixed3, "import m;\nfn f() -> Nat { m::extra() }\n");
    let (ws3_after, _) = check_and_explain(&deps, "c3", &fixed3);
    assert!(ws3_after.is_empty(), "after fix: {ws3_after:?}");

    // 4. Whole selected import completely unused -> removes whole import line.
    let src4 = "import m::{used, unused};\nfn f() -> Nat { 0 }\n";
    let (ws4, exp4) = check_and_explain(&deps, "c4", src4);
    assert_eq!(ws4.len(), 1, "got {ws4:?}");
    assert!(!exp4.imports[0].required);
    let fixed4 = apply_fixes(src4, &ws4);
    assert_eq!(fixed4, "fn f() -> Nat { 0 }\n");
}

#[test]
fn standing_disambiguation_listed_import_is_used() {
    let deps = [
        ("a", "fn f() -> Nat { 1 }\n"),
        ("b", "fn f() -> Nat { 2 }\nfn g(x: Nat) -> Nat { x }\n"),
    ];
    let src = "import a::{f};\nimport b;\nfn h() -> Nat { g(f()) }\n";
    let (ws, exp) = check_and_explain(&deps, "user", src);
    assert!(ws.is_empty(), "disambiguating import must not warn: {ws:?}");
    assert!(exp.imports[0].required);
    assert_eq!(exp.imports[0].used_listed, vec!["f"]);
    assert!(exp.imports[0].unused_listed.is_empty());
    assert!(exp.imports[1].required);
}

#[test]
fn qualified_unqualified_constructors_and_alias_are_used() {
    let deps = [
        ("m_qual", "fn q() -> Nat { 1 }\n"),
        ("m_bare", "fn b(x: Nat) -> Nat { x }\n"),
        ("m_ctor", "inductive Box { MkBox(v: Nat) }\n"),
        ("pkg/sub", "fn sub_val(x: Nat) -> Nat { x }\n"),
    ];
    let src = r#"import m_qual;
import m_bare;
import m_ctor;
import pkg::sub as s;
fn use_all() -> Nat {
    let bx = Box::MkBox(m_qual::q());
    match bx {
        MkBox(n) => s::sub_val(b(n)),
    }
}
"#;
    let (ws, exp) = check_and_explain(&deps, "client", src);
    assert!(ws.is_empty(), "expected 0 unused-import warnings, got {ws:?}");
    assert!(exp.imports.iter().all(|e| e.required), "{exp:?}");
}

#[test]
fn instances_and_inherited_class_ancestors_are_used() {
    let deps = [
        (
            "classes",
            r#"
class Base<A> {
    score: A -> Nat,
}
class Child<A> extends Base<A> {
    bonus: A -> Nat,
}
fn read_base<A>(x: A, d: Base<A> := infer) -> Nat { d.score(x) }
"#,
        ),
        ("carrier", "inductive Tag { MkTag(n: Nat) }\n"),
        (
            "insts",
            r#"import classes;
import carrier;
instance Child<Tag> {
    fn score(t: Tag) -> Nat { match t { MkTag(n) => n } }
    fn bonus(t: Tag) -> Nat { 1 }
}
"#,
        ),
    ];
    let src = r#"import classes;
import carrier;
import insts;
fn use_base(t: Tag) -> Nat { read_base(t) }
"#;
    let (ws, exp) = check_and_explain(&deps, "client", src);
    assert!(ws.is_empty(), "instance/ancestor module must not warn: {ws:?}");
    let inst_entry = exp
        .imports
        .iter()
        .find(|i| i.module == "insts")
        .expect("insts entry");
    assert!(inst_entry.required, "{inst_entry:?}");
    assert!(
        inst_entry
            .reasons
            .iter()
            .any(|r| matches!(r, ImportUseReason::Instance { .. })),
        "expected Instance reason, got {:?}",
        inst_entry.reasons
    );
}

#[test]
fn designations_are_used_including_orphan_designation_module() {
    let deps = [
        (
            "box_ty",
            "inductive BoxN { Mk(n: Nat) }\nfn box_add(a: BoxN, b: BoxN) -> BoxN { match a { Mk(x) => match b { Mk(_) => Mk(x) } } }\n",
        ),
        (
            "box_ops",
            "import box_ty;\ndesignation + at BoxN := box_add\n",
        ),
    ];
    let src = "import box_ty;\nimport box_ops;\nfn combine(a: BoxN, b: BoxN) -> BoxN { a + b }\n";
    let (ws, exp) = check_and_explain(&deps, "client", src);
    assert!(ws.is_empty(), "designation module must not warn: {ws:?}");
    let ops = exp.imports.iter().find(|i| i.module == "box_ops").unwrap();
    assert!(ops.required, "{ops:?}");
    assert!(
        ops.reasons
            .iter()
            .any(|r| matches!(r, ImportUseReason::Designation { symbol, .. } if symbol == "+")),
        "expected Designation reason, got {:?}",
        ops.reasons
    );
}

#[test]
fn evidence_theorems_are_used() {
    let deps = [
        ("rel", "fn Good(n: Nat) -> Type { n = n }\nfn need_good(n: Nat, h: Good(n) := infer) -> Nat { n }\n"),
        ("ev", "import rel;\nevidence theorem good_any({n: Nat}): Good(n) { refl }\n"),
    ];
    let src = "import rel;\nimport ev;\nfn call(n: Nat) -> Nat { need_good(n) }\n";
    let (ws, exp) = check_and_explain(&deps, "client", src);
    assert!(ws.is_empty(), "evidence module must not warn: {ws:?}");
    let ev_entry = exp.imports.iter().find(|i| i.module == "ev").unwrap();
    assert!(ev_entry.required, "{ev_entry:?}");
    assert!(
        ev_entry
            .reasons
            .iter()
            .any(|r| matches!(r, ImportUseReason::Evidence { .. })),
        "expected Evidence reason, got {:?}",
        ev_entry.reasons
    );
}

#[test]
fn registered_values_are_used() {
    let mut e = OMEGA_BASE
        .get_or_init(|| support::semantic_test_base(OMEGA_PREFIX).semantic_image())
        .elaborator();
    e.elab_module_source("row_ty", "record Row { id: Nat }\n")
        .expect("row_ty");
    e.elab_module_source(
        "row_reg",
        "import row_ty;\nregister def row_one: Row = Row(1);\n",
    )
    .expect("row_reg");
    let _ = e.take_warnings();

    let src = "import list;\nimport row_ty;\nimport row_reg;\nfn all_rows() -> List<Row> { registered(Row) }\n";
    let exp = e.explain_module_imports("client", src).expect("client");
    let ws = unused_import_warnings(&mut e);
    assert!(ws.is_empty(), "registered value module must not warn: {ws:?}");
    let reg = exp.imports.iter().find(|i| i.module == "row_reg").unwrap();
    assert!(reg.required, "{reg:?}");
    assert!(
        reg.reasons
            .iter()
            .any(|r| matches!(r, ImportUseReason::Registered { .. })),
        "expected Registered reason, got {:?}",
        reg.reasons
    );
}

#[test]
fn export_import_and_selected_reexport_are_always_used() {
    let deps = [
        ("a", "fn x() -> Nat { 1 }\n"),
        ("b", "fn y() -> Nat { 2 }\n"),
    ];
    let src = "export import a;\nexport b::{y};\n";
    let (ws, exp) = check_and_explain(&deps, "facade", src);
    assert!(ws.is_empty(), "re-exports must never warn: {ws:?}");
    assert_eq!(exp.imports.len(), 2);
    assert!(exp.imports[0].reexport && exp.imports[0].required);
    assert!(exp.imports[1].reexport && exp.imports[1].required);
    assert!(exp.imports[0]
        .reasons
        .iter()
        .any(|r| matches!(r, ImportUseReason::Reexport { whole: true, .. })));
    assert!(exp.imports[1]
        .reasons
        .iter()
        .any(|r| matches!(r, ImportUseReason::Reexport { whole: false, .. })));
}

#[test]
fn tactic_only_import_used_vs_unused() {
    let tac_used = r#"import tactic;
fn close_zero() -> Tac<Expr> {
    pure(NatLit(0))
}
"#;
    let tac_dead = "fn unused_helper() -> Nat { 0 }\n";
    let tactic_prefix = [
        ("logic", include_str!("../../../lib/std/core/logic.hthr")),
        ("bool", include_str!("../../../lib/std/core/bool.hthr")),
        ("nat", include_str!("../../../lib/std/num/nat.hthr")),
        ("option", include_str!("../../../lib/std/core/option.hthr")),
        ("pair", include_str!("../../../lib/std/core/pair.hthr")),
        ("list", include_str!("../../../lib/std/data/list.hthr")),
        ("char", include_str!("../../../lib/std/text/char.hthr")),
        ("string", include_str!("../../../lib/std/text/string.hthr")),
        ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
    ];
    let mut e = support::semantic_test_base(&tactic_prefix);
    e.elab_module_source("tac_used", tac_used).expect("tac_used");
    e.elab_module_source("tac_dead", tac_dead).expect("tac_dead");
    let _ = e.take_warnings();

    let src = "import tac_used for tactics;\nimport tac_dead for tactics;\nfn zero_by_tac() -> Nat { by close_zero() }\n";
    let exp = e.explain_module_imports("client", src).expect("client");
    let ws = unused_import_warnings(&mut e);

    assert_eq!(ws.len(), 1, "expected only tac_dead to warn, got {ws:?}");
    assert!(ws[0].msg.contains("unused tactic import `tac_dead`"), "{}", ws[0].msg);
    let fixed = apply_fixes(src, &ws);
    assert_eq!(
        fixed,
        "import tac_used for tactics;\nfn zero_by_tac() -> Nat { by close_zero() }\n"
    );
    assert!(exp.imports[0].tactic_only && exp.imports[0].required);
    assert!(exp.imports[1].tactic_only && !exp.imports[1].required);
}

#[test]
fn transitive_instance_dependency_keeps_direct_import_and_handles_diamonds() {
    let deps = [
        (
            "cls",
            "class TagOf<A> { tag_of: A -> Nat }\nfn get_tag<A>(x: A, d: TagOf<A> := infer) -> Nat { d.tag_of(x) }\n",
        ),
        (
            "b",
            "import cls;\ninstance TagOf<Nat> { fn tag_of(n: Nat) -> Nat { n } }\n",
        ),
        ("a", "import b;\nfn a_only(x: Nat) -> Nat { x }\n"),
        ("c", "import b;\nfn c_only() -> Nat { 2 }\n"),
    ];

    // 1. `client` imports `cls` and `a`; nothing in `a` is named directly,
    //    only `b`'s instance reached transitively via `a`.
    let src1 = "import cls;\nimport a;\nfn f(n: Nat) -> Nat { get_tag(n) }\n";
    let (ws1, exp1) = check_and_explain(&deps, "client1", src1);
    assert!(ws1.is_empty(), "transitive provider `a` must not warn: {ws1:?}");
    let a_entry = exp1.imports.iter().find(|i| i.module == "a").unwrap();
    assert!(a_entry.required, "{a_entry:?}");
    assert!(
        a_entry
            .reasons
            .iter()
            .any(|r| matches!(r, ImportUseReason::Transitive { target, .. } if target == "b")),
        "expected transitive reason via `b`, got {:?}",
        a_entry.reasons
    );

    // 2. Diamond where `a` is directly used and `c` is otherwise unused:
    //    removing `c` still leaves `b` reachable through `a`, so `c` IS unused.
    let src2 = "import cls;\nimport a;\nimport c;\nfn f(n: Nat) -> Nat { a_only(get_tag(n)) }\n";
    let (ws2, exp2) = check_and_explain(&deps, "client2", src2);
    assert_eq!(ws2.len(), 1, "expected only `c` unused, got {ws2:?}");
    assert!(ws2[0].msg.contains("unused import `c`"), "{}", ws2[0].msg);
    assert!(exp2.imports.iter().find(|i| i.module == "a").unwrap().required);
    assert!(!exp2.imports.iter().find(|i| i.module == "c").unwrap().required);

    // 3. Symmetric diamond where neither `a` nor `c` is directly used:
    //    must NOT flag both as deletable (simultaneous deletion would break `b`).
    let src3 = "import cls;\nimport a;\nimport c;\nfn f(n: Nat) -> Nat { get_tag(n) }\n";
    let (ws3, exp3) = check_and_explain(&deps, "client3", src3);
    assert!(ws3.is_empty(), "symmetric diamond must not flag both: {ws3:?}");
    assert!(exp3.imports.iter().find(|i| i.module == "a").unwrap().required);
    assert!(exp3.imports.iter().find(|i| i.module == "c").unwrap().required);
}

#[test]
fn failed_module_emits_zero_unused_import_warnings() {
    let deps = [("dead", "fn unused() -> Nat { 0 }\n")];

    // 1. Parse error -> zero unused-import warnings.
    let mut e1 = build_world(&deps);
    assert!(e1.elab_module_source("bad_parse", "import dead;\nfn broken( ->").is_err());
    assert!(unused_import_warnings(&mut e1).is_empty());

    // 2. Type error via `elab_module_source` -> zero unused-import warnings.
    let mut e2 = build_world(&deps);
    assert!(
        e2.elab_module_source("bad_type", "import dead;\ntheorem nope(): 0 = 1 { refl }\n")
            .is_err()
    );
    assert!(unused_import_warnings(&mut e2).is_empty());

    // 3. Type error via `check_module_source` -> zero unused-import warnings.
    let mut e3 = build_world(&deps);
    let errs = e3.check_module_source("bad_check", "import dead;\ntheorem nope(): 0 = 1 { refl }\n");
    assert!(!errs.is_empty());
    assert!(unused_import_warnings(&mut e3).is_empty());
}

const OMEGA_PREFIX: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../lib/std/data/list.hthr")),
    ("relation", include_str!("../../../lib/std/relation/relation.hthr")),
    ("relation_props", include_str!("../../../lib/std/relation/relation_props.hthr")),
    ("algebra_rel", include_str!("../../../lib/std/algebra/algebra_rel.hthr")),
    ("algebra", include_str!("../../../lib/std/algebra/algebra.hthr")),
    ("morphism", include_str!("../../../lib/std/algebra/morphism.hthr")),
    ("int", include_str!("../../../lib/std/num/int.hthr")),
    ("omega", include_str!("../../../lib/std/tactic/omega.hthr")),
];

static OMEGA_BASE: OnceLock<SemanticImage> = OnceLock::new();

#[test]
fn mutual_decreases_feature_dependencies_are_not_flagged_and_are_explained() {
    let mut e = OMEGA_BASE
        .get_or_init(|| support::semantic_test_base(OMEGA_PREFIX).semantic_image())
        .elaborator();
    // Mirrors `docs/showcase/calc_parser.hthr`: `pair`, `int`, and `omega` are
    // never named by the file, yet all three are required by mutual `decreases`.
    // `option` IS genuinely unused and should still be caught!
    let src = r#"import nat;
import pair;
import int;
import omega;
import option;

fn even_n(n: Nat) -> Nat decreases n {
    match n {
        Zero => 1,
        Succ(k) => odd_n(k),
    }
}
fn odd_n(n: Nat) -> Nat decreases n {
    match n {
        Zero => 0,
        Succ(k) => even_n(k),
    }
}
"#;
    let exp = e
        .explain_module_imports("mutual_client", src)
        .expect("mutual decreases module should elaborate");
    let ws = unused_import_warnings(&mut e);

    // Only `option` is unused; `nat`, `pair`, `int`, `omega` are ALL required!
    assert_eq!(ws.len(), 1, "expected only `option` unused, got {ws:?}");
    assert!(ws[0].msg.contains("unused import `option`"), "{}", ws[0].msg);

    for m in ["nat", "pair", "int", "omega"] {
        let entry = exp
            .imports
            .iter()
            .find(|i| i.module == m)
            .unwrap_or_else(|| panic!("missing entry for `{m}`"));
        assert!(entry.required, "`{m}` should be required: {entry:?}");
        assert!(
            entry
                .reasons
                .iter()
                .any(|r| matches!(r, ImportUseReason::Feature { detail, .. } if detail.contains("mutual `decreases` group"))),
            "expected mutual decreases Feature reason for `{m}`, got {:?}",
            entry.reasons
        );
    }
    let opt = exp.imports.iter().find(|i| i.module == "option").unwrap();
    assert!(!opt.required, "option should be unused: {opt:?}");
}

#[test]
fn common_module_closure_imports_are_not_flagged_unused() {
    let deps = [("base_theory", "fn base_num() -> Nat { 7 }\n")];
    let src = "import base_theory;\n";
    let (ws, exp) = check_and_explain(&deps, "common", src);
    assert!(
        ws.is_empty(),
        "`common` prelude closure imports must not be flagged unused: {ws:?}"
    );
    assert_eq!(exp.imports.len(), 1);
    assert!(exp.imports[0].required);
    assert!(
        exp.imports[0].reasons.iter().any(|r| matches!(
            r,
            ImportUseReason::Feature { detail, .. } if detail.contains("`common` prelude closure")
        )),
        "expected common prelude closure reason, got {:?}",
        exp.imports[0].reasons
    );
}

#[test]
fn designated_operation_index_records_designation_import_usage() {
    // Regression for `lib/std/algebra/difference.hthr`: when an operation-indexed
    // class (`OpBox<A>(op)`) fills its operation index from a `designation`
    // (`designation + at Nat := my_add`) without writing `+` directly, the module
    // providing that designation must be marked used.
    let deps = [
        (
            "op_cls",
            r#"
inductive MyNum { MkNum(n: Nat) }
fn my_add(x: MyNum, y: MyNum) -> MyNum { x }
class OpBox<A>(op: A -> A -> A) {
    combine: A -> A -> A,
    law: (x: A) -> combine(x, x) = op(x, x),
}
fn go<A: OpBox(+)>(x: A) -> A {
    A.combine(x, x)
}
"#,
        ),
        (
            "op_des",
            r#"
import op_cls;
designation + at MyNum := my_add
"#,
        ),
        (
            "op_inst",
            r#"
import op_cls;
instance OpBox<MyNum>(my_add) {
    combine := my_add,
    law := λ x => refl,
}
"#,
        ),
    ];
    let src = r#"import op_cls;
import op_des;
import op_inst;
fn check_it(x: MyNum) -> MyNum { go(x) }
"#;
    let (ws, exp) = check_and_explain(&deps, "op_client", src);
    assert!(
        ws.is_empty(),
        "designation-providing import `op_des` must not be flagged unused: {ws:?}"
    );
    let des_entry = exp
        .imports
        .iter()
        .find(|i| i.module == "op_des")
        .expect("op_des entry");
    assert!(des_entry.required, "op_des should be required: {des_entry:?}");
}

#[test]
fn builtin_omega_tactic_keeps_omega_import_required_without_common() {
    let mut e = OMEGA_BASE
        .get_or_init(|| support::semantic_test_base(OMEGA_PREFIX).semantic_image())
        .elaborator();
    let src = "import omega;\ntheorem zero_eq_zero(): 0 = 0 { omega }\n";
    let exp = e
        .explain_module_imports("omega_trivial_client", src)
        .expect("trivial omega module should elaborate");
    let ws = unused_import_warnings(&mut e);
    assert!(
        ws.is_empty(),
        "direct `import omega;` required by `omega` must not be flagged unused: {ws:?}"
    );
    assert_eq!(exp.imports.len(), 1);
    assert!(exp.imports[0].required);
    assert!(
        exp.imports[0].reasons.iter().any(|r| matches!(
            r,
            ImportUseReason::Feature { detail, .. } if detail.contains("`omega` tactic")
        )),
        "expected omega tactic feature reason, got {:?}",
        exp.imports[0].reasons
    );
}
