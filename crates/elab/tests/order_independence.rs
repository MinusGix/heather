//! Acceptance tests for Stage 1b of order-independent declarations
//! (`docs/language/package-order-independence-design.md` §4–§7, §9 Stage 1b):
//! forward references across declarations, type-directed receiver methods,
//! out-of-order designations/instances/evidence, local precedence over
//! unlisted imports, non-adjacent mutual inductives, and cycle diagnostics.

use heather_elab::Elaborator;

fn ok(src: &str) {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("m", src)
        .unwrap_or_else(|err| panic!("expected to check, got: {err}"));
}

fn bad(src: &str) -> String {
    let mut e = Elaborator::with_prelude().expect("prelude");
    match e.elab_module_source("m", src) {
        Err(err) => format!("{err}"),
        Ok(()) => panic!("expected an error, but checked cleanly"),
    }
}

#[test]
fn upside_down_theorem_fn_and_inductive() {
    ok(r#"
theorem main_thm(): use_box(MkBox(3)) = 3 { refl }
fn use_box(b: Box) -> Nat { b.get() }
fn Box::get(self b: Box) -> Nat {
    match b { MkBox(v) => v }
}
inductive Box { MkBox(v: Nat) }
"#);
}

#[test]
fn out_of_order_designation_and_member_operator() {
    ok(r#"
theorem check_sum(): double_box(Box(val := 4)) = 4 { refl }
fn double_box(b: Box) -> Nat { b + b }
designation + at Box := Box::combine
fn Box::combine(a: Box, b: Box) -> Nat { a.val }
record Box { val: Nat }
"#);
}

#[test]
fn out_of_order_class_and_instance_resolution() {
    ok(r#"
theorem check_default(): pick<Tag>() = MkTag { refl }
fn pick<A>(d: MyDefault<A> := infer) -> A { d.val }
instance MyDefault<Tag> { val := MkTag }
class MyDefault<A> { val: A }
inductive Tag { MkTag }
"#);
}

#[test]
fn out_of_order_evidence_theorem() {
    ok(r#"
theorem use_ev(): needs_good(0) = 0 { refl }
fn needs_good(n: Nat, h: IsGood(n) := infer) -> Nat { n }
evidence theorem IsGood::zero(): IsGood(0) { MkGood }
inductive IsGood(n: Nat) { MkGood }
"#);
}

#[test]
fn local_declaration_below_still_beats_unlisted_import() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("other", "fn answer() -> Nat { 99 }\n")
        .unwrap();
    e.elab_module_source(
        "main",
        r#"
import other;
theorem check_local(): caller() = 42 { refl }
fn caller() -> Nat { answer() }
fn answer() -> Nat { 42 }
"#,
    )
    .unwrap_or_else(|err| panic!("expected local `answer` below to win, got: {err}"));
}

#[test]
fn non_adjacent_mutual_inductive_family() {
    ok(r#"
theorem check_even(): is_tree(Leaf) = 0 { refl }
inductive Tree { Leaf, Branch(f: Forest) }
fn is_tree(t: Tree) -> Nat {
    match t { Leaf => 0, Branch(_) => 1 }
}
inductive Forest { FNil, FCons(head: Tree, tail: Forest) }
"#);
}

#[test]
fn unmeasured_cyclic_functions_report_demand_cycle() {
    let msg = bad(r#"
fn a(n: Nat) -> Nat { b(n) }
fn b(n: Nat) -> Nat { a(n) }
"#);
    assert!(
        msg.contains("cyclic dependency between declarations")
            && msg.contains("`a`")
            && msg.contains("`b`"),
        "expected cycle diagnostic naming both `a` and `b`, got: {msg}"
    );
}
