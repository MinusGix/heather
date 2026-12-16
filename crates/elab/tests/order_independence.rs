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
fn canonical_parents_can_follow_their_children() {
    ok(r#"
class Base<A> { zero: A }
class Middle<A> extends Base<A> { one: A }
class Child<A> extends Middle<A> { two: A }
instance Child<Nat> { two := 2 }
instance Middle<Nat> { one := 1 }
instance Base<Nat> { zero := 0 }
theorem filled(): Nat::Child.zero = 0 { refl }
theorem inherited(): Nat::Child.one = 1 { refl }
"#);

    // A complete child still owes agreement with a later parent.
    let error = bad(r#"
class Base<A> { zero: A }
class Child<A> extends Base<A> { one: A }
instance Child<Nat> { zero := 1, one := 1 }
instance Base<Nat> { zero := 0 }
"#);
    assert!(error.contains("owes agreement"), "{error}");
}

#[test]
fn an_unrelated_parent_index_can_depend_on_the_child() {
    ok(r#"
class Base<A>(op: A -> A) { zero: A }
class Child<A>(op: A -> A) extends Base<A>(op) { one: A }
fn f(n: Nat) -> Nat { n }
fn g(n: Nat) -> Nat { Succ(n) }
instance Child<Nat>(f) { zero := 0, one := 1 }
fn from_child<A>(op: A -> A, c: Child<A>(op) := infer) -> A { c.one }
instance Base<Nat>(g) { zero := from_child<Nat>(f) }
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

#[test]
fn cyclic_three_modules_types_functions_and_instances() {
    let m_nat = r#"
import m_list;
import m_algebra;
inductive MNat { MZero, MSucc(MNat) }
fn mnat_is_zero(n: MNat) -> Nat {
    match n { MZero => 1, MSucc(_) => 0 }
}
instance MCmp<MNat> {
    is_base := mnat_is_zero
}
theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }
"#;
    let m_list = r#"
import m_nat;
import m_algebra;
inductive MList { MNil, MCons(MNat, MList) }
fn mlist_len(xs: MList) -> MNat {
    match xs { MNil => MZero, MCons(_, t) => MSucc(mlist_len(t)) }
}
theorem check_cmp_from_list(): check_base<MNat>(MZero) = 1 { refl }
"#;
    let m_algebra = r#"
import m_nat;
class MCmp<A> { is_base: A -> Nat }
fn check_base<A>(x: A, c: MCmp<A> := infer) -> Nat { c.is_base(x) }
theorem zero_base(): check_base<MNat>(MZero) = 1 { refl }
"#;

    // Order 1: [m_nat, m_list, m_algebra]
    let mut e1 = Elaborator::with_prelude().expect("prelude");
    e1.elab_cyclic_modules(&[("m_nat", m_nat), ("m_list", m_list), ("m_algebra", m_algebra)])
        .unwrap_or_else(|(i, err)| panic!("order 1 failed at mod {i}: {err}"));

    // Order 2: reversed [m_algebra, m_list, m_nat]
    let mut e2 = Elaborator::with_prelude().expect("prelude");
    e2.elab_cyclic_modules(&[("m_algebra", m_algebra), ("m_list", m_list), ("m_nat", m_nat)])
        .unwrap_or_else(|(i, err)| panic!("order 2 failed at mod {i}: {err}"));
}

#[test]
fn cyclic_tactic_only_import_stays_isolated() {
    let mut e = crate::support::semantic_test_base(&[
        ("logic", include_str!("../../../lib/std/core/logic.hthr")),
        ("bool", include_str!("../../../lib/std/core/bool.hthr")),
        ("nat", include_str!("../../../lib/std/num/nat.hthr")),
        ("option", include_str!("../../../lib/std/core/option.hthr")),
        ("pair", include_str!("../../../lib/std/core/pair.hthr")),
        ("list", include_str!("../../../lib/std/data/list.hthr")),
        ("char", include_str!("../../../lib/std/text/char.hthr")),
        ("string", include_str!("../../../lib/std/text/string.hthr")),
        ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
    ]);

    let m_nat = r#"
import logic;
import m_omega for tactics;
theorem z_eq(): MNat::MZero = MNat::MZero { by m_solve() }
inductive MNat { MZero, MSucc(MNat) }
"#;
    let m_omega = r#"
import tactic;
import m_nat;
fn touch_mnat(n: MNat) -> MNat { n }
fn m_solve() -> Tac<Expr> {
    let _ = touch_mnat(MNat::MZero);
    reflexivity()
}
"#;

    e.elab_cyclic_modules(&[("m_nat", m_nat), ("m_omega", m_omega)])
        .unwrap_or_else(|(i, err)| panic!("cyclic tactic import failed at mod {i}: {err}"));

    // Downstream client importing `m_nat` sees `MNat` and `z_eq`, but NOT `m_omega`'s `touch_mnat`.
    e.elab_module_source(
        "m_client",
        "import m_nat;\ntheorem ok(): MNat::MZero = MNat::MZero { z_eq() }\n",
    )
    .unwrap_or_else(|err| panic!("downstream client failed: {err}"));

    let leak = e.elab_module_source(
        "m_leak",
        "import m_nat;\nfn bad(n: MNat) -> MNat { touch_mnat(n) }\n",
    );
    assert!(
        leak.is_err(),
        "expected `m_omega`'s `touch_mnat` NOT to leak through `m_nat`'s tactic-only import"
    );
}

#[test]
fn cyclic_reexports_and_external_upstream_dependency() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", "fn base_val() -> Nat { 7 }\n")
        .expect("base");

    let mod_a = r#"
export import base;
export import b;
inductive Wrap { MkWrap(Nat) }
fn from_a() -> Nat { from_b(MkWrap(base_val())) }
"#;
    let mod_b = r#"
export import a;
fn from_b(w: Wrap) -> Nat {
    match w { MkWrap(n) => n }
}
"#;
    e.elab_cyclic_modules(&[("a", mod_a), ("b", mod_b)])
        .unwrap_or_else(|(i, err)| panic!("cyclic reexports failed at mod {i}: {err}"));

    // Downstream client imports only `a`, yet gets `base_val`, `Wrap`, `from_a`, and `from_b`.
    e.elab_module_source(
        "client",
        r#"
import a;
theorem check_all(): from_a() = base_val() { refl }
theorem check_reexport(): from_b(MkWrap(base_val())) = 7 { refl }
"#,
    )
    .unwrap_or_else(|err| panic!("client of cyclic reexports failed: {err}"));
}

#[test]
fn cross_file_declaration_cycle_reports_module_qualified_chain() {
    let a = "import b;\nfn f(n: Nat) -> Nat { g(n) }\n";
    let b = "import a;\nfn g(n: Nat) -> Nat { f(n) }\n";
    let mut e = Elaborator::with_prelude().expect("prelude");
    let Err((_, err)) = e.elab_cyclic_modules(&[("a", a), ("b", b)]) else {
        panic!("expected cross-file declaration cycle error");
    };
    let msg = format!("{err}");
    assert!(
        msg.contains("cyclic dependency between declarations")
            && msg.contains("`a::f`")
            && msg.contains("`b::g`"),
        "expected cross-file cycle diagnostic naming `a::f` and `b::g`, got: {msg}"
    );
}
