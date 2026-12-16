//! Acceptance tests for Stage 1b of order-independent declarations
//! (`docs/language/package-order-independence-design.md` §4–§7, §9 Stage 1b):
//! forward references across declarations, type-directed receiver methods,
//! out-of-order designations/instances/evidence, local precedence over
//! unlisted imports, non-adjacent mutual inductives, and cycle diagnostics.

use heather_elab::Elaborator;

#[test]
fn stale_replay_edges_cannot_start_fresh_work_or_diagnose_cycles() {
    use heather_elab::{DeclRecord, DeclReplayProvider, LintProfile};
    use std::collections::BTreeMap;

    // Model inconsistent records left by separate partial checks. Neither
    // declaration has a usable payload. The hint back to the active item
    // must not become a cycle, and the unrelated error must stay hidden.
    struct Hints(Vec<String>);
    impl DeclReplayProvider for Hints {
        fn lookup(&mut self, _: &Elaborator, _: &str, _: &str)
            -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
            None
        }

        fn lookup_with_hints(&mut self, _: &Elaborator, _: &str, source: &str, missing: &mut Vec<String>)
            -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
            let name = source.split_once('\0').unwrap().0;
            self.0.push(name.to_owned());
            missing.push(if name == "root" { "m::broken" } else { "m::root" }.to_owned());
            None
        }
    }
    let mut e = Elaborator::with_prelude().unwrap();
    let src = "fn root() -> Nat { 1 }\nfn broken() -> Nat { unbound_helper() }";
    let mut hints = Hints(Vec::new());
    let out = e.elab_items_on_demand(
        &[("m", src, LintProfile::Default)], &[(0, 0)], Some(&mut hints), true,
    ).unwrap();
    assert_eq!(out.elaborated_items, 1);
    assert_eq!(hints.0, ["root", "broken", "root"]);
    assert!(!e.has_global("m::broken"));
}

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
fn implicit_common_obeys_bare_import_precedence_on_demand() {
    use heather_elab::LintProfile::Default;
    let probe = |client: &str| {
        let mut e = Elaborator::with_prelude().unwrap();
        e.elab_modules_on_demand(&[
            ("common", "fn pick() -> Nat { 1 }", Default),
            ("other", "fn pick() -> Nat { 2 }\nfn value() -> Nat { 3 }", Default),
            ("client", client, Default),
        ], &[2], None, false).map(|_| e)
    };
    let local = probe("theorem check(): pick() = 3 { refl }\nfn pick() -> Nat { 3 }").unwrap();
    assert!(!local.has_global("common::pick"));
    let listed = probe("import other::{pick};\ntheorem check(): pick() = 2 { refl }").unwrap();
    assert!(!listed.has_global("common::pick"));
    // A written path also adds an implicit dependency, but never opens it.
    let path = probe("theorem check(): pick() = 1 { refl }\nfn three() -> Nat { other::value() }").unwrap();
    assert!(path.has_global("common::pick"));
    assert!(!path.has_global("other::pick"));
    let (_, err) = probe("import other;\nfn result() -> Nat { pick() }")
        .err().expect("distinct unlisted origins must be ambiguous");
    assert!(err.to_string().contains("ambiguous"), "{err}");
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
fn the_matching_index_still_supplies_the_canonical_parent() {
    let src = r#"
class Base<A>(op: A -> A) { zero: A }
class Child<A>(op: A -> A) extends Base<A>(op) { one: A }
fn f(n: Nat) -> Nat { n }
instance Child<Nat>(f) { one := 1 }
instance Base<Nat>(f) { zero := 0 }
"#;
    ok(src);
    let error = bad(&src.replace("one := 1", "zero := 2, one := 1"));
    assert!(error.contains("owes agreement"), "{error}");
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

#[test]
fn child_instance_demands_unvisited_ancestor_instance() {
    // Regression for `rat.hthr`: when a child instance (`Child<T>`) is demanded
    // out of order (or written above its parent `Base<T>`), `elab_instance` must
    // demand the unvisited ancestor instance so fill-by-reference finds it.
    ok(r#"
class Base<A> {
    base_val: A,
}
class Child<A> extends Base<A> {
    child_val: A,
}
fn use_child(c: Child<Nat> := infer) -> Nat { c.base_val }
instance Child<Nat> {
    child_val := 2,
}
instance Base<Nat> {
    base_val := 1,
}
theorem check_val(): use_child() = 1 { refl }
"#);
}

#[test]
fn semantic_test_base_and_library_handle_cyclic_module_slices() {
    let base = "fn seed() -> Nat { 5 }\n";
    let left = r#"
import cyc_base;
import cyc_right;
inductive PairWrap { MkWrap(n: Nat) }
fn wrap_seed() -> Nat { unwrap_add(MkWrap(seed())) }
"#;
    let right = r#"
import cyc_left;
fn unwrap_add(w: PairWrap) -> Nat {
    match w { MkWrap(n) => Succ(n) }
}
theorem right_check(): wrap_seed() = 6 { refl }
"#;
    let after = r#"
import cyc_left;
theorem after_check(): wrap_seed() = 6 { refl }
"#;

    // Flat slice with acyclic prefix + cyclic SCC + downstream module works
    // directly through `support::semantic_test_base` (with `.hmi` prefix +
    // `elab_cyclic_modules` for the SCC).
    let modules = &[
        ("cyc_base", base),
        ("cyc_right", right),
        ("cyc_left", left),
        ("cyc_after", after),
    ];
    let mut e1 = crate::support::semantic_test_base(modules);
    e1.elab_module_source(
        "cyc_client",
        "import cyc_left;\nimport cyc_right;\nimport cyc_after;\ntheorem ok(): wrap_seed() = 6 { after_check() }\ntheorem ok2(): wrap_seed() = 6 { right_check() }\n",
    )
    .unwrap_or_else(|err| panic!("client of semantic_test_base cyclic slice failed: {err}"));

    // `support::library` handles the same cyclic slice directly too.
    let mut e2 = crate::support::library(modules);
    e2.elab_module_source(
        "cyc_client_lib",
        "import cyc_left;\nimport cyc_after;\ntheorem ok(): wrap_seed() = 6 { after_check() }\n",
    )
    .unwrap_or_else(|err| panic!("client of support::library cyclic slice failed: {err}"));
}

/// Regression for post-commit `check_recursion_meaning` (`--review` /
/// `--meaning-check`) and `mutual_rec::callees` when a recursive `fn`'s
/// parameter shadows a later top-level `fn` that calls it (as in
/// `lib/std/tactic/tactic.hthr`'s `blocker_among` / `blocker`).
#[test]
fn review_recursion_meaning_with_param_shadowing_later_fn() {
    let src = r#"
fn step_among(n: Nat, step: Nat -> Nat) -> Nat {
    match n {
        Zero => step(0),
        Succ(k) => step_among(k, step),
    }
}

fn step(fuel: Nat) -> Nat {
    match fuel {
        Zero => 0,
        Succ(f) => step_among(f, λ x => step(f)),
    }
}
"#;
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let errs = e.check_module_source("shadow_meaning", src);
    assert!(
        errs.is_empty(),
        "review mode with parameter shadowing a later recursive fn must not report a false cycle: {errs:?}"
    );

    let mut e2 = Elaborator::with_prelude().expect("prelude");
    e2.set_meaning_check(true);
    let errs2 = e2.check_module_source("shadow_meaning_strict", src);
    assert!(
        errs2.is_empty(),
        "meaning-check mode must not report a false cycle: {errs2:?}"
    );
}

/// Regression for `lib/std/algebra/big_operator.hthr` + `ordered_field.hthr`:
/// (1) demanding a parent class (`Base<Nat>`) must also demand a subclass
///     instance (`instance Sub<Nat>`) that synthesizes `Base<Nat>`;
/// (2) elaborating an explicit `instance Mid<Nat>` must NOT invert into its
///     own subclass `instance Leaf<Nat>` while checking ancestors of `Mid`.
#[test]
fn subclass_instance_demand_synthesizes_parent_without_inverting_hierarchy() {
    // Part 1: parent goal above a subclass instance that synthesizes Base<Nat>.
    ok(r#"
class Base<A> {
    base_val: A,
}
class Sub<A> extends Base<A> {
    sub_val: A,
}
fn use_base(b: Base<Nat> := infer) -> Nat { b.base_val }
theorem check_synth(): use_base() = 7 { refl }
instance Sub<Nat> {
    base_val := 7,
    sub_val := 9,
}
"#);

    // Part 2: Mid extends Base; Leaf extends Mid; Base is NOT explicitly
    // declared for Nat, so Mid synthesizes Base while Leaf inherits from Mid.
    ok(r#"
class Base<A> {
    base_val: A,
}
class Mid<A> extends Base<A> {
    mid_val: A,
}
class Leaf<A> extends Mid<A> {
    leaf_val: A,
}
instance Mid<Nat> {
    base_val := 1,
    mid_val := 2,
}
instance Leaf<Nat> {
    leaf_val := 3,
}
fn read_leaf(l: Leaf<Nat> := infer) -> Nat { l.mid_val }
theorem check_leaf(): read_leaf() = 2 { refl }
"#);
}

/// Regression for `lib/native/bytes_level/bytes_level.hthr`:
/// a recursive type-owned method `Body::run` calling `inner.run(...)` via dot
/// syntax must recognize its own `SelfRef` before probing bare `run`, so a
/// later bare `fn run` that calls `Body::run` does not cause a false cycle.
#[test]
fn recursive_dot_method_does_not_demand_later_bare_fn_with_same_name() {
    ok(r#"
inductive Body {
    Leaf(n: Nat),
    Wrap(inner: Body),
}

inductive Prog {
    MkProg(body: Body),
}

fn Body::run(self: Body) -> Nat {
    match self {
        Leaf(n) => n,
        Wrap(inner) => inner.run(),
    }
}

fn run(p: Prog) -> Nat {
    match p {
        MkProg(b) => b.run(),
    }
}

theorem check_run(): run(MkProg(Wrap(Leaf(4)))) = 4 { refl }
"#);
}

/// Regression for `lib/std/core/bool.hthr` + `lib/std/num/nat.hthr`:
/// (1) a local constructor (`bool::False`) must not shadow an imported
///     inductive type (`logic::False`) when kind-restricted demand lookup asks
///     for `NameKind::Inductive`;
/// (2) projecting a record field (`.mpr`) off a call to a forward-declared
///     function whose return type is an unvisited record must demand the
///     callee and record rather than falling through to bare method lookup.
#[test]
fn kind_filtered_demand_and_forward_record_field_projection() {
    let modules = &[
        (
            "kf_logic",
            r#"
inductive False {}
inductive True { Trivial }
record BiImpl<P, Q> { mp: P -> Q, mpr: Q -> P }
"#,
        ),
        (
            "kf_client",
            r#"
import kf_logic;
inductive Bit { False, True }

fn Bit::as_prop(self b: Bit) -> Type {
    match b {
        False => False,
        True => True,
    }
}

theorem use_mpr(t: True): True {
    id_bi().mpr(t)
}

theorem id_bi(): BiImpl<True, True> {
    BiImpl(mp := λ x => x, mpr := λ x => x)
}
"#,
        ),
    ];
    let mut e = crate::support::library(modules);
    e.elab_module_source(
        "kf_probe",
        "import kf_logic;\nimport kf_client;\ntheorem check(): use_mpr(Trivial) = Trivial { refl }\n",
    )
    .unwrap_or_else(|err| panic!("kind-filtered demand + forward record field failed: {err}"));
}

/// Regression for recursive methods whose bare name matches a later top-level
/// function (e.g. `bytes_level::Body::run` / `bytes_level::run` and
/// `bytes_level_canonical::Body::run_canonical` / `run_canonical`). Over-applied
/// recursive method calls (`self.run(k)(x)`), local-type method calls, and
/// imported-type method calls must resolve to `cx.selfref` without demanding
/// the same-named top-level function.
#[test]
fn recursive_method_does_not_demand_same_named_later_fn() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let def_mod = r#"
inductive Body { Leaf(n: Nat), Seq(a: Body, b: Body) }

fn Body::run(self b: Body) -> Nat -> Nat {
    match b {
        Leaf(n) => λ x => n,
        Seq(a, c) => λ x => c.run(a.run(x)),
    }
}

fn run(x: Nat, b: Body) -> Nat { b.run(x) }
"#;
    e.elab_module_source("rec_method_local", def_mod)
        .unwrap_or_else(|err| panic!("local recursive method with same-named fn failed: {err}"));

    let imp_mod = r#"
import rec_method_local;

fn Body::run_imp(self b: Body) -> Nat -> Nat {
    match b {
        Leaf(n) => λ x => n,
        Seq(a, c) => λ x => c.run_imp(a.run_imp(x)),
    }
}

fn run_imp(x: Nat, b: Body) -> Nat { b.run_imp(x) }
"#;
    e.elab_module_source("rec_method_imported", imp_mod)
        .unwrap_or_else(|err| panic!("imported recursive method with same-named fn failed: {err}"));
}

/// Regression for `lib/std/text/string.hthr`:
/// resolving a class goal at a `record` carrier (`MyDec<MyChar>`) must extract
/// the carrier head from the record's type code (`TmSigma` tag) rather than
/// falling back to `carrier = None` and spuriously demanding `instance MyDec<MyStr>`
/// while `str_dec` is on the demand stack.
#[test]
fn record_carrier_instance_demand_does_not_cycle_with_same_module_instance() {
    let modules = &[
        (
            "rc_char",
            r#"
class MyDec<A> { tag_num: A -> Nat }
record MyChar { code: Nat }
instance MyDec<MyChar> { tag_num := λ c => c.code }
fn run_dec<A: MyDec>(x: A) -> Nat { A.tag_num(x) }
"#,
        ),
        (
            "rc_str",
            r#"
import rc_char;
record MyStr { ch: MyChar }
fn str_dec(s: MyStr) -> Nat { run_dec(s.ch) }
instance MyDec<MyStr> { tag_num := str_dec }
"#,
        ),
    ];
    let mut e = crate::support::library(modules);
    e.elab_module_source(
        "rc_probe",
        "import rc_char;\nimport rc_str;\ntheorem ok(): run_dec(MyStr(ch := MyChar(code := 5))) = 5 { refl }\n",
    )
    .unwrap_or_else(|err| panic!("record carrier instance demand failed: {err}"));
}

/// Regression for `lib/std/num/int.hthr` (`CommMonoid<Int>` / `Group<Int>`) and
/// `lib/std/algebra/ordered_field.hthr`:
/// (1) single-file `DemandIndex` must seed external committed class hierarchies
///     so demanding `SibB<Nat>` finds earlier sibling `SibA<Nat>` synthesizing
///     their shared `Base<Nat>` ancestor;
/// (2) `SibA<Nat>` elaborating first must NOT invert into later same-module
///     sibling `SibB<Nat>`.
#[test]
fn sibling_subclass_instances_seed_external_hierarchy_without_inverting() {
    let ext_alg = r#"
class Base<A> { base_v: A }
class SibA<A> extends Base<A> { a_v: A }
class SibB<A> extends Base<A> { b_v: A }
fn read_sib_b<A: SibB>() -> A { A.base_v }
"#;
    // Case 1: SibB demanded first (by theorem above both instances) must demand
    // earlier SibA (synthesizing Base), which in turn must NOT invert into SibB.
    let client1 = r#"
import ext_alg;
theorem use_b(): read_sib_b<Nat>() = 1 { refl }
instance SibA<Nat> { base_v := 1, a_v := 2 }
instance SibB<Nat> { b_v := 3 }
"#;
    // Case 2: normal top-to-bottom order (SibA runs first, must not invert into SibB).
    let client2 = r#"
import ext_alg;
instance SibA<Nat> { base_v := 1, a_v := 2 }
instance SibB<Nat> { b_v := 3 }
theorem use_b2(): read_sib_b<Nat>() = 1 { refl }
"#;
    let mut e = crate::support::library(&[("ext_alg", ext_alg)]);
    e.elab_module_source("sib_client1", client1)
        .unwrap_or_else(|err| panic!("sibling subclass client1 failed: {err}"));
    let mut e2 = crate::support::library(&[("ext_alg", ext_alg)]);
    e2.elab_module_source("sib_client2", client2)
        .unwrap_or_else(|err| panic!("sibling subclass client2 failed: {err}"));
}

/// Regression for `issues/cache-replay-bind-tac-instance-missing.md`:
/// post-commit `register_w_canon` / `register_gen_defs` must keep demand active
/// so a tier-2 W-encoded inductive (like `Tac<A>`) demanded before its field
/// types (`Req`, `Resp`) rolls back, materializes those dependencies, and
/// registers `D#canon` so higher-kinded `Bind<D>` (`let g <- …;`) resolves.
#[test]
fn tier2_bind_carrier_demands_field_deps_for_w_canon() {
    let src = r#"
fn f() -> FwdTac<Nat> { let g <- fgoal(); fpure(g) }
inductive FwdTac<A> { FPure(a: A), FAsk(r: FwdReq, k: FwdResp(r) -> FwdTac<A>) }
inductive FwdReq { FGo }
fn FwdResp(r: FwdReq) -> Type { match r { FGo => Nat } }
fn fpure<A>(a: A) -> FwdTac<A> { FPure(a) }
fn fgoal() -> FwdTac<Nat> { FAsk(FGo, λ x => FPure(x)) }
fn FwdTac::bind<A, B>(self t: FwdTac<A>, k: A -> FwdTac<B>) -> FwdTac<B> {
    match t { FPure(a) => k(a), FAsk(r, cont) => FAsk(r, λ x => cont(x).bind(k)) }
}
instance Bind<FwdTac> { bind := FwdTac::bind }
"#;
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("fwd_tac", src)
        .unwrap_or_else(|err| panic!("forward-referenced tier-2 Bind carrier failed: {err}"));
}
