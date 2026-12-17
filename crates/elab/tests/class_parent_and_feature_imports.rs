//! Wave E Track #2: Leaky class-parent & feature import boundaries:
//! - `issues/class-parent-names-resolve-in-client-scope.md`
//! - `issues/literal-classes-need-importing.md`
//! - `issues/feature-implicit-module-dependencies.md` (`while` / `loop::Pass`, `∑` / `MonoidRel::range`)

use std::sync::OnceLock;

use heather_elab::{Elaborator, SemanticImage};

use crate::support;

const BITVEC_ONLY_MODULES: &[(&str, &str)] = &[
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
    ("bitvec", include_str!("../../../lib/std/bitvec/bitvec.hthr")),
];

const BITVEC_BYTE_MODULES: &[(&str, &str)] = &[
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
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("bitvec", include_str!("../../../lib/std/bitvec/bitvec.hthr")),
    ("byte", include_str!("../../../lib/std/bitvec/byte.hthr")),
];

const BIG_OP_MODULES: &[(&str, &str)] = &[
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
    ("order", include_str!("../../../lib/std/algebra/order.hthr")),
    ("semiring", include_str!("../../../lib/std/algebra/semiring.hthr")),
    ("omega", include_str!("../../../lib/std/tactic/omega.hthr")),
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("mono_laws", include_str!("../../../lib/std/tactic/mono_laws.hthr")),
    ("ring", include_str!("../../../lib/std/tactic/ring.hthr")),
    ("linarith", include_str!("../../../lib/std/tactic/linarith.hthr")),
    ("ordered_field", include_str!("../../../lib/std/algebra/ordered_field.hthr")),
    ("big_operator", include_str!("../../../lib/std/algebra/big_operator.hthr")),
];

const LOOP_MODULES: &[(&str, &str)] = &[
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
    ("loop", include_str!("../../../lib/std/core/loop.hthr")),
];

const NO_LOOP_MODULES: &[(&str, &str)] = &[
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

static BITVEC_ONLY_BASE: OnceLock<SemanticImage> = OnceLock::new();
static BITVEC_BYTE_BASE: OnceLock<SemanticImage> = OnceLock::new();
static BIG_OP_BASE: OnceLock<SemanticImage> = OnceLock::new();
static LOOP_BASE: OnceLock<SemanticImage> = OnceLock::new();
static NO_LOOP_BASE: OnceLock<SemanticImage> = OnceLock::new();

fn bitvec_only_elab() -> Elaborator {
    BITVEC_ONLY_BASE
        .get_or_init(|| support::semantic_test_base(BITVEC_ONLY_MODULES).semantic_image())
        .elaborator()
}

fn bitvec_byte_elab() -> Elaborator {
    BITVEC_BYTE_BASE
        .get_or_init(|| support::semantic_test_base(BITVEC_BYTE_MODULES).semantic_image())
        .elaborator()
}

fn big_op_elab() -> Elaborator {
    BIG_OP_BASE
        .get_or_init(|| support::semantic_test_base(BIG_OP_MODULES).semantic_image())
        .elaborator()
}

fn loop_elab() -> Elaborator {
    LOOP_BASE
        .get_or_init(|| support::semantic_test_base(LOOP_MODULES).semantic_image())
        .elaborator()
}

fn no_loop_elab() -> Elaborator {
    NO_LOOP_BASE
        .get_or_init(|| support::semantic_test_base(NO_LOOP_MODULES).semantic_image())
        .elaborator()
}

// ---------------------------------------------------------------------------
// Piece A: Class parent names resolve in declaring scope, not client scope.

#[test]
fn inherited_fields_distinguish_unit_from_a_constructor_named_true() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("flags", "inductive Flag { True, False }").unwrap();
    e.elab_module_source("parent", r#"
        import flags;
        class Parent<A> { unit: A -> True, flag: True = True }
    "#).unwrap();
    e.elab_module_source("child", r#"
        import parent;
        class Child<A> extends Parent<A> { tag: Nat }
        instance Child<Nat> { unit := λ _ => trivial, flag := refl, tag := 0 }
    "#).unwrap();
}

#[test]
fn class_parents_resolve_in_declaring_scope_for_fn_section_instance_and_subclass() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source(
        "mod_a",
        r#"
inductive Tag { MkTag }
fn my_id<A>(x: A, y: A) -> Type { x = y }

class Parent<A>(R: A -> A -> Type) {
    refl_p: (x: A) -> R(x, x),
}

class TaggedParent<A>(R: A -> A -> Type) {
    t_refl: (x: A) -> R(x, x),
}

class DataParent<A>(R: A -> A -> Type) {
    tag_val: Tag,
    d_refl: (x: A) -> R(x, x),
}

fn base_eq(x: Nat, y: Nat) -> Type { x = y }
instance TaggedParent<Nat>(base_eq) {
    t_refl := λ x => refl,
}
"#,
    )
    .expect("mod_a");

    e.elab_module_source(
        "mod_b",
        r#"
import mod_a;

class Child<A>(R: A -> A -> Type) extends Parent<A>(R) {
    sym_p: (x: A, y: A) -> R(x, y) -> R(y, x),
}

class IdChild<A> extends Parent<A>(my_id<A>) {
    id_extra: (x: A) -> x = x,
}

class WithTag<A>(R: A -> A -> Type) extends TaggedParent<A>(R) as weak {
    own_p: (x: A) -> R(x, x),
}

class SharedChild<A>(R: A -> A -> Type) extends Parent<A>(R), Child<A>(R) as sub {
    shared_extra: (x: A) -> R(x, x),
}

class DataChild<A>(R: A -> A -> Type) extends DataParent<A>(R) {}

fn exposed_eq(x: Nat, y: Nat) -> Type { mod_a::base_eq(x, y) }
"#,
    )
    .expect("mod_b");

    // 1. fn and section over Child / WithTag work without importing mod_a.
    e.elab_module_source(
        "client_fn_section",
        r#"
import mod_b;

fn use_child<T: Child(R)>(R: T -> T -> Type, x: T) -> R(x, x) {
    T.refl_p(x)
}

section<T: WithTag(R)>(R: T -> T -> Type) {
    fn use_tagged(x: T) -> R(x, x) { T.own_p(x) }
}
"#,
    )
    .expect("fn and section should not require importing parent module");

    // 2. instance Child<Nat>(nat_eq) synthesizes canonical Parent<Nat>(nat_eq)
    //    without importing mod_a.
    e.elab_module_source(
        "client_inst_child",
        r#"
import mod_b;

fn nat_eq(x: Nat, y: Nat) -> Type { x = y }

instance Child<Nat>(nat_eq) {
    refl_p := λ x => refl,
    sym_p := λ x y h => sym(h),
}
"#,
    )
    .expect("instance of Child should synthesize Parent without importing mod_a");

    // 3. instance IdChild<Nat> with computed parent index `my_id<A>` works
    //    without importing mod_a.
    e.elab_module_source(
        "client_inst_id",
        r#"
import mod_b;

instance IdChild<Nat> {
    refl_p := λ x => refl,
    id_extra := λ x => refl,
}
"#,
    )
    .expect("instance with computed parent index should not require importing mod_a");

    // 4. instance WithTag<Nat> with a direct tagged parent works without
    //    importing mod_a.
    e.elab_module_source(
        "client_inst_tagged",
        r#"
import mod_b;

fn nat_eq2(x: Nat, y: Nat) -> Type { x = y }

instance WithTag<Nat>(nat_eq2) {
    weak := mod_a::TaggedParent(λ x => refl),
    own_p := λ x => refl,
}
"#,
    )
    .expect("instance with tagged parent should not require importing mod_a");

    // 5. instance SharedChild<Nat> checks shared-ancestor agreement without
    //    importing mod_a.
    e.elab_module_source(
        "client_inst_shared",
        r#"
import mod_b;

fn nat_eq3(x: Nat, y: Nat) -> Type { x = y }

instance SharedChild<Nat>(nat_eq3) {
    refl_p := λ x => refl,
    sub := Child(λ x => refl, λ x y h => sym(h)),
    shared_extra := λ x => refl,
}
"#,
    )
    .expect("instance with shared ancestor under tag should not require importing mod_a");

    // 6. Subclassing DataChild whose inherited field mentions mod_a's `Tag`
    //    works in a client that imports only mod_b.
    e.elab_module_source(
        "client_sub",
        r#"
import mod_b;

class GrandChild<A>(R: A -> A -> Type) extends DataChild<A>(R) {}

fn use_gc<A: GrandChild(R)>(R: A -> A -> Type, x: A) -> R(x, x) {
    A.d_refl(x)
}
"#,
    )
    .expect("subclassing DataChild with inherited field type from mod_a should work");

    // 7. Negative control: writing `Parent` directly without importing mod_a
    //    is STILL refused.
    let err_fn = e
        .elab_module_source(
            "client_direct_parent_fn",
            "import mod_b;\nfn bad<T: Parent(R)>(R: T -> T -> Type, x: T) -> R(x, x) { T.refl_p(x) }\n",
        )
        .expect_err("writing bare Parent directly without importing mod_a must fail");
    assert!(
        err_fn.to_string().contains("Parent"),
        "expected error naming Parent, got: {err_fn}"
    );

    let err_inst = e
        .elab_module_source(
            "client_direct_parent_inst",
            "import mod_b;\nfn r(x: Nat, y: Nat) -> Type { x = y }\ninstance Parent<Nat>(r) { refl_p := λ x => refl }\n",
        )
        .expect_err("declaring instance of bare Parent without importing mod_a must fail");
    assert!(
        err_inst.to_string().contains("Parent"),
        "expected error naming Parent, got: {err_inst}"
    );
}

#[test]
fn pseudo_order_section_and_ordered_sign_work_without_import_order() {
    let mut e = big_op_elab();

    // Real stdlib symptom from issues/class-parent-names-resolve-in-client-scope.md:
    // opening `section<A: PseudoOrder(≈, <, <=)>` without `import order;`.
    e.elab_module_source(
        "pseudo_order_no_order",
        r#"
import logic;
import ordered_field;

section<A: PseudoOrder(≈, <, <=)> {
    theorem test_locate(a, b, x: A, h: a < b): a < x ∨ x < b { A.rel_cotrans(a, b, x, h) }
    theorem test_le_refl(x: A): x <= x { A.le_preorder.rel_refl(x) }
}
"#,
    )
    .expect("section<A: PseudoOrder(...)> should check without `import order;`");

    // Real stdlib `ordered_sign.hthr` no longer needs the workaround `import order;`.
    let ordered_sign = include_str!("../../../lib/std/algebra/ordered_sign.hthr");
    assert!(
        !ordered_sign.contains("import order;"),
        "expected ordered_sign.hthr to omit the dead workaround `import order;`"
    );
    e.elab_module_source("ordered_sign_probe", ordered_sign)
        .expect("ordered_sign should check without `import order;`");
}

// ---------------------------------------------------------------------------
// Piece B: `while` uses qualified `loop::Loop` / `loop::Pass` / `loop::Again` / `loop::Done`.

const SIMPLE_WHILE_BODY: &str = r#"
fn count_down(n: Nat) -> Nat {
    let mut i: Nat = n;
    let mut acc: Nat = 0;
    while 1 <= i decreases i {
        acc := acc + 1;
        i := i - 1;
    }
    acc
}

theorem count_down_3(): count_down(3) = 3 { refl }
"#;

#[test]
fn while_works_when_loop_is_qualified_only_and_shadowed() {
    let mut e = loop_elab();
    // `loop_bridge` imports `loop` without exporting `Loop` or `Pass`, so `loop`
    // is strictly qualified-only in `client`.
    e.elab_module_source("loop_bridge", "import loop;\n")
        .expect("loop_bridge");

    let src = format!(
        r#"
import nat;
import omega;
import loop_bridge;

inductive Pass {{ LocalPass }}
inductive Loop {{ LocalLoop }}

fn mk_local() -> Pass {{ LocalPass }}

{SIMPLE_WHILE_BODY}
"#
    );
    e.elab_module_source("while_qualified_client", &src)
        .expect("`while` should elaborate via qualified `loop::*` even when Pass/Loop are shadowed");

    // `loops::tested` emits qualified `bool::decide_bit<P>()`; verify that
    // `Inference::reduced_decision` still reduces it to the instance's own bit
    // (`Nat::leb`) so downstream reflectors (like `owned fn`) never see raw
    // unreduced `bool::decide_bit`.
    let find_abs = |key: &str| {
        (0..e.psi().bindings.len())
            .find(|&abs| e.global_key_at(abs) == Some(key))
            .unwrap_or_else(|| panic!("{key} must be declared"))
    };
    let decide_bit_abs = find_abs("bool::decide_bit");
    let step_abs = find_abs("while_qualified_client::count_down#step");
    let step_body = match &e.psi().bindings[step_abs] {
        heather_kernel::term::GlobalBinding::Tm { body: Some(b), .. } => b.clone(),
        _ => panic!("expected transparent body for count_down#step"),
    };
    let mut collector = heather_kernel::subst::GlobalPositionCollector::new();
    collector
        .collect_tm(step_abs, &step_body)
        .expect("collect count_down#step refs");
    let refs = collector.into_positions();
    assert!(
        !refs.contains(&decide_bit_abs),
        "count_down#step should reduce `bool::decide_bit` to `Nat::leb` instead of leaving raw `bool::decide_bit` in body"
    );

    // Negative control: bare `Pass` refers to the client's local inductive, not
    // `loop::Pass`, and `loop::Pass` is not imported bare.
    let mut e2 = loop_elab();
    e2.elab_module_source("loop_bridge", "import loop;\n")
        .expect("loop_bridge");
    let err = e2
        .elab_module_source(
            "bare_pass_absent",
            "import nat;\nimport loop_bridge;\nfn nope(p: Loop<Nat, Nat>) -> Nat { 0 }\n",
        )
        .expect_err("bare Loop must not be in scope through loop_bridge");
    assert!(
        err.to_string().contains("Loop"),
        "expected error naming Loop, got: {err}"
    );
}

#[test]
fn while_without_loop_in_closure_refuses_clearly_even_with_local_pass() {
    for (name, extra) in [
        ("while_no_loop", ""),
        ("while_no_loop_local_pass", "inductive Pass { LocalPass }\n"),
    ] {
        let mut e = no_loop_elab();
        let src = format!("import nat;\nimport omega;\n{extra}{SIMPLE_WHILE_BODY}");
        let err = e
            .elab_module_source(name, &src)
            .expect_err("`while` without `loop` in closure must fail");
        let msg = err.to_string();
        assert!(
            msg.contains("this module needs `import loop;`"),
            "[{name}] expected clear `import loop;` diagnostic, got: {msg}"
        );
    }
}

// ---------------------------------------------------------------------------
// Piece C1: Character literals at `BitVec(8)` (`issues/literal-classes-need-importing.md`).

#[test]
fn byte_char_literal_diagnostic_names_char_literal_and_import_byte() {
    // 1. Without `char` or `byte` loaded in the session at all (`import bitvec;` only).
    let mut e_only = bitvec_only_elab();
    let err = e_only
        .elab_module_source("byte_char_no_char", "import bitvec;\nfn f() -> BitVec(8) { 'a' }\n")
        .expect_err("`'a'` at BitVec(8) without `byte` must fail");
    let msg = err.to_string();
    assert!(
        msg.contains("CharLiteral") && msg.contains("import byte;"),
        "expected `CharLiteral` and `import byte;`, got: {msg}"
    );
    assert!(
        !msg.contains("add `import char;`"),
        "must not misleadingly suggest `add import char;`, got: {msg}"
    );

    // 2. With `char` loaded in the session (not imported), `import bitvec;` only.
    let mut e_loaded = bitvec_byte_elab();
    let err2 = e_loaded
        .elab_module_source("byte_char_session_has_char", "import bitvec;\nfn f() -> BitVec(8) { 'a' }\n")
        .expect_err("`'a'` at BitVec(8) without `byte` must fail");
    let msg2 = err2.to_string();
    assert!(
        msg2.contains("CharLiteral") && msg2.contains("import byte;"),
        "expected `CharLiteral` and `import byte;`, got: {msg2}"
    );

    // 3. With `import bitvec; import char;` (still missing `import byte;`).
    let mut e_char = bitvec_byte_elab();
    let err3 = e_char
        .elab_module_source(
            "byte_char_with_char",
            "import bitvec;\nimport char;\nfn f() -> BitVec(8) { 'a' }\n",
        )
        .expect_err("`'a'` at BitVec(8) with `char` but without `byte` must fail");
    let msg3 = err3.to_string();
    assert!(
        msg3.contains("CharLiteral") && msg3.contains("import byte;"),
        "expected `CharLiteral` and `import byte;`, got: {msg3}"
    );

    // 4. Positive control: `import bitvec; import byte;` (no `import char;`) succeeds.
    let mut e_ok = bitvec_byte_elab();
    e_ok.elab_module_source(
        "byte_char_ok",
        r#"
import bitvec;
import byte;

fn letter_a() -> BitVec(8) { 'a' }
theorem letter_a_code(): letter_a().toNat() = 97 { refl }
"#,
    )
    .expect("`'a'` at BitVec(8) with `import bitvec; import byte;` should succeed");

    // 5. Inference-position control without `char`: still suggests `import char;`.
    let mut e_infer = bitvec_only_elab();
    let err_infer = e_infer
        .elab_module_source("char_infer_no_char", "fn f() -> Nat { let c = 'a'; 0 }\n")
        .expect_err("inference-position `'a'` without `char` must fail");
    assert!(
        err_infer.to_string().contains("import char;"),
        "expected `import char;` for bare char literal, got: {err_infer}"
    );
}

// ---------------------------------------------------------------------------
// Piece C2: `∑` / `MonoidRel::range` resolution and missing-instance diagnostics.

#[test]
fn big_op_sum_at_nat_works_with_big_operator_and_diagnoses_missing_instances() {
    let mut e = big_op_elab();

    // 1. Previously failed with `cannot infer the implicit arguments needed for
    //    MonoidRel<A>(≈, op) in MonoidRel::range` because `solver_class_ref`
    //    could not resolve `MonoidRel` from the unqualified member name
    //    `MonoidRel::range`. Now succeeds with `import nat; import relation;
    //    import big_operator;` (and even without `import relation;`!).
    e.elab_module_source(
        "sum_nat_with_big_op",
        r#"
import nat;
import relation;
import big_operator;

theorem sum_zero(f: Nat -> Nat): (∑ k < 0, f(k)) = 0 { refl }
"#,
    )
    .expect("`∑ k < 0, f(k) = 0` should check with `import nat; import relation; import big_operator;`");

    e.elab_module_source(
        "sum_nat_minimal",
        r#"
import nat;
import big_operator;

theorem sum_zero_min(f: Nat -> Nat): (∑ k < 0, f(k)) = 0 { refl }
"#,
    )
    .expect("`∑ k < 0, f(k) = 0` should check with `import nat; import big_operator;`");

    // 2. When instances are hidden, reports a `MonoidRel` missing-instance
    //    resolution failure rather than asking for `@MonoidRel::range(…)`.
    let err_no_inst = e
        .elab_module_source(
            "sum_nat_hiding_instances",
            r#"
import nat;
import big_operator hiding instances;

theorem z(f: Nat -> Nat): (∑ k < 0, f(k)) = 0 { refl }
"#,
        )
        .expect_err("`∑` with hidden instances must fail");
    let msg_no_inst = err_no_inst.to_string();
    assert!(
        msg_no_inst.contains("MonoidRel") && !msg_no_inst.contains("cannot infer the implicit arguments"),
        "expected missing-instance resolution error for MonoidRel, got: {msg_no_inst}"
    );

    // 3. When designations are absent (hiding designations or a custom carrier
    //    with no `≈` / `MonoidRel`), gives a clear diagnostic naming `∑`/`∏`,
    //    `MonoidRel`, and `import semiring;`.
    let err_no_desig = e
        .elab_module_source(
            "sum_nat_hiding_designations",
            r#"
import nat;
import big_operator hiding designations;

theorem z(f: Nat -> Nat): (∑ k < 0, f(k)) = 0 { refl }
"#,
        )
        .expect_err("`∑` with hidden designations must fail");
    let msg_no_desig = err_no_desig.to_string();
    assert!(
        msg_no_desig.contains("∑")
            && msg_no_desig.contains("MonoidRel")
            && msg_no_desig.contains("import semiring;"),
        "expected clear big-op diagnostic naming ∑, MonoidRel, and import semiring;, got: {msg_no_desig}"
    );
}
