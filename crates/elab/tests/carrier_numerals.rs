//! Carrier anchors through nested operator notation. No standard-library
//! imports: a second carrier exercises the protocol without an Int special case.

use heather_elab::Elaborator;

const KIT: &str = r#"
class Numeral<A> { ofNat: Nat -> A }
inductive Sign { Pos(n: Nat), Neg(n: Nat) }
instance Numeral<Sign> { ofNat := Pos }
fn flip(a: Sign) -> Sign {
    match a { Pos(n) => Neg(n), Neg(n) => Pos(n) }
}
fn pick(a: Sign, b: Sign) -> Sign { a }
fn add(a: Nat, b: Nat) -> Nat {
    match a { Zero => b, Succ(n, ih) => Succ(ih) }
}
designation prefix - at Sign := flip
designation + at Sign := pick
designation + at Nat := add
fn as_sign(a: Sign) -> Sign { a }
"#;

fn check(src: &str) {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_source(KIT).expect("numeral carrier kit");
    if let Err(error) = e.elab_source(src) {
        panic!("{}", error.render(src));
    }
}

#[test]
fn expected_carrier_reaches_negative_numerals_at_checking_boundaries() {
    check(r#"
fn direct() -> Sign { -1 }
fn argument() -> Sign { as_sign(-1) }
fn nested() -> Sign { as_sign(--1) }
fn arithmetic() -> Sign { -(1 + -2) }
fn local() -> Sign { let a: Sign = -1; a }
fn value_call(f: Sign -> Sign) -> Sign { f(-1) }
record Box { value: Sign }
fn record_value() -> Box { Box { value: -1 } }
fn generic<A: Numeral>() -> A { 3 }
fn generic_call<A: Numeral>(f: A -> A) -> A { f(3) }
fn generic_op<A: Numeral>(op as +: A -> A -> A) -> A { 1 + 2 }
theorem direct_value(): direct() = Neg(1) { refl }
theorem argument_value(): argument() = Neg(1) { refl }
theorem nested_value(): nested() = Pos(1) { refl }
theorem arithmetic_value(): arithmetic() = Neg(1) { refl }
theorem local_value(): local() = Neg(1) { refl }
theorem value_call_value(): value_call(as_sign) = Neg(1) { refl }
theorem field_value(): record_value().value = Neg(1) { refl }
theorem generic_value(): generic<Sign>() = Pos(3) { refl }
theorem generic_call_value(): generic_call<Sign>(as_sign) = Pos(3) { refl }
theorem generic_op_value(): generic_op<Sign>(pick) = Pos(1) { refl }
"#);
}

#[test]
fn nested_operand_supplies_the_carrier_in_inference_position() {
    check(r#"
fn under_prefix(a: Sign) -> Sign { let b = -(1 + a); b }
fn left_nested(a: Sign) -> Sign { let b = (1 + a) + 2; b }
fn right_nested(a: Sign) -> Sign { let b = 1 + (2 + a); b }
fn nested_prefix(a: Sign) -> Sign { let b = -(-1 + a); b }
fn named_anchor() -> Sign { let b = -(1 + as_sign(Pos(2))); b }
theorem under_prefix_value(a: Sign): under_prefix(a) = Neg(1) { refl }
theorem left_nested_value(a: Sign): left_nested(a) = Pos(1) { refl }
theorem right_nested_value(a: Sign): right_nested(a) = Pos(1) { refl }
theorem nested_prefix_value(a: Sign): nested_prefix(a) = Pos(1) { refl }
theorem named_anchor_value(): named_anchor() = Neg(1) { refl }
"#);
}

#[test]
fn an_anchored_left_endpoint_checks_a_literal_right_endpoint() {
    check(r#"
theorem positive(a: Sign): 1 + a = 1 { refl }
theorem negative(a: Sign): -(1 + a) = -1 { refl }
theorem anchored_right(a: Sign): -1 = -(1 + a) { refl }
theorem concrete_right(): -1 = Neg(1) { refl }
"#);
}

#[test]
fn a_result_only_generic_call_waits_for_a_real_carrier_anchor() {
    check(r#"
fn one<A: Numeral>() -> A { 1 }
fn identity<A>(x: A) -> A { x }
fn expected_call() -> Sign { -(1 + one()) }
fn indirect_call() -> Sign { -(1 + identity(one())) }
fn anchored_call(a: Sign) -> Sign { let b = -(1 + one() + a); b }
fn indirect_anchor(a: Sign) -> Sign { let b = -(1 + identity(one()) + a); b }
theorem expected_equation(): 1 + one() = Pos(1) { refl }
theorem indirect_equation(): 1 + identity(one()) = Pos(1) { refl }
theorem expected_value(): expected_call() = Neg(1) { refl }
theorem indirect_value(): indirect_call() = Neg(1) { refl }
theorem anchored_value(a: Sign): anchored_call(a) = Neg(1) { refl }
theorem indirect_anchor_value(a: Sign): indirect_anchor(a) = Neg(1) { refl }
"#);
}

#[test]
fn nat_defaults_and_fin_indices_keep_their_intrinsic_reading() {
    check(r#"
instance Numeral<Nat> { ofNat := Succ }
fn inferred() -> Nat { let n = 3; n }
fn inferred_sum() -> Nat { let n = 1 + 2; n }
fn checked() -> Nat { 3 }
fn index(n: Nat) -> Fin(Succ(Succ(n))) { 1 }
theorem default_value(): inferred() = 3 { refl }
theorem default_sum_value(): inferred_sum() = 3 { refl }
theorem checked_value(): checked() = 3 { refl }
theorem index_value(): index(0) = FS(FZ) { refl }
"#);
}

#[test]
fn numeral_checking_preserves_refusals_and_resolution_diagnostics() {
    for (src, diagnostic) in [
        ("theorem false_value(): as_sign(-1) = Pos(1) { refl }", "kernel rejected"),
        ("fn no_coercion(n: Nat) -> Sign { as_sign(-n) }", "nothing designates `-` at `Nat`"),
        ("fn named_call() -> Sign { as_sign(add(1, 2)) }", "has type `Nat`"),
        ("fn conflicting(a: Sign, n: Nat) -> Sign { 1 + (a + n) }", "has type `Nat`"),
        ("fn out_of_bounds() -> Fin(1) { 1 }", "not an index"),
        (r#"
inductive Empty { E }
fn stay(a: Empty) -> Empty { a }
designation prefix - at Empty := stay
fn missing() -> Empty { -1 }
"#, "no instance for `Numeral<Empty>`"),
    ] {
        let mut e = Elaborator::with_prelude().expect("prelude");
        e.elab_source(KIT).expect("numeral carrier kit");
        let error = e.elab_source(src).expect_err("invalid numeral use must refuse");
        let message = error.render(src);
        assert!(message.contains(diagnostic), "{message}");
        assert!(!message.contains("parse error"), "{message}");
    }
}

// -- the numeral default, said (issues/all-numeral-relations-default-to-nat.md)

/// A relation and a division designated at `Nat` **and** at `Sign`, so an
/// all-numeral operand list has two readings and the default picks one.
const RELATIONS: &str = r#"
fn NLt(a: Nat, b: Nat) -> Type { a = a }
fn SLt(a: Sign, b: Sign) -> Type { a = a }
fn ndiv(a: Nat, b: Nat) -> Nat { a }
fn sdiv(a: Sign, b: Sign) -> Sign { b }
designation < at Nat := NLt
designation < at Sign := SLt
designation / at Nat := ndiv
designation / at Sign := sdiv
"#;

/// The `numeral-default-carrier` warnings `src` raises, after `extra`.
fn default_warnings(extra: &str, src: &str) -> Vec<String> {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_source(KIT).expect("numeral carrier kit");
    e.elab_source(extra).expect("relation kit");
    let _ = e.take_warnings();
    if let Err(error) = e.elab_source(src) {
        panic!("{}", error.render(src));
    }
    e.take_warnings()
        .into_iter()
        .filter(|w| w.lint == heather_elab::Lint::NumeralDefaultCarrier)
        .map(|w| w.msg)
        .collect()
}

#[test]
fn an_all_numeral_relation_says_it_chose_nat() {
    let warned = default_warnings(RELATIONS, "theorem t(): 0 < 1 { refl }");
    assert_eq!(warned.len(), 1, "{warned:?}");
    assert!(warned[0].contains("`0 < 1` has only numeral operands"), "{}", warned[0]);
    assert!(warned[0].contains("NLt`") && warned[0].contains("`Sign`"), "{}", warned[0]);
    // A nested all-numeral operand is still all-numeral; the inner `+` is
    // checked at the relation's domain and says nothing of its own.
    assert_eq!(default_warnings(RELATIONS, "theorem t(): 0 < 1 + 1 { refl }").len(), 1);
}

#[test]
fn an_anchored_or_annotated_relation_is_not_the_default() {
    for src in [
        // An anchor among the operands decides, as before.
        "theorem anchored(a: Sign): 0 < a { refl }",
        // An ascription is a carrier, not a numeral: the documented way to
        // keep `Nat` without the warning.
        "theorem kept(): (0: Nat) < 1 { refl }",
        // A checking position's carrier: `/` checked at `Sign`.
        "fn checked() -> Sign { 1 / 2 }",
        // Arithmetic that is not a relation and does not truncate is the
        // default working as intended (`2 + 3 = 5` means `Nat`).
        "fn exact() -> Nat { let x = 4 / 2; x }",
        "fn sum() -> Nat { let x = 1 + 2; x }",
    ] {
        assert!(default_warnings(RELATIONS, src).is_empty(), "{src}");
    }
}

#[test]
fn a_relation_designated_only_at_nat_has_nothing_to_disambiguate() {
    let nat_only = "fn NLt(a: Nat, b: Nat) -> Type { a = a }\ndesignation < at Nat := NLt\n";
    assert!(default_warnings(nat_only, "theorem t(): 0 < 1 { refl }").is_empty());
}

#[test]
fn a_truncating_all_numeral_division_says_it_chose_nat() {
    let warned = default_warnings(RELATIONS, "fn half() -> Nat { let x = 1 / 2; x }");
    assert_eq!(warned.len(), 1, "{warned:?}");
    assert!(warned[0].contains("truncates"), "{}", warned[0]);
}

/// A numeral-only operator tree is as unanchored as a numeral, so as an
/// argument it waits for a later one to fix the carrier: a `calc` chain's
/// `relation_step(≈, 0, 0 + 0, x, …)` takes `x`'s. Asserted by value — the
/// middle argument computes `Sign`'s `+` (`pick`), which `Nat`'s would not.
/// Each call is inferred (`let r = …`), so no expected type reaches it.
#[test]
fn a_numeral_only_argument_takes_a_later_arguments_carrier() {
    check(r#"
fn mid<A>(a: A, b: A, c: A) -> A { b }
fn at_sign() -> Sign { let r = mid(0 + 1, 2 + 3, Neg(0)); r }
theorem at_sign_value(): at_sign() = Pos(2) { refl }
fn at_sign_open(s: Sign) -> Sign { let r = mid(0, 2 + 3, s); r }
theorem at_sign_open_value(s: Sign): at_sign_open(s) = Pos(2) { refl }
fn still_nat() -> Nat { let r = mid(0 + 1, 2 + 3, 4); r }
theorem still_nat_value(): still_nat() = 5 { refl }
"#);
}
