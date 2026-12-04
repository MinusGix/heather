//! Acceptance for issues/decidable-if-expression.md. `if P` is a match on
//! the decision's bit (issues/native-frontend-decided-matches.md), and so is
//! `if h: P`, convoyed, with the evidence read from the bit's equation in
//! both branch scopes (issues/runtime-fn-if-word-proposition.md); no
//! Boolean/proposition coercion.

use heather_elab::Elaborator;

const LOGIC: &str = include_str!("../../../lib/std/core/logic.hthr");
const NAT: &str = include_str!("../../../lib/std/num/nat.hthr");
const BOOL: &str = include_str!("../../../lib/std/core/bool.hthr");

// `Decide` lives in `bool`, beside the Bool its bit is.
fn with_logic() -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("logic", LOGIC).expect("logic");
    e.elab_module_source("bool", BOOL).expect("bool");
    e
}

fn with_std() -> Elaborator {
    let mut e = with_logic();
    e.elab_module_source("nat", NAT).expect("nat");
    e
}

fn ok(e: &mut Elaborator, src: &str) {
    e.elab_module_source("probe", src)
        .unwrap_or_else(|err| panic!("{}", err.render(src)));
}

fn bad(e: &mut Elaborator, src: &str) -> String {
    e.elab_module_source("probe", src)
        .expect_err("source must be refused")
        .render(src)
}

#[test]
fn concise_if_resolves_nat_order_and_computes_both_branches() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        fn max(n, m: Nat) -> Nat { if n <= m { m } else { n } }
        theorem yes(): max(2, 5) = 5 { refl }
        theorem no(): max(5, 2) = 5 { refl }
        "#,
    );
}

#[test]
fn if_is_definitionally_the_explicit_bit_match() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        fn via_if(n, m: Nat) -> Nat { if n <= m { m } else { n } }
        fn via_match(n, m: Nat) -> Nat {
            match decide_bit<nat::Nat::Le(n, m)>() { True => m, False => n }
        }
        theorem same(n, m: Nat): via_if(n, m) = via_match(n, m) { refl }
        "#,
    );
}

#[test]
fn if_with_evidence_is_definitionally_the_convoyed_bit_match() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        fn via_if(n, m: Nat) -> Nat { if h: n <= m { m } else { n } }
        fn via_match(n, m: Nat) -> Nat {
            match e: decide_bit<nat::Nat::Le(n, m)>() {
                True => { let h = decide_true<nat::Nat::Le(n, m)>(e); m },
                False => { let h = decide_false<nat::Nat::Le(n, m)>(e); n },
            }
        }
        theorem same(n, m: Nat): via_if(n, m) = via_match(n, m) { refl }
        "#,
    );
}

// A connective's bit is the Bool connective of its operands' bits, so an
// `if` on `P ∧ Q` is a match on `x && y`.
#[test]
fn a_connective_if_matches_on_the_connective_of_bits() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        fn both(n, m: Nat) -> Nat { if n <= m ∧ ¬(m <= n) { 1 } else { 0 } }
        theorem same(n, m: Nat): both(n, m) = match decide_bit<nat::Nat::Le(n, m)>() && !decide_bit<nat::Nat::Le(m, n)>() { True => 1, False => 0 } { refl }
        theorem low(): both(1, 2) = 1 { refl }
        theorem tie(): both(2, 2) = 0 { refl }
        "#,
    );
}

#[test]
fn one_evidence_name_has_the_branch_local_proof_and_refutation_types() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        theorem decided(n, m: Nat): n <= m ∨ ¬ (n <= m) {
            if h : n <= m { Inl(h) } else { Inr(h) }
        }
        "#,
    );
}

#[test]
fn motive_synthesis_follows_the_decision_hidden_by_a_defined_result() {
    ok(
        &mut with_logic(),
        r#"
        import logic;
        import bool;

        fn choose<P: Decide>(x, y: Nat) -> Nat {
            if h : P { y } else { x }
        }

        theorem choose_yes<P: Decide>(x, y: Nat, p: P): choose<P>(x, y) = y {
            if h : P { refl } else { false_elim(h(p)) }
        }

        theorem choose_no<P: Decide>(x, y: Nat, np: ¬P): choose<P>(x, y) = x {
            if h : P { false_elim(np(h)) } else { refl }
        }
        "#,
    );
}

// A function an evidence-free `if` defines is reasoned about on its bit,
// with each side's evidence from `decide_bit_split`.
#[test]
fn a_bit_if_is_split_with_its_evidence() {
    ok(
        &mut with_logic(),
        r#"
        import logic;
        import bool;

        fn choose<P: Decide>(x, y: Nat) -> Nat {
            if P { y } else { x }
        }

        theorem choose_yes<P: Decide>(x, y: Nat, p: P): choose<P>(x, y) = y {
            decide_bit_split<P>(λ c => (match c { True => y, False => x }) = y, λ _ => refl, λ np => false_elim(np(p)))
        }
        "#,
    );
}

#[test]
fn a_local_decide_dictionary_wins_without_a_global_instance() {
    ok(
        &mut with_logic(),
        r#"
        import logic;
        import bool;

        theorem local<P>(d: Decide<P>): P ∨ ¬P {
            if h : P { Inl(h) } else { Inr(h) }
        }
        "#,
    );
}

#[test]
fn branch_blocks_support_local_computation() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;

        fn f(n: Nat) -> Nat {
            if n <= 3 {
                let x = n + 1;
                x + 1
            } else {
                let x = n + 2;
                x + 2
            }
        }
        theorem low(): f(2) = 4 { refl }
        theorem high(): f(5) = 9 { refl }
        "#,
    );
}

#[test]
fn missing_decide_reports_the_resolution_trace_at_the_condition() {
    let src = r#"
        import logic;
        import bool;
        inductive Mystery { M }
        fn bad() -> Nat { if Mystery { 1 } else { 0 } }
    "#;
    let msg = bad(&mut with_logic(), src);
    assert!(msg.contains("no instance") && msg.contains("Decide"), "{msg}");
    assert!(msg.contains("Mystery"), "{msg}");
}

/// A `Bool` condition branches on the Bool (issues/bool-conditions-and-literals.md),
/// but it is still not coerced to a proposition: only the `if`'s own lowered
/// call reads it, and a written `decide_bit<b>()` is still a type error. A
/// condition that is neither a proposition nor a `Bool` names both readings.
#[test]
fn a_bool_condition_branches_but_is_not_coerced_to_a_proposition() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        fn pick(b: Bool) -> Nat { if b { 1 } else { 0 } }
        theorem t(): pick(True) = 1 { refl }
        theorem f(): pick(False) = 0 { refl }
        "#,
    );
    let msg = bad(&mut with_std(), r#"
        import logic;
        import bool;
        fn bad(b: Bool) -> Bool { decide_bit<b>() }
    "#);
    assert!(msg.contains("unknown type `b`") || msg.contains("not a type"), "{msg}");
    let msg = bad(&mut with_std(), r#"
        import logic;
        import bool;
        fn bad(n: Nat) -> Nat { if n { 1 } else { 0 } }
    "#);
    assert!(msg.contains("a proposition") && msg.contains("a `Bool`") && msg.contains("`Nat`"), "{msg}");
}

#[test]
fn ordinary_if_infers_a_constant_branch_type() {
    ok(
        &mut with_logic(),
        r#"
        import logic;
        import bool;
        fn good() -> Nat {
            let x = if True { 1 } else { 0 };
            x
        }
        theorem computes(): good() = 1 { refl }
        theorem direct(): (if True { 1 } else { 0 }) = 1 { refl }
        "#,
    );
}

// A proposition where a `Bool` is expected is refused by the elaborator, at
// the proposition, saying what it is and how to read its decision
// (issues/prop-in-bool-position-reaches-kernel.md). It used to reach the
// kernel and come back as a bare `LevelMismatch` at the declaration.
fn refused_at(e: &mut Elaborator, src: &str, at: &str) -> String {
    let err = e.elab_module_source("probe", src).expect_err("source must be refused");
    let msg = err.render(src);
    assert!(!msg.contains("the kernel rejected"), "{msg}");
    let heather_elab::ElabError::Elab { span, .. } = err else {
        panic!("expected an elaborator error: {msg}")
    };
    assert_eq!(&src[span.start as usize..span.end as usize], at, "{msg}");
    msg
}

// A relation as written whose decision resolves is that decision
// (issues/bool-from-decidable-prop.md): the explicit spelling's term.
#[test]
fn a_decidable_relation_where_a_bool_is_expected_is_its_decision() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;
        fn z(n: Nat) -> Bool { n = 0 }
        fn z_explicit(n: Nat) -> Bool { decide_bit<n = 0>() }
        theorem same(n: Nat): z(n) = z_explicit(n) { refl }
        theorem zero(): z(0) = True { refl }
        theorem one(): z(1) = False { refl }
        "#,
    );
}

// A decidable proposition not written as a relation is still refused, and
// the refusal names the spelling that reads its decision.
#[test]
fn a_decidable_proposition_where_a_bool_is_expected_points_at_decide_bit() {
    let src = r#"
        import logic;
        import bool;
        import nat;
        fn z(n: Nat) -> Bool { Nat::Le(n, 0) }
    "#;
    let msg = refused_at(&mut with_std(), src, "Nat::Le(n, 0)");
    assert!(msg.contains("this is a proposition, but a `Bool` is expected here"), "{msg}");
    assert!(msg.contains("`decide_bit<…>()`"), "{msg}");
}

#[test]
fn an_undecidable_proposition_where_a_bool_is_expected_says_there_is_no_decide() {
    let src = r#"
        import logic;
        import bool;
        fn m(f: Nat -> Nat, g: Nat -> Nat) -> Bool { f = g }
    "#;
    let msg = refused_at(&mut with_std(), src, "f = g");
    assert!(msg.contains("it has no `Decide` instance"), "{msg}");
    assert!(!msg.contains("decide_bit"), "{msg}");
}

#[test]
fn a_proposition_where_other_data_is_expected_names_both() {
    let src = r#"
        import logic;
        import bool;
        inductive Two { L, R }
        fn t(n: Nat) -> Two { n = 0 }
    "#;
    let msg = refused_at(&mut with_std(), src, "n = 0");
    assert!(msg.contains("but a value of `Two` is expected here"), "{msg}");
}

/// **Negative controls.** The refusal is on a decided conversion, not on the
/// reduced head: a universe reached only through a `fn` still takes a
/// proposition, and the spelling the hint names is accepted.
#[test]
fn a_proposition_where_a_universe_is_expected_is_still_accepted() {
    ok(
        &mut with_std(),
        r#"
        import logic;
        import bool;
        import nat;
        fn Props() -> Type<1> { Type }
        fn p(n: Nat) -> Type { n = 0 }
        fn q(n: Nat) -> Props() { n = 0 }
        fn z(n: Nat) -> Bool { decide_bit<n = 0>() }
        theorem z0(): z(0) = True { refl }
        "#,
    );
}
