//! Acceptance for issues/group-unfolding-equations.md
//! (docs/language/recursion/mutual-recursion-design.md §6): unfolding
//! equations (`g_i_unfold` / `g_i::unfold`) for every member of a mutual
//! `decreases` group via per-member extensionality (`g_i#ext`) and tuple-level
//! bound irrelevance (`f#grp_rec#irrel`).

use std::sync::OnceLock;

use heather_elab::{ElabError, Elaborator, SemanticImage};

use crate::support;

const LOGIC: &str = include_str!("../../../lib/std/core/logic.hthr");
const BOOL: &str = include_str!("../../../lib/std/core/bool.hthr");
const NAT: &str = include_str!("../../../lib/std/num/nat.hthr");
const OPTION: &str = include_str!("../../../lib/std/core/option.hthr");
const PAIR: &str = include_str!("../../../lib/std/core/pair.hthr");
const LIST: &str = include_str!("../../../lib/std/data/list.hthr");
const ALGEBRA: &str = include_str!("../../../lib/std/algebra/algebra.hthr");
const INT: &str = include_str!("../../../lib/std/num/int.hthr");
const OMEGA: &str = include_str!("../../../lib/std/tactic/omega.hthr");

const MODULES: &[(&str, &str)] = &[
    ("logic", LOGIC),
    ("bool", BOOL),
    ("nat", NAT),
    ("option", OPTION),
    ("pair", PAIR),
    ("list", LIST),
    ("relation", include_str!("../../../lib/std/relation/relation.hthr")),
    ("relation_props", include_str!("../../../lib/std/relation/relation_props.hthr")),
    ("algebra_rel", include_str!("../../../lib/std/algebra/algebra_rel.hthr")),
    ("algebra", ALGEBRA),
    ("morphism", include_str!("../../../lib/std/algebra/morphism.hthr")),
    ("int", INT),
    ("omega", OMEGA),
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn load_image() -> SemanticImage {
    support::semantic_test_base(MODULES).semantic_image()
}

fn base() -> Elaborator {
    BASE.get_or_init(load_image).elaborator()
}

const IMPORTS: &str =
    "import logic;\nimport bool;\nimport nat;\nimport list;\nimport int;\nimport omega;\nimport pair;\n";

fn ok(src: &str) {
    let mut e = base();
    e.elab_module_source("m", &format!("{IMPORTS}{src}"))
        .unwrap_or_else(|err| panic!("expected this to check, got: {err}"));
}

fn elab_err(src: &str) -> String {
    let mut e = base();
    match e.elab_module_source("m", &format!("{IMPORTS}{src}")) {
        Err(ElabError::Elab { msg, .. }) => msg,
        other => panic!("expected a surface elaboration error, got {other:?}"),
    }
}

/// 1. Classic 2-member mutual recursion (`even`/`odd` with `decreases n`):
/// `even_unfold` and `odd_unfold` (and their `::unfold` spellings and branch
/// equations) prove open-argument theorems and inductive properties.
#[test]
fn two_member_even_odd_unfolding_proves_open_theorems() {
    ok(r#"
fn even(n: Nat) -> Nat decreases n {
    match n { Zero => 1, Succ(k) => odd(k) }
}
fn odd(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => even(k) }
}

theorem even_zero(): even(0) = 1 { even_unfold(0) }
theorem odd_zero(): odd(0) = 0 { odd_unfold(0) }
theorem even_succ(n: Nat): even(Succ(n)) = odd(n) { even_unfold(Succ(n)) }
theorem odd_succ(n: Nat): odd(Succ(n)) = even(n) { odd::unfold(Succ(n)) }
theorem even_succ_succ(n: Nat): even(Succ(Succ(n))) = even(n) {
    trans(even_unfold(Succ(Succ(n))), odd_unfold(Succ(n)))
}
theorem even_succ_branch(n: Nat): even(Succ(n)) = odd(n) { even::Succ(Succ(n), n, refl) }
theorem odd_succ_branch(n: Nat): odd(Succ(n)) = even(n) { odd::Succ(Succ(n), n, refl) }

// Inductive property over an open `Nat` using both unfolding equations.
theorem even_plus_odd(n: Nat): nat::Nat::add(even(n), odd(n)) = 1 {
    match n {
        Zero => refl,
        Succ(k, ih) => calc {
            nat::Nat::add(even(Succ(k)), odd(Succ(k)))
                = nat::Nat::add(odd(k), odd(Succ(k)))  := j(even_unfold(Succ(k)), λ x q => nat::Nat::add(even(Succ(k)), odd(Succ(k))) = nat::Nat::add(x, odd(Succ(k))), refl),
                = nat::Nat::add(odd(k), even(k))       := j(odd_unfold(Succ(k)), λ y q => nat::Nat::add(odd(k), odd(Succ(k))) = nat::Nat::add(odd(k), y), refl),
                = nat::Nat::add(even(k), odd(k))       := nat::Nat::add_comm(odd(k), even(k)),
                = 1                                     := ih,
        },
    }
}
"#);
}

/// 2. 3-member mutual recursion exercising right-nested `pair::Pair`
/// projections (`.fst`, `.snd.fst`, `.snd.snd`) across `g0_unfold`,
/// `g1_unfold`, and `g2_unfold`.
#[test]
fn three_member_mutual_recursion_unfolds_all_components() {
    ok(r#"
fn g0(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => g1(k) }
}
fn g1(n: Nat) -> Nat decreases n {
    match n { Zero => 1, Succ(k) => g2(k) }
}
fn g2(n: Nat) -> Nat decreases n {
    match n { Zero => 2, Succ(k) => g0(k) }
}

theorem g0_step(n: Nat): g0(Succ(n)) = g1(n) { g0_unfold(Succ(n)) }
theorem g1_step(n: Nat): g1(Succ(n)) = g2(n) { g1_unfold(Succ(n)) }
theorem g2_step(n: Nat): g2(Succ(n)) = g0(n) { g2_unfold(Succ(n)) }
theorem g0_cycle(n: Nat): g0(Succ(Succ(Succ(n)))) = g0(n) {
    calc {
        g0(Succ(Succ(Succ(n))))
            = g1(Succ(Succ(n))) := g0_unfold(Succ(Succ(Succ(n)))),
            = g2(Succ(n))       := g1_unfold(Succ(Succ(n))),
            = g0(n)             := g2_unfold(Succ(n)),
    }
}
"#);
}

/// 3. Same-measure rank-ordered mutual recursion: both a 2-member chain
/// (`a(n)` calling `b(n)` calling `a(k)` on `Succ(k)`, in both declaration
/// orders) and the 3-member `parse_expr`/`parse_factor`/`parse_atom` parser
/// (supplying `parse_atom(Cons(t, rest)) = parse_expr(rest)` from the issue).
#[test]
fn same_measure_rank_ordered_groups_unfold_cleanly() {
    ok(r#"
fn a(n: Nat) -> Nat decreases n { b(n) }
fn b(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => Succ(a(k)) }
}

theorem a_eq_b(n: Nat): a(n) = b(n) { a_unfold(n) }
theorem b_step(k: Nat): b(Succ(k)) = Succ(a(k)) { b_unfold(Succ(k)) }
theorem a_step(k: Nat): a(Succ(k)) = Succ(a(k)) {
    trans(a_unfold(Succ(k)), b_unfold(Succ(k)))
}

// Reversed declaration order (topological same-measure ranking).
fn b_rev(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => Succ(a_rev(k)) }
}
fn a_rev(n: Nat) -> Nat decreases n { b_rev(n) }

theorem a_rev_step(k: Nat): a_rev(Succ(k)) = Succ(a_rev(k)) {
    trans(a_rev_unfold(Succ(k)), b_rev_unfold(Succ(k)))
}

// 3-member parser with same-measure calls `parse_expr -> parse_factor -> parse_atom`.
fn parse_expr(ts: List<Nat>) -> Nat decreases ts.len() {
    match ts {
        Nil => 0,
        Cons(t, rest) => Succ(nat::Nat::add(parse_factor(ts), parse_expr(rest))),
    }
}
fn parse_factor(ts: List<Nat>) -> Nat decreases ts.len() {
    match ts { Nil => 0, Cons(t, rest) => parse_atom(ts) }
}
fn parse_atom(ts: List<Nat>) -> Nat decreases ts.len() {
    match ts { Nil => 1, Cons(t, rest) => parse_expr(rest) }
}

theorem pa_cons(t: Nat, rest: List<Nat>): parse_atom(Cons(t, rest)) = parse_expr(rest) {
    parse_atom_unfold(Cons(t, rest))
}
theorem pf_cons(t: Nat, rest: List<Nat>): parse_factor(Cons(t, rest)) = parse_atom(Cons(t, rest)) {
    parse_factor_unfold(Cons(t, rest))
}
theorem pf_to_pe(t: Nat, rest: List<Nat>): parse_factor(Cons(t, rest)) = parse_expr(rest) {
    trans(parse_factor_unfold(Cons(t, rest)), parse_atom_unfold(Cons(t, rest)))
}
theorem pe_cons(t: Nat, rest: List<Nat>):
    parse_expr(Cons(t, rest)) = Succ(nat::Nat::add(parse_factor(Cons(t, rest)), parse_expr(rest)))
{
    parse_expr_unfold(Cons(t, rest))
}
"#);
}

/// 4. Mutual recursion with `if`/`match` bodies, symbolic arguments,
/// branch-equation reasoning, polymorphic open element types, qualified member
/// names, heterogeneous telescopes, non-tail `let` calls, and labeled
/// discharges without `omega`.
#[test]
fn branches_polymorphism_qualified_and_heterogeneous_groups_unfold() {
    ok(r#"
// `if` / `match` with symbolic arguments and branch equations.
fn ping(n: Nat, flag: Bool) -> Nat decreases n {
    match n {
        Zero => 0,
        Succ(k) => if flag { Succ(pong(k, False)) } else { pong(k, True) },
    }
}
fn pong(n: Nat, flag: Bool) -> Nat decreases n {
    match n {
        Zero => 1,
        Succ(k) => if flag { ping(k, False) } else { Succ(ping(k, True)) },
    }
}

theorem ping_succ_true(k: Nat): ping(Succ(k), True) = Succ(pong(k, False)) {
    ping_unfold(Succ(k), True)
}
theorem ping_succ_false(k: Nat): ping(Succ(k), False) = pong(k, True) {
    ping_unfold(Succ(k), False)
}
theorem ping_succ_sym(k: Nat, flag: Bool):
    ping(Succ(k), flag) = if flag { Succ(pong(k, False)) } else { pong(k, True) }
{
    ping_unfold(Succ(k), flag)
}
theorem pong_succ_true_branch(n: Nat, k: Nat, flag: Bool, hn: n = Succ(k), hf: flag = True):
    pong(n, flag) = ping(k, False)
{
    pong::Succ::True(n, flag, k, hn, hf)
}
theorem pong_succ_false_branch(n: Nat, k: Nat, flag: Bool, hn: n = Succ(k), hf: flag = False):
    pong(n, flag) = Succ(ping(k, True))
{
    pong::Succ::False(n, flag, k, hn, hf)
}

// Polymorphic mutual group at an open element type `<A>`.
fn evens<A>(xs: List<A>) -> List<A> decreases xs.len() {
    match xs { Nil => Nil, Cons(h, t) => Cons(h, odds<A>(t)) }
}
fn odds<A>(xs: List<A>) -> List<A> decreases xs.len() {
    match xs { Nil => Nil, Cons(h, t) => evens<A>(t) }
}

theorem evens_cons<A>(h: A, t: List<A>): evens<A>(Cons(h, t)) = Cons(h, odds<A>(t)) {
    evens_unfold<A>(Cons(h, t))
}
theorem odds_cons<A>(h: A, t: List<A>): odds<A>(Cons(h, t)) = evens<A>(t) {
    odds_unfold<A>(Cons(h, t))
}

// Qualified mutual declarations: sibling calls in `_unfold` are qualified.
fn List::ev2<A>(xs: List<A>) -> Nat decreases xs.len() {
    match xs { Nil => 0, Cons(h, t) => od2<A>(t) }
    on ?dec1 := nat::Nat::le_succ_r(t.len(), t.len())(nat::Nat::le_refl(t.len()));
}
fn List::od2<A>(xs: List<A>) -> Nat decreases xs.len() {
    match xs { Nil => 1, Cons(h, t) => ev2<A>(t) }
    on ?dec1 := nat::Nat::lt_succ_self(t.len());
}

theorem list_ev2_cons<A>(h: A, t: List<A>): List::ev2<A>(Cons(h, t)) = List::od2<A>(t) {
    List::ev2_unfold<A>(Cons(h, t))
}
theorem list_od2_cons<A>(h: A, t: List<A>): List::od2<A>(Cons(h, t)) = List::ev2<A>(t) {
    List::od2_unfold<A>(Cons(h, t))
}

// Heterogeneous telescopes and result types.
fn h1(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => h2(Cons(k, Nil), k).len() }
}
fn h2(xs: List<Nat>, b: Nat) -> List<Nat> decreases b {
    match b { Zero => xs, Succ(m) => Cons(h1(m), h2(xs, m)) }
}

theorem h1_succ(k: Nat): h1(Succ(k)) = h2(Cons(k, Nil), k).len() { h1_unfold(Succ(k)) }
theorem h2_succ(xs: List<Nat>, m: Nat): h2(xs, Succ(m)) = Cons(h1(m), h2(xs, m)) {
    h2_unfold(xs, Succ(m))
}

// Non-tail `let` binding a sibling call.
fn l1(n: Nat) -> Nat decreases n {
    match n {
        Zero => 0,
        Succ(k) => {
            let r = l2(k);
            Succ(r)
        },
    }
}
fn l2(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => l1(k) }
}

theorem l1_succ(k: Nat): l1(Succ(k)) = Succ(l2(k)) { l1_unfold(Succ(k)) }
"#);

    // Written `decreasing` labels without `omega` or `int` imported.
    let mut e = base();
    e.elab_module_source(
        "m_no_omega",
        r#"import logic;
import nat;
import pair;
fn hi(n: Nat) -> Nat decreases n {
    match n { Zero => lo(n), Succ(k) => nat::Nat::add(lo(n), hi(k) decreasing down) }
    on decreasing down := k.lt_succ_self();
}
fn lo(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => Succ(hi(k) decreasing up) }
    on decreasing up := k.lt_succ_self();
}
theorem hi_zero(): hi(0) = lo(0) { hi_unfold(0) }
theorem hi_succ(k: Nat): hi(Succ(k)) = nat::Nat::add(lo(Succ(k)), hi(k)) { hi_unfold(Succ(k)) }
theorem lo_succ(k: Nat): lo(Succ(k)) = Succ(hi(k)) { lo_unfold(Succ(k)) }
"#,
    )
    .unwrap_or_else(|err| panic!("expected labeled group without omega to unfold, got: {err}"));
}

/// 5. Graceful fallback: a mutual group whose body is outside the companion
/// walk's fragment (such as a recursive call under a `λ`, or inside a `match`
/// scrutinee, or a `theorem` member) still elaborates and computes cleanly,
/// and records a clear refusal reason on every member's `_unfold` rather than
/// reporting an unknown name.
#[test]
fn unsupported_mutual_bodies_fallback_gracefully_and_record_refusals() {
    // Recursive call under a `λ`: group itself checks and computes.
    ok(r#"
fn apply0(f: Nat -> Nat) -> Nat { f(0) }
fn lam_a(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => apply0(λ x => lam_b(k)) }
}
fn lam_b(n: Nat) -> Nat decreases n {
    match n { Zero => 1, Succ(k) => lam_a(k) }
}
theorem lam_a2(): lam_a(2) = 0 { refl }
theorem lam_b2(): lam_b(2) = 1 { refl }
"#);

    // Citing the offending member's `_unfold` reports the walk refusal.
    let msg_a = elab_err(r#"
fn apply0(f: Nat -> Nat) -> Nat { f(0) }
fn lam_a(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => apply0(λ x => lam_b(k)) }
}
fn lam_b(n: Nat) -> Nat decreases n {
    match n { Zero => 1, Succ(k) => lam_a(k) }
}
theorem cite(k: Nat): lam_a(Succ(k)) = apply0(λ x => lam_b(k)) { lam_a_unfold(Succ(k)) }
"#);
    assert!(
        msg_a.contains("no unfolding equation for `lam_a`") && msg_a.contains("under a `λ`"),
        "{msg_a}"
    );
    assert!(!msg_a.contains("unbound") && !msg_a.contains("unknown"), "{msg_a}");

    // Citing the *sibling's* `_unfold` names the offending sibling.
    let msg_b = elab_err(r#"
fn apply0(f: Nat -> Nat) -> Nat { f(0) }
fn lam_a(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => apply0(λ x => lam_b(k)) }
}
fn lam_b(n: Nat) -> Nat decreases n {
    match n { Zero => 1, Succ(k) => lam_a(k) }
}
theorem cite(k: Nat): lam_b(Succ(k)) = lam_a(k) { lam_b_unfold(Succ(k)) }
"#);
    assert!(
        msg_b.contains("no unfolding equation for `lam_b`")
            && msg_b.contains("sibling `lam_a`")
            && msg_b.contains("under a `λ`"),
        "{msg_b}"
    );
    assert!(!msg_b.contains("unbound") && !msg_b.contains("unknown"), "{msg_b}");

    // Recursive call inside a `match` scrutinee: group checks, refusal recorded.
    let msg_scrut = elab_err(r#"
fn sc_a(n: Nat) -> Nat decreases n {
    match n {
        Zero => 0,
        Succ(k) => match sc_b(k) { Zero => 1, Succ(m) => m },
    }
}
fn sc_b(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => sc_a(k) }
}
theorem sc_ok(): sc_a(2) = 1 { refl }
theorem cite(k: Nat): sc_a(Succ(k)) = match sc_b(k) { Zero => 1, Succ(m) => m } {
    sc_a_unfold(Succ(k))
}
"#);
    assert!(
        msg_scrut.contains("no unfolding equation for `sc_a`")
            && msg_scrut.contains("`match` scrutinee"),
        "{msg_scrut}"
    );
    assert!(!msg_scrut.contains("unbound") && !msg_scrut.contains("unknown"), "{msg_scrut}");
}
