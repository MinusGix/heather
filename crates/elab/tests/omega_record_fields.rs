//! Acceptance for issues/omega-record-projection-atoms.md: a record field is
//! an `omega` atom. A closed record whose spine is not dependent registers no
//! projection definitions, so `s.words` elaborates to the inline Σ walk, and
//! the speller now names that walk `s.words` from the receiver's type. Rows:
//! a field of a local, of a call and of a field; a fact about a call's field
//! in scope; a field read off a record value and off a `match` on a literal
//! (a motive's instance), each reflected as what it computes to; two field
//! reads whose receivers convert; an open element type; `omega` in a
//! checking position. The controls: a false claim over fields is refused and
//! names the atoms `s.words` and `s.bytes`, and a motive's field that
//! computes to `Succ(s.words)` is not below `s.words`.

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

/// The same prefix, in the same order, as `semantic_omega_warmup.rs`, so the
/// on-disk image keys this file reads are the ones the warmup wrote.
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
    // Built once per process (`BASE` is a process-wide `OnceLock`; the other
    // tests wait for it): see `support`'s note on per-test threads.
    support::semantic_test_base(MODULES).semantic_image()
}

fn base() -> Elaborator {
    BASE.get_or_init(load_image).elaborator()
}

const PRELUDE: &str = "import logic;\nimport bool;\nimport nat;\nimport list;\nimport omega;\n\
    record WcState { lines: Nat, words: Nat, bytes: Nat, inside: Bool }\n\
    record Outer { tag: Bool, inner: WcState, n: Nat }\n\
    fn wc_next(space: Bool, s: WcState) → WcState {\n\
        match space { True => WcState(s.lines, s.words, Succ(s.bytes), False), \
                      False => WcState(s.lines, Succ(s.words), Succ(s.bytes), True) }\n\
    }\n";

fn ok(src: &str) {
    let mut e = base();
    e.elab_module_source("m", &format!("{PRELUDE}{src}"))
        .unwrap_or_else(|err| panic!("expected this to check, got: {err}"));
}

fn elab_err(src: &str) -> String {
    let mut e = base();
    match e.elab_module_source("m", &format!("{PRELUDE}{src}")) {
        Err(ElabError::Elab { msg, .. }) => msg,
        other => panic!("expected a surface elaboration error, got {other:?}"),
    }
}

#[test]
fn a_field_of_a_local_is_an_atom() {
    ok("theorem x2(s: WcState, a: Nat): s.words + a = a + s.words { omega }");
}

#[test]
fn a_field_of_a_call_and_of_a_field_are_atoms() {
    ok("theorem v6(s: WcState, sp: Bool, h: wc_next(sp, s).words <= s.words + 1): wc_next(sp, s).words < s.words + 2 { omega }");
    ok("theorem v7(o: Outer, a: Nat, h: o.inner.bytes = a + 1): a < o.inner.bytes + o.n { omega }");
}

#[test]
fn a_fact_about_a_field_in_scope_does_not_sink_an_unrelated_goal() {
    ok("theorem v5(w: Nat, s: WcState, sp: Bool, h: wc_next(sp, s).bytes = w): w + 0 = w { omega }");
}

#[test]
fn a_field_read_off_a_record_value_is_what_it_computes_to() {
    ok("theorem lit(x: Nat, h: WcState(0, 3, 0, False).words + x = 5): x = 2 { omega }");
    // Through a `let`, which inlines the value into the fact's type.
    ok("theorem via_let(x: Nat): x + 0 = x { let z = WcState(0, 3, 0, False); let h: (z.words + x = x + 3) = omega; omega }");
}

const MOTIVE: &str = "(match i as λ _ => WcState { True => WcState(s.lines, Succ(s.words), s.bytes, True), False => s }).words";

#[test]
fn a_motive_field_at_a_literal_is_what_it_computes_to() {
    ok(&format!(
        "theorem m(s: WcState, b: Bool): (match b as λ _ => WcState {{ True => WcState(s.lines, Succ(s.words), s.bytes, True), False => s }}).words <= s.words + 1 {{\n\
            match b as λ i => {MOTIVE} <= s.words + 1 {{ True => omega, False => omega }}\n\
        }}"
    ));
}

#[test]
fn a_motive_field_that_computes_to_a_successor_is_not_below_the_field() {
    let msg = elab_err(&format!(
        "theorem m_bad(s: WcState, b: Bool): (match b as λ _ => WcState {{ True => WcState(s.lines, Succ(s.words), s.bytes, True), False => s }}).words <= s.words {{\n\
            match b as λ i => {MOTIVE} <= s.words {{ True => omega, False => omega }}\n\
        }}"
    ));
    assert!(msg.contains("got stuck"), "{msg}");
    assert!(msg.contains("s.words"), "{msg}");
}

#[test]
fn field_reads_whose_receivers_convert_are_one_atom() {
    ok("theorem conv(g: List<Nat> → WcState, h: g(list::List::append(Nil, Nil)).words = g(Nil).words + 1): False { omega }");
}

#[test]
fn a_field_at_an_open_element_type_is_an_atom() {
    ok("record Tally<A> { item: A, count: Nat }\n\
        theorem open_tally<A>(t: Tally<A>, u: Tally<A>, h: t.count + 2 = u.count): t.count < u.count { omega }");
}

#[test]
fn a_field_atom_in_a_checking_position() {
    ok("theorem chk(s: WcState, t: WcState, h: s.words = t.words + 3): t.words < s.words {\n\
            let k: (t.words + 3 = s.words) = omega;\n\
            omega\n\
        }");
}

#[test]
fn a_false_claim_over_fields_is_refused_and_names_them() {
    let msg = elab_err("theorem bad(s: WcState): s.words + 1 = s.bytes { omega }");
    assert!(msg.contains("got stuck"), "{msg}");
    assert!(msg.contains("s.words") && msg.contains("s.bytes"), "{msg}");
}

/// A goal a definition unfolds to (docs/archive/native-stream-filter-design.md §2.4):
/// `filter_program`'s `advances` default meets `counts_advance` at no count and
/// at one, which omega reads only once the head is unfolded, stopping at the
/// relation rather than inside `Le`'s recursor, with the count applied.
const ADVANCE: &str = "fn advance<C>(counts: List<C → Nat>) → C → C → Type {\n\
        match counts {\n\
            Nil => λ next carry => True,\n\
            Cons(count, rest) => match rest {\n\
                Nil => λ next carry => count(next) <= Succ(count(carry)),\n\
                Cons(_, _) => λ next carry => (count(next) <= Succ(count(carry))) ∧ advance(rest)(next, carry),\n\
            },\n\
        }\n\
    }\n";

#[test]
fn a_goal_a_definition_unfolds_to_is_read_unfolded() {
    ok(&format!("{ADVANCE}theorem none(s: WcState): advance<WcState>(Nil)(wc_next(True, s), s) {{ omega }}"));
    ok(&format!("{ADVANCE}theorem one(s: WcState, sp: Bool): advance<WcState>([λ t => t.bytes])(wc_next(sp, s), s) {{ \
        match sp as λ b => advance<WcState>([λ t => t.bytes])(wc_next(b, s), s) {{ True => omega, False => omega }} }}"));
    let msg = elab_err(&format!("{ADVANCE}theorem two(s: WcState): advance<WcState>([λ t => t.bytes])(WcState(0, 0, Succ(Succ(s.bytes)), False), s) {{ omega }}"));
    assert!(msg.contains("got stuck"), "{msg}");
}

/// A field of a definition that unfolds to a constructor reads as what was
/// put there (docs/archive/native-stream-filter-design.md §2.4): a counting step's
/// `.next` is its fold's next count, which `split_all`'s leaf hands omega
/// instead of a spelling of the projection omega can't re-elaborate.
#[test]
fn a_field_of_an_unfolding_definition_is_what_it_holds() {
    let counting = "record Out { next: Nat, flag: Bool }\n\
        fn counting(g: Nat → Nat) → Nat → Out { λ s => Out(g(s), False) }\n";
    ok(&format!("{counting}theorem grows(x: Nat): counting(λ n => Succ(n))(x).next <= Succ(x) {{ split_all; all_goals {{ omega }} }}"));
    let msg = elab_err(&format!("{counting}theorem leaps(x: Nat): counting(λ n => Succ(Succ(n)))(x).next <= Succ(x) {{ split_all; all_goals {{ omega }} }}"));
    assert!(msg.contains("got stuck"), "{msg}");
}

/// Regression for `placement_body.hthr:787`: a telescoped record (`Pair<List<Nat>, Nat>`)
/// bound as a `match` payload (`Some(rs)`) elaborates `rs.snd` as a named `RecProj`
/// in the body while a lemma's return type `(p: Pair<…>) → … (next <= p.snd)`
/// instantiates `p.snd` as inline `Fst(Snd(Snd(rs)))` where `rs` itself is a payload
/// projection. `convertible_atom` must flatten both projections to the same path
/// and receiver so `rs.snd` and `ws.snd` intern as single atoms.
#[test]
fn match_payload_telescoped_record_field_merges_named_and_inline_projections() {
    let mut e = base();
    e.elab_module_source(
        "m",
        "import logic;\nimport nat;\nimport list;\nimport option;\nimport pair;\nimport omega;\n\
        record SOut { next: Nat }\n\
        theorem l1(next: Nat, p: Pair<List<Nat>, Nat>, h: next <= p.snd): (next <= p.snd) ∧ (next <= p.snd) { ⟨h, h⟩ }\n\
        theorem l2(n: Nat, p: Pair<List<Nat>, Nat>, h: n <= p.snd): (n <= p.snd) ∧ (n <= p.snd) { ⟨h, h⟩ }\n\
        theorem l3(next: Nat, o: SOut, h: next <= o.next): (next <= o.next) ∧ (next <= o.next) { ⟨h, h⟩ }\n\
        theorem chain(next: Nat, o: SOut, ors, ows: Option<Pair<List<Nat>, Nat>>):\n\
            (f1: (p: Pair<List<Nat>, Nat>) → ors = Some(p) → next <= p.snd) →\n\
            (f2: (p, q: Pair<List<Nat>, Nat>) → ows = Some(q) → p.snd <= q.snd) →\n\
            (f3: (q: Pair<List<Nat>, Nat>) → q.snd <= o.next) →\n\
            ors = None ∨ ows = None ∨ next <= o.next {\n\
            match hr: ors {\n\
                None => λ _ _ _ => Inl(refl),\n\
                Some(rs) => match hw: ows {\n\
                    None => λ _ _ _ => Inr(Inl(refl)),\n\
                    Some(ws) => λ f1 f2 f3 => {\n\
                        let ro = l1(next, rs, f1(rs, hr));\n\
                        let wo = l2(rs.snd, ws, f2(rs, ws, hw));\n\
                        let r1 = ro.left;\n\
                        let w1 = wo.left;\n\
                        let ct = l3(ws.snd, o, f3(ws));\n\
                        let w2 = ct.right;\n\
                        Inr(Inr(omega(r1, w1, w2)))\n\
                    },\n\
                },\n\
            }\n\
        }",
    )
    .unwrap_or_else(|err| panic!("expected this to check, got: {err}"));
}
