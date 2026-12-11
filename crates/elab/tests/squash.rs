//! Surface coverage for propositional truncation.

use heather_elab::{ElabError, Elaborator};

fn ok(src: &str) {
    let mut e = Elaborator::with_prelude().expect("prelude");
    if let Err(err) = e.elab_source(src) {
        panic!("expected success, got: {}", err.render(src));
    }
}

fn bad(src: &str) -> String {
    let mut e = Elaborator::with_prelude().expect("prelude");
    match e.elab_source(src) {
        Ok(()) => panic!("expected rejection"),
        Err(ElabError::Elab { msg, .. }) => msg,
        Err(other) => format!("{other}"),
    }
}

#[test]
fn both_squash_type_spellings_and_introduction_check() {
    ok("fn a(n: Nat) -> ∥Nat∥ { squash(n) }");
    ok("fn b(n: Nat) -> Squash<Nat> { squash(n) }");
    ok("fn inferred(n: Nat) -> ∥Nat∥ { let q = squash(n); q }");
    ok("fn unicode_code() -> Type { ∥Nat∥ }");
    ok("fn ascii_code() -> Type { Squash<Nat> }");
}

#[test]
fn dependent_squash_elimination_computes() {
    ok(r#"
fn map_squash(q: ∥Nat∥) -> ∥Nat∥ {
    squash_ind(q, λ z => Nat, λ x => squash(Succ(x)))
}
theorem beta(): map_squash(squash(0)) = squash(1) { refl }
"#);
}

#[test]
fn squash_elimination_cannot_return_unsquashed_data() {
    let msg = bad(r#"
fn release(q: ∥Nat∥) -> Nat {
    squash_ind(q, λ z => Nat, λ x => x)
}
"#);
    assert!(
        msg.contains("squash") || msg.contains("expected") || msg.contains("NotConvertible"),
        "{msg}"
    );
}

#[test]
fn rewrite_modulo_squash_on_goal_and_hyp() {
    ok(r#"
fn Good(n: Nat) → Type { n = n }

fn read<V>(f: Nat → V, i: Nat, ok: ∥Good(i)∥) → V { f(i) }

theorem rw_goal<V>(f: Nat → V, i, j: Nat, eq: i = j,
    h1: ∥Good(i)∥, h2: ∥Good(j)∥):
    read(f, i, h1) = read(f, j, h2) {
    rewrite(eq, refl)
}

theorem rw_goal_nested<V>(f: Nat → V, g: V → V, i, j: Nat, eq: i = j,
    h1: ∥Good(i)∥, h2: ∥Good(j)∥):
    g(read(f, i, h1)) = g(read(f, j, h2)) {
    rewrite(eq, refl)
}

theorem rw_hyp<V>(f: Nat → V, v: V, i, j: Nat, eq: i = j,
    h1: ∥Good(i)∥, h2: ∥Good(j)∥, hyp: read(f, i, h1) = v):
    read(f, j, h2) = v {
    rewrite(eq, in := hyp)
}

theorem rw_squashed_goal_with_squashed_proof(i, j: Nat, eq: i = j, h: ∥Good(j)∥):
    ∥Good(i)∥ {
    rewrite(eq, h)
}

theorem rw_squashed_goal_with_plain_proof(i, j: Nat, eq: i = j, h: Good(j)):
    ∥Good(i)∥ {
    rewrite(eq, h)
}
"#);
}

#[test]
fn cong_modulo_squash_direct_and_unfolded() {
    ok(r#"
inductive Arr<V> { ANil, ACons(hd: V, tl: Arr<V>) }

fn arr_len<V>(xs: Arr<V>) → Nat {
    match xs {
        ANil => 0,
        ACons(_, tl) => Succ(arr_len(tl)),
    }
}

fn InBounds<V>(xs: Arr<V>, i: Nat) → Type {
    match xs {
        ANil => Fin(0),
        ACons(_, tl) => match i {
            Zero => Nat,
            Succ(k) => InBounds(tl, k),
        },
    }
}

fn read<V>(xs: Arr<V>) → (i: Nat) → ∥InBounds(xs, i)∥ → V {
    match xs {
        ANil => λ _ q => match unsquash_empty(q) {},
        ACons(hd, tl) => λ i => match i {
            Zero => λ _ => hd,
            Succ(k) => λ q => read(tl, k, q),
        },
    }
}

theorem cong_direct<V>(xs: Arr<V>, i, j: Nat, eq: i = j,
    h1: ∥InBounds(xs, i)∥, h2: ∥InBounds(xs, j)∥):
    read(xs, i, h1) = read(xs, j, h2) {
    cong(eq)
}

record Box<V> { xs: Arr<V>, base: Nat }

fn Box::get<V>(self b: Box<V>, i: Nat, ok: ∥InBounds(b.xs, i)∥) → V {
    read(b.xs, i, ok)
}

theorem cong_unfolded<V>(b: Box<V>, i, j: Nat, eq: i = j,
    h1: ∥InBounds(b.xs, i)∥, h2: ∥InBounds(b.xs, j)∥):
    b.get(i, h1) = b.get(j, h2) {
    cong(eq)
}
"#);
}

#[test]
fn cong_and_rewrite_still_refuse_non_squash_dependent_mismatch() {
    let msg_rw = bad(r#"
inductive Tag(n: Nat) { MkTag(k: Nat, eq: k = n) }

fn read(i: Nat, t: Tag(i)) → Nat {
    match t {
        MkTag(k, _) => k,
    }
}

theorem bad_rw(i, j: Nat, eq: i = j,
    t1: Tag(i), t2: Tag(j)):
    read(i, t1) = read(j, t2) {
    rewrite(eq, refl)
}
"#);
    assert!(
        msg_rw.contains("depends on") || msg_rw.contains("motive") || msg_rw.contains("rewrite"),
        "unexpected refusal: {msg_rw}"
    );

    let msg_cong = bad(r#"
inductive Tag(n: Nat) { MkTag(k: Nat, eq: k = n) }

fn read(i: Nat, t: Tag(i)) → Nat {
    match t {
        MkTag(k, _) => k,
    }
}

theorem bad_cong(i, j: Nat, eq: i = j,
    t1: Tag(i), t2: Tag(j)):
    read(i, t1) = read(j, t2) {
    cong(eq)
}
"#);
    assert!(
        msg_cong.contains("cannot generalize") || msg_cong.contains("differ"),
        "unexpected refusal: {msg_cong}"
    );
}

#[test]
fn known_handles_squash_goals_and_empty_hypotheses() {
    ok(r#"
inductive P { MkP }

theorem known_direct_squash(h: ∥P∥): ∥P∥ { known }

theorem known_plain_into_squash(h: P): ∥P∥ { known }

theorem known_empty_squash<V>(h: ∥0 = 1∥): V {
    let e: ∥Fin(0)∥ = squash_ind(h, λ _ => Fin(0), λ eq => squash(absurd(eq)));
    known
}
"#);
}
