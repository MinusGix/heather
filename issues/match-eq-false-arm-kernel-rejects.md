---
title: A match with an equation: the kernel refuses the False arm when the goal unfolds to the scrutinee
status: closed
labels: [elaboration,motives,bug]
area: language
created: 2026-12-18
updated: 2026-12-24
---

A `match e: c { True => …, False => … }` whose goal mentions `c` only after unfolding a definition is accepted by the elaborator, and the kernel refuses the `False` arm (`NotConvertible`, "that type has no surface spelling"). The `True` arm of the same match is accepted, and both arms check when the same terms are returned from a helper that matches on a `Bool` variable instead.

Found while proving `List::for_in_stop_take` and `List::stop_count_through` (lib/std/text/regex/native.hthr and matcher.hthr, issues/regex-matcher-dead-state-stop.md). No recursion is needed:

```heather
import logic; import bool; import nat; import list;

fn cnt(xs: List<Nat>, p: Nat → Bool) → Nat {
    match xs { Nil => 0, Cons(a, t) => match p(a) { True => 1, False => cnt(t, p) + 1 } }
}

theorem cnt_hit(a: Nat, t: List<Nat>, p: Nat → Bool, e: p(a) = True): cnt(Cons(a, t), p) = 1 {
    cong_fn(λ (c: Bool) => match c as λ _ => Nat { True => 1, False => cnt(t, p) + 1 }, e)
}

theorem cnt_go(a: Nat, t: List<Nat>, p: Nat → Bool, e: p(a) = False): cnt(Cons(a, t), p) = cnt(t, p) + 1 {
    cong_fn(λ (c: Bool) => match c as λ _ => Nat { True => 1, False => cnt(t, p) + 1 }, e)
}

theorem cnt_same_step(a: Nat, t: List<Nat>, p, q: Nat → Bool, hp: (x: Nat) → p(x) = q(x), ih: cnt(t, p) = cnt(t, q)):
    cnt(Cons(a, t), p) = cnt(Cons(a, t), q)
{
    match e: p(a) {
        True => trans(cnt_hit(a, t, p, e), sym(cnt_hit(a, t, q, trans(sym(hp(a)), e)))),
        False => trans(cnt_go(a, t, p, e), trans(cong_fn(λ (m: Nat) => m + 1, ih), sym(cnt_go(a, t, q, trans(sym(hp(a)), e))))),
    }
}
// error[conv/mismatch]: the kernel rejected `cnt_same_step` (NotConvertible): this has type
// `cnt(Cons(a, t), p) = cnt(Cons(a, t), q)`, which does not convert to the type expected here
// (that type has no surface spelling)   -- at the `False` arm
```

The term in the `False` arm has exactly the goal's type, so the motive the elaborator builds for that arm must differ from the goal (likely an abstraction of `p(a)` taken from an unfolded goal, or the `e` binder's type). The elaborator should either build the same expected type the kernel checks, or refuse at elaboration with a pointer to the arm.

Workaround in use: state the arm as a lemma over `(c: Bool) → p(a) = c → goal`, prove it by `match c { True => λ e => …, False => λ e => … }`, and call it at `p(a), refl` (`List::stop_take_by`, `List::stop_count_through_by`).

## Done when

The example above checks, with a test under `crates/elab` or `lib/_tests` that keeps it checking.

## Log

- 2026-12-24: Closed: merged into [[match-arm-equation-k1]]. Same form; the old bug of the `False` arm is one more test for it
