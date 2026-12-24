---
title: "`ground` doesn't split a disjunction that the goal waits for"
status: open
labels: [tactics,ground]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

When a `match` in the goal waits for a call that gives a disjunction, `ground` stops:

    import std::num;
    import std::tactic::ground;
    theorem t<P, Q>(test: Nat → P ∨ Q, a, x: Nat): (match test(a) { Inl(_) => x, Inr(_) => x }) = x { by ground() }

With `test: Nat → Bool ∨ Nat` it splits and proves it. A test in the library is often such a
disjunction, `∀ x, y: A, x <= y ∨ y < x`, and one can't use it in a function that `ground` should reason about.

With a decision that is computed from another one, the certificate is wrong:

    import std::core;
    import std::num;
    import std::algebra::order;
    import std::tactic::ground;
    class Three<A: Order> { compare: ∀ x, y: A, x < y ∨ x = y ∨ y < x }
    fn eq_dec<A: Three>(x, y: A) → x = y ∨ ¬(x = y) {
        match A.compare(x, y) {
            Inl(lt) => Inr(λ e => { rw(e) in lt; A.lt_irrefl(y, lt) }),
            Inr(Inl(e)) => Inl(e),
            Inr(Inr(gt)) => Inr(λ e => { rw(e) in gt; A.lt_irrefl(y, gt) }),
        }
    }
    theorem u<A: Three>(a, b: A, x, y: Nat, h: x = y): (if or_bit(eq_dec(a, b)) { x } else { y }) = x { by ground() }

The message is `K1 rejected declaration`, without a reason.

`class Compare` in `lib/std/finite/compare.hthr` has the decisions as fields, `le_decide` and `eq_decide`.
`ground` splits on their bits, and that is also the better class. The two failures remain for other code.

## Done when

`t` and `u` check, or `ground` says what it can't do.
