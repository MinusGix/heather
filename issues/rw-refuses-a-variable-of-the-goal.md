---
title: `rw` refuses a goal whose own `∀` binds a proof about the old value
status: open
labels: [tactics,rw]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`rw` refuses this since the change for division (`98b2d5595`, `af6abb2b4`). At `1f08a23` it was accepted:

    import std::core;
    struct Even { n: Nat, even: ∥n = n∥ }
    theorem t(e: Even, n: Nat, same: e.n = n): ∀ s: ∥n = n∥, e = Even::mk(n, s) { rw(-same); λ s => Refl() }

    error: rw can't change `n` to `e.n` here: `@0` in the goal is about `n`, and would have to change too

`@0` is the variable `s`, bound in the goal itself. Its type changes together with the rest, so nothing about it is old, and the rewritten goal is well typed.

This is how one proves that two values of a `struct` with a hidden proof are equal when their data are.

## Cause

`stays_old` in `crates/elab-v2-arena/src/tactics/step.rs` goes under the binder and puts the domain into the context as it is written, `∥n = n∥`. Then it
compares the type of `s` with what `Even::mk` wants after the change, `∥x = x∥` for the new `x`, and finds a difference. The domain that goes into the context
should have the changed part abstracted too, or a variable bound inside the goal should count as new.

## Meanwhile

    eq_subst_r(λ x => ∀ s: ∥x = x∥, e = Even::mk(x, s), same, λ _ => Refl())

is what `lib/std/finite` and `lib/std/graph` use (`FinSet::eq_of_elems`, `Graph::ext`). It is short enough to stay.

## Done when

`t` checks, and the refusals in `crates/k1-cli/tests/division.rs` (`rw_says_which_proof_it_lacks`) stay.
