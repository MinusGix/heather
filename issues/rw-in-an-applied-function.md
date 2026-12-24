---
title: "`rw` leaves the old value behind in a goal that is a function applied to its argument"
status: open
labels: [tactics,rw]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A lemma about any property is often used with a `λ`. The goal that it leaves is this function, applied. `rw` finds nothing there:

    import std::core;
    theorem all(p: ℕ → Bool, h: ∀ n: ℕ, p(n) = true): p(0) = true { h(0) }
    theorem t(p: ℕ → Bool, h: ∀ n: ℕ, p(n) = false): (! p(0)) = true { all(λ n => ! p(n), λ n => by rw(h(n))) }

    error: rw rewrite step 1 left residual (|m: Nat| !p(m))(n) == true (occurrence 0)

The goal is `(λ m => ! p(m))(n) = true`. With `ground(h(n))` it checks, since `ground` computes first. If `rw` took such steps in the goal before it looks for
the left side, it would see `! p(n)`, which is also what one expects to read in the message.

It came up in `lib/std/graph/topological.hthr`, after `FinSet::all_iff`.

## Done when

`t` checks.
