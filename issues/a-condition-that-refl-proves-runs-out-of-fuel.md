---
title: "`Condition::taken(Refl())` runs out of steps instead of finding the condition"
status: open
labels: [elaborator,performance]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

    import std::core::condition;
    theorem t(x: ℕ): (if x = x { 1 } else { 2 }) = 1 { Condition::taken(Refl()) }

    error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps

`Condition::taken<P, A>(inst d: Decide<P>, h: P, …)` has to find `P` from the goal, which only has the test, a `Bool`. With a proof whose type is known, such as `Refl(x)`, it
works. `Refl()` and `λ e => none` with a contradiction `none` don't say what `P` is, and then the search doesn't end. The printer already finds the condition from the test (`claim` in
`crates/elab-v2-arena/src/print.rs`), and could do so here.

It takes a moment to see, because the message speaks of a declaration that is too big, and this one has one line. `lib/std/graph` met it in `Rooted::place_start`.

## Done when

`t` checks, or the message says that `P` isn't known.
