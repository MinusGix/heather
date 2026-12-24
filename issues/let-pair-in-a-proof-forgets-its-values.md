---
title: In a proof, `let (a, b) := (x, y)` forgets what a and b are
status: closed
labels: [elaborator,proofs,diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A `let` with one name keeps its value, and one with a pair doesn't:

```heather
import std::core;
theorem one(P: Nat → Sort, h: P(1)): P(1) { let a := 1; have x: P(a) := h; x }              // checks
theorem two(P: Nat → Sort, h: P(1)): P(1) { let (a, b) := (1, 2); have x: P(a) := h; x }
```

    error: type mismatch
    expected: P(a)
       found: P(1)

Nothing in the message says why `a` isn't `1`. Two `let`s work.

## Done when

`two` checks, also where the pair is a call (`let (a, b) := f(x)` with `a` for `f(x).fst`). If that can't be, the message says that `a` has no value here.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].

## Log
- 2026-12-24: **Done.** In a theorem, `let (a, b) := v` names the parts of `v`, also of a call, of a pair in a pair and of other records. The tests are at the end of `crates/k1-cli/tests/goals.hthr`.
  - It is still a `match` in a function, for a pair that a theorem gives, and for `let ⟨x, h⟩`. There the names stand for some parts, so no goal shows the whole proof.
