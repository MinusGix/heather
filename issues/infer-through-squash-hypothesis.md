---
title: Read a fact inside bars, ∥P∥, when P can be tested
status: open
labels: [tactics,ergonomics,proofs]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-06
updated: 2026-12-24
---

`∥P∥` is a proof of `P` whose content may not be used. When `P` can be tested, such as `a < b`, that doesn't matter: the
proof can be recovered (`Squash::recover`). Nothing does it by itself:

```heather
theorem u(a, b: Nat, s: ∥a < b∥): a < b { by omega }
```

    error: omega: counterexample to a < b [b = 0, a = 0]

`by ground()` fails too, and so does the search for a missing argument: `need(i, n)` with `h: i < n` wanted and `∥i < n∥` in
scope. Then one writes `h := Squash::recover(…)` at each call. An erased proof in a record or a parameter is where this comes up.

Wanted: `omega`, `ground` and the search read `∥P∥` as `P` when `P` has a test. A goal `∥P∥` is proved by proving `P`.

The text before the move to K1: `git show legacy-final-2026-12:issues/infer-through-squash-hypothesis.md`.

## Log

- 2026-12-24: This is what matrices without entries outside need most ([trial 6](../docs/library/matrices/6-no-junk.hthr), question 404). Their entry takes `∥i < m∥`, and a sum hands `∥k < n∥` to its terms. `A[i, k]` asks `omega` for `i < m ∧ k < n`, which doesn't see the two facts, so a definition says `A.entry(i, row, k, low)`. The other direction is as frequent: `omega` for a goal `∥j - n < p∥` ("unsupported goal"), so one writes `squash_map(column, λ h => by omega)`. Tried in a scratch build, on no branch: `omega` takes a goal out of its bars, and gets the bare proof of each `∥a < b∥` in scope as a fact. The trial then says `A[i, k]` and `by omega` in all these places.
