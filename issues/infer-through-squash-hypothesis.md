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
