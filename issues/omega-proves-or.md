---
title: omega proves P ∨ Q, and reads ¬(P ∧ Q)
status: open
labels: [tactics,ergonomics]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

In a loop over rows and columns, "everything before `(i, j + 1)` is done, and this isn't `(i, j)`, so it is before `(i, j)`" is a fact about four numbers:

```heather
theorem before({ i, j, k, l: ℕ }, less: k < i ∨ k = i ∧ l < Succ(j), other: ¬(k = i ∧ l = j)): k < i ∨ k = i ∧ l < j { by omega }
```

> omega: unsupported goal or hypothesis (expected linear Nat arithmetic)

`by ground()` takes the `∨` apart and then says that it can't prove `i < i`: it goes for the first half of the goal, where only the second is true. So the proof is a `match` with six lines, in `Matrix::fill_rule` of
`lib/std/linear/program.hthr`, twice.

`omega` already proves `P ∧ Q` ([[omega-proves-and]]), and reads a hypothesis `P ∧ Q`. `P ∨ Q` as a goal is `¬P → ¬Q → Empty` with its negations, all of which it reads. `¬(P ∧ Q)` as a hypothesis is `¬P ∨ ¬Q`, a split into two.
The toolchain before K1 did all this ([[omega-goal-connectives]]).
