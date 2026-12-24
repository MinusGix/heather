---
title: omega should read a hypothesis that is an ∧ behind a name
status: open
labels: [omega,tactics]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn Small(a, b: Nat) → Sort { a < 3 ∧ b < 4 }
theorem t(a, b: Nat, h: Small(a, b)): a + b < 7 { by omega }
```

> omega: counterexample to a + b < 7 [b = 7, a = 0]

`omega` proves a goal that is an `∧` by a name ([[omega-proves-and]]), and reads a hypothesis that is written as an `∧`, but not one behind a name. It passes over
`h` without a word, and the counterexample contradicts `h`. `have ⟨x, y⟩ := h;` before it is enough.

It could unfold the names of hypotheses as it does for the goal. What that costs has to be measured, since every fact in scope would be looked at. At least the
message should list the facts that it didn't read.
