---
title: omega refuses a goal that is a disjunction, an implication or an equivalence of relations
status: open
labels: [omega,tactics,proofs]
area: tactics
created: 2026-12-02
updated: 2026-12-02
---

`omega` read a goal only as `False`, one affine `Int`/`Nat` relation (or its
negation), a conjunction of those, or a defined proposition unfolding to one.
A disjunction was refused outright:

```
theorem l1(m, n: Nat): m < Succ(m) ∨ (Succ(m) <= Succ(m) ∧ n < Succ(n)) { omega }
// `omega` got stuck: Omega currently expects `False` or an affine `Int`/`Nat`
// relation goal, got `Or<…>`
```

The motivating shape is a lexicographic `decreases (a, b)` obligation,
`a' < a ∨ (a' <= a ∧ b' < b)` (deeper for more components), which callers
close by trying `Inl(omega)` / `Inr(And(omega, …))` branch by branch; and a
goal neither of whose disjuncts holds alone (`x < y ∨ y <= x`) has no such
workaround at all. Facts had a related gap: a connective split's branch split
nothing further, so `h: x < y ∨ x = y ∨ y < x` was read one level only, and
`¬(P ∨ Q)`, `¬(P ∧ Q)`, `¬¬P` and `P → Q` facts were not read.

Wanted: Lean's treatment — `∨`, `∧`, `¬`, `→`, `↔` of the relations omega
reads, in the goal and in facts, by case analysis on decidable atoms, with the
case splits bounded.
