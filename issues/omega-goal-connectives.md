---
title: omega refuses a goal that is a disjunction, an implication or an equivalence of relations
status: closed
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

## Log

- 2026-12-02: Landed on branch `worktree-agent-aee25db687c67bafb`
  (docs/tactics/omega-measure-reduction-design.md §29). Goals: `∨` by assuming
  a deciding disjunct false (its excluded middle spelled from its sides:
  `omega::nat_le_em` and siblings, `guard_em`, `em_and/em_or/em_not`), a
  compound disjunct distributed/reassociated first, bounded at 16 clauses;
  `↔` as two implications; `→` and `¬` of a connective introduce the domain;
  `True` is `trivial`. Facts: `¬(P ∨ Q)`, `¬(P ∧ Q)`, `¬¬P`, `P → Q` split,
  and a connective branch splits further (binders named by a hash of the split
  fact, at most 4 deep). Probes and controls:
  `lib/_tests/std/tactic/omega_connectives_tests.hthr`. Not read: a disjunct
  with no decision this frontend writes (`xs = ys` at `List`), quantifiers,
  `↔` facts, dependent arrows — no follow-on filed; none was asked for.
