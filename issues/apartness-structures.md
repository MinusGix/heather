---
title: One notion of apartness for every ordered type, with its laws
status: open
labels: [stdlib, mathematics, logic, relations, lost-in-cutover]
area: mathematics
created: 2026-09-02
updated: 2026-12-23
milestone: [math-classes]
---

On the reals, `¬(x ≈ y)` says too little to divide by `x - y`. What one needs is that they
are apart, `x < y ∨ y < x`, with a proof that says which. A user wants that relation and its
laws at every number type.

Today each type has its own (`Apart` at `Rat`, `cApart` at `CReal`), and at a class
`OrderedField` spells out `x < 0 ∨ 0 < x`. The generic theory is gone:

- `ApartBy`, apartness made from any strict order, with `apart_irrefl`, `apart_sym`,
  `apart_respects`, `same_of_not_apart` (two numbers that aren't apart are equal) and
  `not_apart_of_same`;
- `PseudoOrder::apart_cotrans`: if `x` and `y` are apart, every `z` is apart from one of
  them;
- `mul_cancel_apart_l` and `_r` in an ordered ring;
- the instances at `Rat` and `CReal`.

Old file: `git show legacy-final-2026-12:lib/std/algebra/ordered_field.hthr`.

Today's `Order` class (`lib/std/algebra`) is what they should be stated over. The rule
`K.lt_split` already gives the core of `apart_cotrans`. The planned tactic for signs
(`docs/library/division-design.md`, and the open proposal to write `x / y` in
[[k1-math-notation]]) will look for exactly this evidence, so one definition should serve
both.

The text before the move to K1: `git show legacy-final-2026-12:issues/apartness-structures.md`.
