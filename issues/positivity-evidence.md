---
title: Find the proof that an argument is positive
status: open
labels: [stdlib, elaboration, traits, design, ergonomics, lost-in-cutover]
area: language
created: 2026-10-10
updated: 2026-12-23
milestone: [tac-general]
---

Many theorems need an argument to be positive: a divisor, a capacity, the
length of a step. Writing that proof at each call is noise. The old checker
found most of these proofs by itself. The new one looks only at what is in
scope:

```heather
import std::num;
theorem mk(n: Nat, h: 0 < n): 0 < n + n { by omega }

theorem a(n: Nat, h: 0 < n): 0 < n + n { mk(n) }                  // fine
theorem b(n: Nat): 0 < (n + 1) + (n + 1) { mk(n + 1) }
```

```
error: `mk` needs `0 < n + 1`, and nothing in scope proves it
```

A default does work: `h: 0 < n := by omega` in the statement of `mk` makes
theorem `b` pass. It has to be written on each parameter, and `omega` knows
nothing about `Rat`, reals or a class.

## What was lost

- **Rules.** `evidence theorem succ_pos(n: Nat): 0 < n + 1 { … }` told the
  search how to prove such a goal. The words still parse, and do nothing.
- **`Pos<Nat>` in a parameter list**, short for `n: Nat` and a searched proof
  `n_pos: 0 < n`. As a result type it gave the fact the name `f::pos`. Today:
  `unexpected primitive arguments`.
- **The tactic `positivity`**, which goes through sums, products, powers and
  quotients. Today: ``unknown tactic `positivity` ``.

## What Minus decided in October 2026

Sugar over search, spelled `n: Pos<Nat>`. No class in the style of Lean's
`Fact`. Rules live in the ordinary search for a missing argument and are
spelled `evidence theorem`. Defaults such as `h: 0 < n := by omega` parse.

## Also wanted, never built

- A real type of positive numbers for places where there is no parameter to
  hang the proof on: `List<Pos<Nat>>`, `Pos<Rat> → Rat`. The proof inside
  should be hidden, so that two such numbers with the same value are equal.
- The same search inside a proof about any ordered field, where `<` is a
  parameter and not a fixed name. The old library had `PositiveBy`,
  `NegativeBy` and `NonNegBy` for this. Division for classes itself is
  [[k1-math-notation]].
- Then use it in the library: `mod_lt` and the lemmas about division take
  `0 < d`, and callers pass it by hand.

Old parts to reuse: `docs/library/positivity-evidence-design.md` (options,
decisions, what each call site became), and
`git show legacy-final-2026-12:lib/std/algebra/field_division.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/positivity-evidence.md`.

## From merged issues

- [[class-carrier-division-gaps]]: Inside a section over an ordered field, a goal written `K.unit < e` had the section's own `<` at its head, so no rule could be found for it and it had to be written with `PositiveBy`. Rules should be found by the class argument the relation fills. Messages from the search should show the names the user wrote, not the hidden ones.
