---
title: Test omega on generated systems
status: open
labels: [proofs, testing, arithmetic, solver, lost-in-cutover]
area: tactics
created: 2026-08-27
updated: 2026-12-24
milestone: [tac-arith]
---

Generate many small systems of facts, and compare `omega` with a search through all small values.

- `omega` proves a system that has a solution: a bug in the search. The kernel would refuse the proof, but
  the user sees a strange error.
- `omega` prints a "counterexample" that isn't one: happens today, see [[omega-div-mod-goal-cost]].
- `omega` gives up on a system without a solution: counted, and never more than before.

The old checker had this in Rust, with fixed seeds: 5,400 systems on a grid and 20,000 with four
inequalities, 91 of them missed. The tests of today (`crates/k1-omega/src/tests.rs`) are examples written by hand.

The systems should have equations, `≠`, `¬`, `/` and `%` by numbers, `max`, truncated `-`, `Nat` and `Int`. A
failure prints its seed and a small theorem in Heather that shows it. A part of the systems goes through the
checker as source, so that reading the goal is tested too.

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-property-testing.md`.
