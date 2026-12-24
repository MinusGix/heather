---
title: Make `by positivity` cheap enough for every line
status: open
labels: [tactics, performance]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

One call of `by positivity` takes about 3.5 ms, for a goal as small as `0 < e / 2` with `0 < e` in scope. The new proofs in
`lib/std/analysis` use it for every ε: `derivative.hthr` alone has 77 calls. Rewriting `algebra` and `analysis` that way made the
modules of `analysis` 24 % slower to check, those of `algebra` 3 %, and nearly all of it is this tactic (measured on one core, with
the module cache off).

Nobody has looked yet at where the time goes. Candidates: reading every fact in scope before looking at the goal, and searching
for the instance of the class anew in each call.

## Where to start

`crates/elab-v2-arena/src/tactics/positivity.rs`, and `scripts/perf why Deriv::mul` on `lib/std/analysis/calculus/derivative.hthr`.

## Done when

A goal of this size costs what `omega` costs for `0 < n + 1`, and `crates/k1-bench/src/lib.rs` has a program for it.

## Log

- 2026-12-24: The time goes into comparing terms that are already written the same. `positivity` found out again and again whether the zero of a rule is the zero of the goal, and each time that took about 590 steps: the two were alike
  but for the number of a list of universes, and the shortcut for equal terms (`alike` in `solve.rs`) gave up there, so unification unfolded the class hierarchy. Now `positivity` remembers which terms are zero, and `alike`
  compares the universes too, last of all.

  In steps of the elaborator, which are the same on every run: `0 < e / 2` with `0 < e` in scope took 22,187 for the whole declaration, and the tactic itself about 13,900. Remembering the zeros brings that to 14,120 and 5,800, and
  the new `alike` brings the declaration to about 10,000. "signs in a sum" in `growth.tsv` went from 1,499,220 to 577,172. There is a program for halves there too now, "signs of quotients".

  Still open: `omega` takes 637 for `0 < n + 1`, the declaration included. Most of what is left is finding the order of the goal (`goal_order`), and elaborating a statement about an ordered field.
