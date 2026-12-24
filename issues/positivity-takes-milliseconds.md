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
