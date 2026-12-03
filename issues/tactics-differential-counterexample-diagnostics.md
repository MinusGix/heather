---
title: Differential counterexample diagnostics across isolated tactics (overflow, overlap, surviving branch, minimal bridge)
status: open
labels: [tactics,diagnostics,bitvec,omega,grind]
area: tactics
milestone: [tac-general]
created: 2026-12-03
updated: 2026-12-03
---

When an automated tactic (`bv_omega`, `omega`, `grind`, or a pluggable blackboard
solver) fails on a CS verification goal, the user usually missed a small
precondition — a `u64` overflow guard, an off-by-one `i < xs.len()`, a
disjointness hypothesis `Apart(dst, src)`, or a `xs = Nil` edge case. Today a
failure prints the normalized goal state or raw E-graph rather than explaining
*why* the claim is falsifiable.

## What is wanted

A shared diagnostic layer where each isolated solver can produce a **concrete,
source-level counterexample** when search saturates without closing the goal,
and where **differential runs** distinguish classes of failure:

1. **Overflow vs. missing-bound diagnosis (ℤ vs. `BitVec(w)`):**
   When `bv_omega` / `bv_mod` fails on a bit-vector goal, also test the
   unbounded integer (ℤ) relaxation via `omega`:
   - *Proved in ℤ, falsifiable in `BitVec(w)`*: report an explicit wraparound
     witness (e.g. `i = 0xFFFF_FFFF_FFFF_FFFF`, `i + 1 = 0`) and state that the
     goal holds over integers but fails due to modular overflow.
   - *Falsifiable in both ℤ and `BitVec(w)`*: report the concrete CutSat/SAT
     model mapped back to source variable names (e.g. `i = 4, xs.len() = 4`,
     suggesting `i < xs.len()` vs. `i <= xs.len()`).
2. **Span / memory overlap witness (`mem_frame`):**
   When `Span::Disjoint` / `Span::Within` fails, extract a concrete witness
   address `x` (and base/len assignment) from the LIA model where the two spans
   collide or the inner span escapes.
3. **Surviving branch path (`adt_invert`):**
   Report which constructor/branch path remained open after killing impossible
   branches (e.g. "closed 3 of 4 branches; open on `xs = Nil`").
4. **Minimal missing bridge (`grind` / blackboard):**
   When LHS and RHS sit in distinct E-classes with the same head constructor or
   function, highlight the smallest unmerged argument pair (`need a = b` to
   merge `f(a, k)` and `f(b, k)`) ahead of the full E-graph dump.

## Related

- [[bv-decide-fast-counterexample]] (SAT model extraction for `bv_decide`)
- [[heather-disprove]] (general disproof / counterexample search)
- [[grind-port]] (stuck E-graph as the failure interface)
- `docs/tactics/blackboard-solvers-design.md` (pluggable blackboard solvers)

## Done when

- `bv_omega` / `omega` surface concrete variable assignments on failure and
  distinguish modular overflow (true in ℤ, false in `BitVec(w)`) from missing
  bounds (false in ℤ).
- `mem_frame`, `adt_invert`, and `grind` emit focused counterexample / open-
  branch / minimal-bridge notes on failure, pinned by negative refusal tests
  (`// expect-error:`).
