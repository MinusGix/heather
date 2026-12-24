---
title: Differential counterexample diagnostics across isolated tactics (overflow, overlap, surviving branch, minimal bridge)
status: closed
labels: [tactics,diagnostics,bitvec,omega,grind]
area: tactics
milestone: [tac-general]
created: 2026-12-03
updated: 2026-12-24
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

## Progress (2026-12-10)

- **§1 (CutSat ℤ vs `BitVec(w)` differential overflow vs missing-bound diagnostics) — LANDED (`e76ad5474`):**
  `lib/std/tactic/cutsat_diag.hthr` extracts source-mapped concrete models via `SnapInfo` and re-runs the unbounded integer (ℤ) relaxation when `BitVec(w)` wraparound `CDvd(2^w, ...)` constraints are present, distinguishing modular overflow/underflow (`x = 18446744073709551615, x + 1 = 0`) from genuine missing bounds (`a = 6, b = 0, a + b = 6`), pinned by 8 `// expect-error:` refusal tests in `lib/_tests/std/tactic/cutsat_tests.hthr`.
- **§3–4 (HGrind surviving branch path & minimal missing bridge) — LANDED (`38679c714`):**
  `lib/std/tactic/hgrind_split.hthr` and `lib/std/tactic/hgrind_arith.hthr` surface minimal unmerged argument bridges (`hgrind: need a = b to merge f(a, k) and f(b, k)` / constructor clash), surviving split branch counts (`closed K of N branches; this branch remained open`), and bounded CutSat counterexample + BitVec overflow notes on failure, pinned by 12 `// expect-error:` refusal tests in `lib/_tests/std/tactic/hgrind_tests.hthr`.
- **Remaining:** §2 span/memory overlap concrete witness in `solver_mem` and porting differential overflow diagnostics into standalone `omega`/`bv_omega` if still needed.

## Done when

- `bv_omega` / `omega` surface concrete variable assignments on failure and
  distinguish modular overflow (true in ℤ, false in `BitVec(w)`) from missing
  bounds (false in ℤ).
- `mem_frame`, `adt_invert`, and `grind` emit focused counterexample / open-
  branch / minimal-bridge notes on failure, pinned by negative refusal tests
  (`// expect-error:`).

## Log

- 2026-12-04: Landed the shared layer and item 1, for every tactic at once: `crates/elab/src/counterexample.rs`.
  A failing `omega`, `bv_omega` or `by` tactic (`grind`, `cs_grind`, any other) whose refusal is the
  declaration's error gets a `counterexample: x = …` line: the variable values, each hypothesis
  instance that holds, the goal instance that is false (LHS/RHS values for data equalities), and,
  for `BitVec` sums/differences/products that leave `[0, 2^w)`, an `overflow:` line naming the
  wraparound and the missing no-overflow premise (true in ℕ, false in `BitVec(w)`). Two bounded
  engines: a CutSat model of the hypotheses and the negated goal (atoms mapped back to locals and
  `x.toNat()`), confirmed by evaluation, then a small-value enumeration (Bool, Nat, Int, BitVec
  corners, Option, List, flat enums/records) filtered by the hypotheses. Only evaluated, confirmed
  counterexamples are reported as such; a model over compound atoms that evaluation cannot
  confirm says "possible counterexample"; nothing found prints nothing.

  Zero overhead on passing proofs: refusal sites only record their goal; the search runs once, when
  the refusal is the error the module-level item fails with (not a probe, a tactic's inner
  `omega`, an elaborator fallback, or a derived branch equation). Pinned by
  `crates/elab/tests/counterexample.rs` (`searches()` unchanged over passing proofs) and the corpus
  `lib/_tests/std/tactic/counterexample_tests.hthr`. `HEATHER_COUNTEREXAMPLE_TRACE=1` says why a
  search found nothing.

  Still open: items 2–4 (`mem_frame` overlap witness, `adt_invert` surviving branch, `grind`'s
  minimal missing bridge), and a differential ℤ re-run for goals whose words are not reached by
  evaluation.
- 2026-12-24: Closed: merged into [[heather-disprove]]. Same need: a concrete example after a failure, for words too; its points are in the new text.
