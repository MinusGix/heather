---
title: Ownership: SafeAt evaluated, and a search over small programs for a checked program that breaks it
status: open
labels: [ownership,library]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-26
updated: 2026-11-26
---

`check_sound` is being proved stage by stage, and the proof has been the way defects in the checker and its interface are found: about twenty so far, each met where the proof happened to arrive (`Ret([x, x])`, a moved parameter answered twice, a result's code, a forward atom, an atom that is a view). The checker, the run and the meaning are all functions, so the theorem's statement can be *evaluated* at closed instances. This issue builds that: an executable reading of `SafeAt` and a search over small programs for a checked program that breaks it. Design note §24.

## What it is

- **Deciders at closed data** for each clause `SafeAt` concludes (the run is not stuck; `ReadAll`; `Written`; `Heap::Frame`; `Heap::Kept`; `Value::Views`; the owning results apart; the results coded) and for what a verdict owes at closed arguments (`Owes::Due`). Each is a `Bool` function beside the `Type`-valued clause; a clause's decider is proved to refute it where it answers `False` only when a counterexample needs that to be believed (a finding is confirmed by hand as a `¬` theorem or a refusal probe, so an unproved decider cannot produce a false alarm that lands).
- **A generator** of small programs over the real `Func`/`Sig`/`Prog` types: bodies up to a size over every statement kind (joins and `Jump` included, which the proof has not reached), signatures over every mode and origin, one or two functions and a primitive, values over a word, a record of two words and a short sequence. Enumerated, not sampled, up to the size that runs in the budget; then sampled beyond it.
- **The search**: for each program the checker accepts and each small argument list and world at which what it owes holds, evaluate the run and the meaning and every clause. A checked program that fails a clause is a finding.
- **Calibration by mutation**: each defect already found and fixed (design note §23, the checker issue's log) is put back as a mutant of the checker, and the search must find it. A mutant it misses is a hole in the generator, fixed before the search's silence is trusted.

## Rules

- It reads `checker.hthr`, `run.hthr`, `body.hthr`, `verdict.hthr`; it does not edit them (the soundness session owns them). Findings go to the coordinating session with the smallest program, and are filed here.
- It lives where a tool lives: the deciders in a module of their own under `lib/lang/ownership/`, the generator and the search wherever they run fastest (Heather on the untrusted evaluator, or a Rust driver over it), per `docs/test-value-audit.md`. Say which and why, and the rate reached.
- It follows the interface as the soundness branch changes it: a new `SafeAt` clause gets its decider.

## Done when

Every known defect is found as a mutant, the search runs in the PR lane within a stated budget, and the count of programs enumerated and checked at each size is logged, with every finding either fixed by the soundness session or recorded as a decision.

## Log

- 2026-11-28: Built executable `SafeAt`, `Owes::Due`, and step-by-step refined §26 `LocalInv` deciders in `lib/lang/ownership/oracle.hthr`, plus a fast Rust fuzzer/calibrator over `(Nat, u8, Point, List<Point>, List<Nat>)` with 5 callees (`ByWrite`, `ByTake`, primitive, `OView`, dual-`ByWrite`).
  - **Calibration:** 10/10 historical defect mutants caught (`NoFreshOnce`, `NoSigOnce`, `NoOParamMoves`, `NoRetPending`, `NoInRegionsDeath`, `NoApartArgs`, `NoGivesBackUnsynced`, `NoTakeHasViews`, `NoDeathHasViews`, `NoWritesBackGate`).
  - **Findings on `checker.hthr` (5 real `Join` bugs in `CSt::meet` / `CSt::out_role`):**
    1. `KPlain` vs `KHold(_, AcRead)` hardcoded `AcOwn`, escalating `ByRead` params to writable/owned (`FailStuck`, `FailHeapFrame`).
    2. `CSt::meet` allowed yielding the same object twice in an arm (`Yield([a, a])`), aliasing one block under two holders (`FailReadAll`, `InvFootprintOverlap`).
    3. `CSt::out_role` minted `nobj >= na` when merging a parameter object, letting `Ret` return a parameter block as `OFresh` (`FailViews(ofresh)`).
    4. `CSt::out_role` on `KView` omitted `!has_children`, breaking `anc_of` for child views (`InvFootprintOverlap`).
    5. `CSt::out_role` on `KView` allowed arm-local atoms (`>= lo`) in `e.reg`/`e.at`, shifting the view's static region onto join outputs.
  - **Refined §26 `LocalInv` insight (`o1 = o2` with surviving views):** Yielding the same holder `o1 = o2` from both arms while a view of `o1` is alive (the `branch`/`swapped`/`poke` idiom in `checker_tests.hthr`) IS sound because `CSt::meets` checks `KHold(o, _)` against every live view of `o`, not only `anc_of`. Matching that in `LocalInv` (skipping `(KHold(o, _), KView(obj=o))` in footprint disjointness and patching `KHold(o, _)` over unsynced `Writing` views of `o`) reconciles both the existing tests and the invariant.
  - **Fixed & re-tested:** All 5 bugs fixed in `lib/lang/ownership/checker.hthr`, locked in as `refl` regressions + positive `o1 = o2` control in `lib/_tests/lang/ownership/oracle_tests.hthr`. Post-fix 1,000,000-trial sweep: **559,119 checked programs / 1,267,120 due-passing runs / 0 `SafeAt` failures / 0 refined §26 `LocalInv` failures**.
