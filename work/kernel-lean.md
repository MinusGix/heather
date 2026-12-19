---
title: Prove what a checked Heather theorem means in Lean
reviewed: 2026-12-17
---
## Done when
For a theorem in Heather’s small core, we can show why passing the checker gives a valid theorem in Lean’s own logic. You can compare the two statements side by side.

## Evidence
Lean can already run a checker for Heather’s rules. That answers whether Heather would accept the proof. It leaves open how the theorem itself carries over to Lean.

## Remaining
Define the translation precisely and prove it preserves typing. Start with a theorem about lists and make clear where the two logics differ.

## Resume
Follow Horizon 2 in `docs/kernel/trust-and-bootstrap-status.md`. Pair `lib/c0/k0_spec.hthr` with a small LeanTT judgment. Check a dependent example through substitution, conversion and universe levels.

## Handoff
Keep K0 replay, a metatheorem about the translation, and user-facing proof export distinct. Compare the statement checks in [[export-checks-theorem]].
