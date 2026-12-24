---
title: Prove what a checked Heather theorem means in Lean
reviewed: 2026-12-23
---
## Done when
For a theorem in Heather’s small core, we can show why passing the checker gives a valid theorem in Lean’s own logic. You can compare the two statements side by side.

## Evidence
`lean/k1` has the rules of today's kernel in Lean, with models that show they are consistent and a proof about a checker. An older one, `crates/core-kernel/lean`, runs a checker for the small core K0. Both say that Heather's proofs can be trusted. Neither turns a Heather theorem into a Lean theorem.

## Remaining
Define the translation precisely and prove it preserves typing. Start with a theorem about lists and make clear where the two logics differ.

## Resume
Pick one theorem about lists, write it to a declaration file with `heather wire`, and write by hand the Lean statement it should become. Then look at what `lean/k1/K1/Model.lean` assigns to its type: is that the same statement?

## Handoff
See `lean/k1/README.md` and Horizon 2 in `docs/kernel/trust-and-bootstrap-status.md`, which was written before the new kernel. Keep three things apart: replaying a proof, a theorem about the translation, and exporting a proof for users. Compare the statement checks in [[export-checks-theorem]].
