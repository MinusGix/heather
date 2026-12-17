---
title: Use a Heather library theorem in a Lean or Rocq proof
reviewed: 2026-12-17
milestone: export-fragment
---
## Done when
You can pick a Heather theorem about lists, export it with everything it uses and cite it from a new proof in Lean or Rocq. You can see exactly which assumptions came along.

## Evidence
There’s already an exporter and a test that tries it across the library. Past runs turned up proofs it couldn’t translate, including ones about infinite data.

## Remaining
Try a real downstream proof with the current exporter. Document the supported part of Heather and give a useful reason when a dependency falls outside it.

## Resume
Run `scripts/export-recheck --wide` against the current checkout and inspect `crates/export/tests/library_wide.rs`. Compare the imported statement with the source and check assumptions in the target.

## Handoff
See [[heather-proof-export]], [[export-typed-translation]] and [[export-codata-m]]. Reproduce older refusals before spending time on them. Keep the first example small enough for a reader to repeat.
