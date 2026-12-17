---
title: Stop repeating the same bookkeeping in data structure proofs
reviewed: 2026-12-17
milestone: [lang-proof-modularity, tac-general]
---
## Done when
When you prove that deleting a key keeps the other keys findable, you can focus on why the algorithm works. Heather takes care of facts like which slots a write left alone.

## Evidence
The library already has reusable rules for collection proofs. Removal proofs still have to spell out several steps about where values moved.

## Remaining
Find repeated steps in two different algorithms. Teach Heather the shared rule once, shorten both proofs and check that a genuinely wrong update still fails.

## Resume
Start with the removal example in `docs/tactics/algorithm-proofs.md`. Try one registry entry or inferred witness in a second collection proof. Compare source, proof time and failure diagnostics with `scripts/bench-proofs`.

## Handoff
See [[automation-lemma-registries]], [[owned-behavioral-proof-ergonomics]] and `docs/tactics/compositional-automation.md`. Return to the second caller before adding another special case.
