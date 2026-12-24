---
title: Stop repeating the same bookkeeping in data structure proofs
reviewed: 2026-12-23
milestone: [lang-proof-modularity, tac-general]
---
## Done when
When you prove that deleting a key keeps the other keys findable, you can focus on why the algorithm works. Heather takes care of facts like which slots a write left alone.

## Evidence
The proofs about collections that made this visible were in the old library. Their maps and tables are partly ported: Robin Hood, Swiss table, vectors and trees are in `lib/std/data`. `@[simp]` lemmas and `grind [lemma]` exist, but `simp_only`, `ematch` and registries for one kind of fact do not.

## Remaining
Find repeated steps in two different algorithms. Teach Heather the shared rule once, shorten both proofs and check that a genuinely wrong update still fails.

## Resume
Take `rh_remove` in `lib/std/data/hash/robin_hood.hthr`, whose removal theorem isn't ported, and `sorted_vec.hthr` as the second caller. Prove for each that a write leaves other slots alone. Write down which steps are the same, then register one rule for both and check that a wrong update still fails.

## Handoff
See [[automation-lemma-registries]] and `docs/tactics/compositional-automation.md`. `docs/tactics/algorithm-proofs.md` measures the old tactics, so its numbers and commands don't apply, but its list of repeated steps does. `scripts/perf why NAME` shows what one declaration costs.
