---
title: Prove in Lean that data types keep K1 consistent
status: closed
labels: [kernel, soundness]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`K1.Model.consistent` in `lean/k1` said that the core rules can't prove `Empty`, up to
universe 3. Inductive blocks and coinductive records weren't covered, and nearly all of the
library uses them. Now they are.

The [plan](../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent) has
six steps, all done, and says what the theorem leaves out.

## Log

- 2026-12-24: Step 0, the sets, is done (`treeSet` and `recordSet` in `K1/Sets.lean`).
- 2026-12-24: Step 1 is done. The core is proved for K1's own rules, with the bound on
  universes as the only difference. No rule needed another condition.
- 2026-12-24: Step 2 is done. `Declare.lean` has the types and reductions that a data type adds, and
  `Generated.lean` compares them with what `crates/k1` does.
- 2026-12-24: Steps 3 to 5 are done, for inductive blocks, structures and records. The proof found that
  `crates/k1` reduced a projection of a `Corec` at the levels of the projection (`8de670922`).
- 2026-12-24: The first version asked for the checks at every level, which `List.{u}` can't pass at
  `u = 3`. A signature now has a set of instances in use, and an example has `List.{u}` up to 2.
- 2026-12-24: Closed. What connects this proof with the kernel is [[k1-lean-checker-with-data-types]].
