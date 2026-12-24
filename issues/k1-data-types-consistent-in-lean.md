---
title: Prove in Lean that data types keep K1 consistent
status: open
labels: [kernel, soundness]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`K1.Model.consistent` in `lean/k1` says that the core rules can't prove `Empty`, up to
universe 3. Inductive blocks and coinductive records aren't covered, and nearly all of the
library uses them.

The [plan](../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent) has
six steps. The rest is about 2,500 to 3,500 lines.

## Log

- 2026-12-24: Step 0, the sets, is done (`treeSet` and `recordSet` in `K1/Sets.lean`).
- 2026-12-24: Step 1 is done. The core is proved for K1's own rules, with the bound on
  universes as the only difference. No rule needed another condition.
- 2026-12-24: Step 2 is done. `Declare.lean` has the types and reductions that a data type adds, and
  `Generated.lean` compares them with what `crates/k1` does.
