---
title: Make `while` elaborate to the library loop
status: open
labels: [elaborator,recursion,native]
created: 2026-12-22
updated: 2026-12-22
area: language
---

`while` and `for` elaborate through an accessibility argument, and nothing names the resulting loop.
A proof about such a function has no unfolding equation and no invariant rule to use, and `heather
build` reports the function as `Opaque`.

`lib/std/core/loop.hthr` has a loop with both (`Loop_run_unfold`, `Loop_rule`). If `while`, and
`decreases` functions whose recursive calls are all in tail position, became that `Loop`, then one
theorem would connect every source loop to compiled code. The
[sketch](../examples/compiler-sketch/sketch.hthr) proves that theorem (`loop_computes`) for a loop
written with `Loop` by hand. See the [compiler design](../docs/native/compiler-design.md) §5 and §7.

Related: [[decreases-plain-if-body]], [[owned-fn-ignored]].
