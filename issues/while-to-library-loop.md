---
title: Make `while` elaborate to the library loop
status: closed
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

## Log

- 2026-12-22: `while` and `for` are now `Loop`, named `f::loop`, with the equation `f::loop_eq` and invariant rules (`Loop::repeat_rule`, `Loop::count_rule`, `Loop::each_rule`). See `examples/first-steps/loops.hthr` and the loops section of `docs/proof-guide.md`.

  `decreases` functions whose calls are all last keep their own form. Written as a `Loop` by hand, a function that counts down cost the kernel over twice as much per step, and ran out of steps at 50,000 where recursion did not. `Refl()` proved no more either way. `Loop::repeat_unique` and `Loop::unique` prove from `f_eq` that such a function equals a loop, so one theorem about `Loop` still reaches both.

  `heather build` still reports these functions as `Opaque`. That waits for the new compiler.
