---
title: The small kernel copies the whole body of a definition with a universe each time it unfolds it
status: closed
labels: [kernel,performance]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

When the small kernel unfolds a definition with a universe parameter, it copies the whole body and fills in the universe in every node. For a definition without one it uses the body as it is.

`levels` in `crates/k1/src/expr.rs` returns at once if there are no arguments. Otherwise it walks through all of the term, also through the parts in which no universe occurs. Each node costs a step, and a
part that was shared is copied once for each use (see [[small-kernel-repeats-shared-terms]]).

**What it costs.** `class Operation<F, X, Y>` in `lib/std/cost/operation.hthr` may have its types in any universe, or only in the lowest with `class Operation<F: Type, X: Type, Y: Type>`. The programs and
proofs are the same. The number of proofs in `lib/std/cost` that the small kernel leaves unfinished, on 2026-12-24:

| Steps for each | any universe | the lowest |
| ---: | ---: | ---: |
| 20 million | 37 | 29 |
| 100 million | 30 | 23 |

`merge_sort_comparisons` and `search_finds` are among those that it only finishes with the lowest one. So the library now says `: Type` there. The cause is from reading the code. I didn't count the steps of `levels` by themselves.

## Done when

`levels` returns a part without universe parameters as it is, as `replace_inner` does for a part without free variables (`loose_bvars`). Or we decide that the bit in each node isn't worth it in a kernel
that should be small. In the first case `Operation` can lose its three `: Type` (`costs_in_the_small_kernel` in `crates/k1-cli/tests/library.rs` shows whether it works).

## Log

- 2026-12-24: Measured, and closed without a change to the kernel. Copying isn't what costs. These are the unfinished proofs of `lib/std/cost`, with 20 million steps for each:

  | Kernel | any universe | the lowest |
  | --- | ---: | ---: |
  | before | 37 | 29 |
  | parts without a universe are returned as they are | 37 | 29 |
  | arguments of calls compared first ([[small-kernel-opens-structures-first]], now in the kernel) | 27 | 21 |
  | the same, and parts without a universe returned as they are | 24 | 21 |
  | arguments first, and each filled-in body remembered | 24 | 21 |
  | all three | 22 | 21 |

  Over all of `std` the last three leave 1 to 4 declarations fewer unfinished, of about 220, with 4 to 6% fewer steps. A flag in each node, or another table, is a lot for that in a kernel that should be small.
  `Operation` keeps its `: Type`, which still saves 6 proofs. What the rest of the difference comes from isn't known. One reason is likely that two copies of one body are never the same node, so
  the kernel compares them piece by piece.
