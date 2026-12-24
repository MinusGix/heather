---
title: The running time of the optimized insertion sort runs out of steps
status: closed
labels: [proofs, performance, regression]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
milestone: [nc-optimizer]
---

`lib/std/cost/native/optimized.hthr` doesn't check on `claude/next` at a07212aa2:

```
lib/std/cost/native/optimized.hthr:67:139: error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
        … Table::of_list(sort::native.routine.params), sort::native.better())(End, sort_says(n), …
```

`sort_shown_is` and `sort_bound_is` both stop at `sort::native.better()`, so it is the optimizer that takes more steps, and not the statement. This stops `scripts/test` at the
library check.

**Where it comes from.** Two merges that are fine alone. The files of `lib/std/cost` at 6a0da8430, put into each of these:

| Commit of `claude/next` | |
|---|---|
| a3fddfee1 | checks |
| 833385cbd, the heap compiles, with the optimizer's changes to sums | fails |
| 854582137, da135eb65, 12ab0f5bf | fails |
| 264e94398, where the cost files arrived | fails |

It wasn't seen, since no branch had both. Between a3fddfee1 and 833385cbd, 4dc75db8f, 27d13ecf0 and 7ed45848e change the optimizer. Another spelling of `i - k - 1`, which is `i - k + -1` after
27d13ecf0, doesn't help.

[[compute-a-goal-on-request]] says that the kernel computes such a term at once where the elaborator runs out of fuel.

## Log

- 2026-12-24: - 2026-12-24: Settled for this theorem. `sort_better_time` is `sort::native.code_time_counted(Refl())` now, and the two theorems that ran out of steps are gone: they had what is left to prove written out by hand. Only the bound is written down, and the kernel compares it with the one that it computes from the code. It checks on 03619d23d with the newer optimizer, in 2 seconds. When the optimizer gets better the bound changes, and then the check says so.
