---
title: The time of code as it was read counts comparisons that only say what the source proves
status: open
labels: [proofs,native,ergonomics]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The reader says in the code what the source proves, for the optimizer. In insertion sort that is `i - k < n` for each access:

```text
b := d < n          a comparison
known(b)            says that it is true
x := to[d]
```

`known` has the price 0 in [`operations`](../lib/std/cost/native/time.hthr), but the comparison before it counts as 1. So `sort_time` went from `(13 * n + 8) * n + 1` to `(17 * n + 10) * n + 1`, though the optimizer drops all of these
and `sort_better_time` is `(9 * n + 8) * n + 1` as before. `memcpy`, `memchr`, binary search and the sieve have the same numbers as before, because the program itself makes the comparisons that their facts use.

For "did somebody make this quadratic?" it doesn't matter. But a number that grows when one proves more in the source is odd.

## What would help

An operation counts only if something else than `known` uses its result. `Prices` looks at one operation at a time and can't see that. Two ways:

- `dearest` in [bill.hthr](../lib/std/cost/native/bill.hthr) goes from the end to the start and could carry which places are used. Then `Goes` has to be counted in the same way.
- Drop unused operations before counting, with a theorem that this changes no result. The optimizer has that already, but only together with everything else.

## Done when

`sort_time` is `(13 * n + 8) * n + 1` again, with the facts in the code.
