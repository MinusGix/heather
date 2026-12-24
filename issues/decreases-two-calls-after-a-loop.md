---
title: A function that calls itself twice after a loop isn't accepted
status: open
labels: [k1,elaboration,termination]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Quicksort as one would write it:

```heather
fn sort(n: Nat, a: &mut Buffer(u32, n), lo, hi: u64, fits: hi.toNat() <= n) → Unit decreases hi.toNat() - lo.toNat() {
    if some: lo < hi {
        let m = partition(n, &mut a, lo, hi, some, fits);
        if lo <= m && m < hi {
            sort(n, &mut a, lo, m, by omega);
            sort(n, &mut a, m + 1, hi, fits);
        }
    }
}
```

> cannot prove sort_eq: tactic kernel: ran out of steps before deciding the goal

`partition` is the function with a loop in [bench/programs/quicksort](../bench/programs/quicksort/quicksort.hthr). With only one of the two calls, or with a `partition`
that has no loop, it is accepted. So the proof of the equation seems to compute the loop, once for each way to compare the two
sides. With a `Nat` that counts down in place of `decreases` it is accepted too.

The workaround is to call `partition` before each `sort` and to give the place to it.

**Done when** the function above is accepted, and the workaround in `bench` is gone.
