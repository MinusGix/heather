---
title: Each `if` that changes what follows doubles the work of finding a running time
status: open
labels: [library,native,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

`time_counted` goes through the code of a function with what is known at each place ([walk.hthr](../lib/std/cost/native/paying/walk.hthr)). Where two ways meet again, it goes on with each of them by itself. So this takes twice as long for each further line with an `if`:

```heather
fn steps(xs: List<u8>, n: u64, fits: n.toNat() <= xs.len(), small: n.toNat() < 2 ^ 32) → u64 {
    let mut i := 0;
    while i < n {
        let mut step: u64 := 1;
        if xs[i] == 0 { step := step + 1 }
        if xs[i] == 1 { step := step + 1 }
        i := if n - i <= step { n } else { i + step };
    }
    i
}
```

| Lines with an `if` | Steps of the kernel for the bound |
| --- | --- |
| 1 | 0.25 million |
| 2 | 0.40 |
| 3 | 0.72 |
| 4 | 1.4 |
| 5 | 2.6 |

A theorem may take 10 million, so seven of them are too many. Of the programs in the [race](../bench/README.md), `lz4` is the closest, with 8.6 million. It has two lengths to read, with three ways through each, so nine ways to all that comes after.

It is only so if the loops share a way. Where the rounds can be counted (`formula_for`), each piece of the code is looked at once.

## What would help

A loop has the same trouble, and a remedy: its variables become open numbers, and rules say what is known of them, such as `i <= n` and `spent + 5 * i0 <= before + 5 * i`. The search finds these from what is known where the loop goes round ([find.hthr](../lib/std/cost/native/paying/find.hthr)). The end of a `block` could have such rules as well: found from the ways that lead there, checked on each of them, and then only one way goes on. For a length in `lz4` they would say that the place moved on, that it isn't beyond `n`, and that each byte paid 5, and a number for the rest.

What has to be new: a loop compares with its own variables at the start, and a block has none. So the search has to choose a place from before the block. And `walk_right` needs a case for it, much like the one for a loop.

## Done when

The table above grows by the same amount for each line, and `lz4` takes less than half of what it takes now.
