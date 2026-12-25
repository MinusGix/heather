---
title: Find the time of loops that count down, in steps of 64, or with a widened number
status: closed
labels: [library,native,feature]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-25
---

`time_counted` finds the time of a program if its loops go up in steps of 1 ([counting.hthr](../lib/std/cost/native/counting.hthr)). Of the 39 programs of the [race](../bench/README.md) that is so for 17. For these it isn't, and the reason is one of four:

| What it would have to see | Programs that lack it | An example |
| --- | --- | --- |
| **Steps of 8, 16 or 64** | `checksum`, `checksum_by_hand`, `sum_in_lanes`, `dot_in_lanes`, `xor_into`, `find_in_lanes` | `while 64 <= n && i <= n - 64 { …; i := i + 64; }` |
| **Counting down** | `insertion_sort`, `heapsort`, `interpreter` | `while 0 < left { left := left - 1; … }` |
| **One of two counters goes up** | `merge` | `if … { i := i + 1 } else { j := j + 1 }` |
| **A number that was widened** | `radix_sort` | `for i in m` with `m: u32` tests `resize(i) < resize(m)` as `u64`, and adds 1 to `i` as `u32` |

All four can be said by hand today, with `time_by` and how many rounds are left.

## How

- *Widened:* the note for a value gets one more entry, "the same number as the value in place `n`, whose type has the same limit". A test then also gives the fact about those two places.
- *Down:* a variable gets `x - 1`, and the test says that it was more than 0. Then at most as many rounds are left as `x` says.
- *Steps:* the facts know only `<` today. They need `x <= n - 64` and `64 <= n` too, and from them `x + 64 <= n`. The number of rounds is then `n / 64`.
- *Two counters:* the sum of what is left for both.

`bubble_pass` and `partition` in `quicksort` go up to `n - 1`, which is at most `n` only if `n` isn't 0. The code doesn't test that, since the function asks for it.

## Done when

`time_counted(Refl())` proves the time of `sum_in_lanes`, `insertion_sort` and `pass` in `radix_sort`.

## Log

- 2026-12-25: All four kinds in the table are found now. Steps and counting down by `time_counted`, and widened numbers too. Two counters of which one moves, and loops up to `n - 1`, by `time_paid`, where each round is paid by the variable that moves on ([how it works](../docs/library/cost-design.md#loops-that-share-a-way)). The theorems for `sum_in_lanes`, `insertion_sort` and the whole `radix_sort` are beside the programs, in `time.hthr`. What is left for other programs: [[times-that-are-still-by-hand]].
