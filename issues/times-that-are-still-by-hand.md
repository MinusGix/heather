---
title: Running times that Heather doesn't find yet: halving, copies of a length that was read, and calls
status: open
labels: [library,native,feature]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

`time_counted`, `time_paid` and `time_by_answer` ([README](../lib/std/cost/README.md#running-time)) find the time of 31 of the 40 programs of the [race](../bench/README.md). What the others show:

| What it would have to see | Program | Where one sees it |
| --- | --- | --- |
| **The place in the output pays** for a loop that copies `count` bytes, where `count` was computed from bytes that it read | `lz4` | `for k in count { out[o + k] := xs[j + k]; }`, and then `o := o + count` |
| **A product in a bound that shares a way** | `find_word` | not looked into |
| **What is left is halved,** or a place is doubled | `heapsort`, `lower_bound` | `i := larger(…, 2 * i + 1, …)` |
| **A call inside of a loop** | `queens`, `quicksort` | the functions that call themselves |

For `lz4` the search for a plan ([find.hthr](../lib/std/cost/native/paying/find.hthr)) gives none, and I don't know at which loop it ends. `value` in it is a sum of bytes that were read, and a byte is `nothing` in [values.hthr](../lib/std/cost/native/paying/values.hthr). It could be an open number that is at most 255.

Two smaller things:

- **No minus in a bound.** `string_end(xs, n, i, fits)` goes from `i` to its answer, and takes about `9 * (end - i)`. The bound that is found is `9 * end + 4`, since a formula is a sum of products ([formula.hthr](../lib/std/cost/native/formula.hthr)).
- **After the optimizer** (`code_time_paid`) the merge has its time. The bubble pass hasn't: its bound needs `0 < n`, which the source proves, and the optimizer drops such facts once it has used them. For `json_scan` the kernel runs out of steps.
- **`time_by_answer`** is only for the code as it was read. It has to know that the code gives what the function gives, and nobody has told it so of the optimizer's code.

## Done when

`lz4` has a time of the form `a * n + b * m + c` for `n` bytes in and `m` bytes out.
