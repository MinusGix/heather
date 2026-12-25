---
title: Running times that Heather doesn't find yet: halving, products that share a way, and calls
status: open
labels: [library,native,feature]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

`time_counted` and `time_by_answer` ([README](../lib/std/cost/README.md#running-time)) find the time of 33 of the 42 programs of the [race](../bench/README.md). What the others show:

| What it would have to see | Program | Where one sees it |
| --- | --- | --- |
| **A product in a bound that shares a way** | `find_word`, perhaps `grep_word` | not looked into |
| **What is left is halved,** or a place is doubled | `heapsort`, `lower_bound` | `i := larger(…, 2 * i + 1, …)` |
| **A call inside of a loop** | `queens`, `quicksort` | the functions that call themselves |

`copy` and `kruskal` have no code that `by read` makes by itself.

Smaller things:

- **No minus in a bound.** `string_end(xs, n, i, fits)` goes from `i` to its answer, and takes about `9 * (end - i)`. The bound that is found is `9 * end + 4`, since a formula is a sum of products ([formula.hthr](../lib/std/cost/native/formula.hthr)).
- **After the optimizer** (`code_time_counted`) the merge has its time. The bubble pass hasn't: its bound needs `0 < n`, which the source proves, and the optimizer drops such facts once it has used them. For `json_scan`, `utf8_valid` and `lz4` the optimizer alone takes more than the 10 million steps that a theorem may take, before anything is said about time.
- **`time_by_answer`** is only for the code as it was read. It has to know that the code gives what the function gives, and nobody has told it so of the optimizer's code.

## Done when

Each row of the table has a program whose time is found, or an issue of its own that says what is missing.

## Log

- 2026-12-25: `lz4` has its time, `8 * m + 29 * n + 1` for `n` bytes in and room for `m` bytes out ([time.hthr](../bench/programs/lz4/time.hthr)). A byte that was read is an open number now, a difference that is computed before its test is known behind the test, and several variables may pay in one round. The walk had to become several times quicker for it. What still limits it: [[time-of-code-with-many-ways]].
