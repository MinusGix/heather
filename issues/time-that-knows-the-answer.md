---
title: The time of a function as a function of its answer
status: closed
labels: [library,native,feature]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-25
---

`string_end(xs, n, i)` in [json_scan](../bench/programs/json_scan/json_scan.hthr) goes from the first quote of a string to its last one. Its time is about `c * (end - i)` for some number `c`, where `end` is its *answer*. `time_le` can't say that: its bound is a function of the arguments. So one can only say "at most `c * n`".

For `json_scan` that is a bound with `n²`: it has at most `n` rounds, and each may call `string_end`. In truth each byte is looked at a few times, since the next round starts where `string_end` stopped. The same is so for `length` and `part` in [lz4](../bench/programs/lz4/lz4.hthr), and for each program that goes through a text with the help
of functions that go on from a place.

What it needs:

```heather
theorem string_end_time: string_end::native.time_le_by_result(operations, λ xs n i _ end => c * (end.toNat() - i.toNat()) + d)
```

`Takes` in [function.hthr](../lib/std/cost/native/function.hthr) has the way out `r` of a run already, so the bound can be a function of it. The rest is to hand it on: what one says of a call (`CallAccount` in [calls.hthr](../lib/std/cost/native/calls.hthr)) is one number today, and would be a function of the answer.

## Done when

`json_scan` has a time of the form `c * n + d`.

## Log

- 2026-12-25: `json_scan` takes at most `68 * n + 3` operations, found by `time_paid` ([time.hthr](../bench/programs/json_scan/time.hthr)). It didn't need the time of `string_end` for that: the reader puts such functions into the code that calls them, so there are loops inside of a loop and no calls. For a function by itself, `time_by_answer` finds a bound with the answer in it, such as `5 * find_byte(xs, n, c) + 4`. It needs no `time_le_by_result`, since the answer is a function of the arguments. What is left, `end - i` in place of `end` among it: [[times-that-are-still-by-hand]].
