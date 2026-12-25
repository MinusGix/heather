---
title: Five tests fail on claude/style-d71c8c since the merges of the morning of 25 December
status: open
labels: [testing, library]
area: infrastructure
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

All five were run on 4ad3dceb7, unchanged, each by itself with `scripts/test --isolate`. On c1ed5a982 of the same morning, which has less of the round in it, the full suite had passed.

| Test | What it says |
|---|---|
| `project::std_facade_opaque_edits` (k1-modules) | `SortedVec::gap_for::loop_eq` takes more than the 100 million steps that the test gives |
| `full_data` (k1-corpus) | `Fuel` when it replays `std/data.hthr` with the default limits, probably the same |
| `objects::a_program_gets_its_memory_from_linux` (k1-cli) | `lib/std/memory/examples/primes.hthr:29`: unknown field or method `items` on `RawVec` |
| `objects::a_routine_for_bytes_works_on_packed_memory` (k1-cli) | the same |
| `equality::two_proofs_in_bars_are_one` (k1-cli) | `bars.hthr:50`, `by positivity`: there is no `zero` in the class `Order` |

- `SortedVec` uses `Index(xs)` since d4c03b913, which is probably the reason for the first two. I haven't tried the commit before it. `loop_eq` says that a loop is its own first round, so it should be cheap: `scripts/perf why SortedVec::gap_for` shows what is computed there.
- `heather check lib/std` accepts `primes.hthr`, and `heather build` for a program doesn't. So something is in scope there only if the whole library is read. That difference is worth more than the missing import.

## Done when

All five pass, and the reason for the difference between `check` and `build` is written here.
