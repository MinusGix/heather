---
title: Looking into each loop before it starts costs the proof about a program up to 38% more steps
status: open
labels: [native,perf,optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

`programs_in_bench_give_the_answers_of_c` fails, since `json_scan` needs more than the 100 million kernel steps that one proof may take. It isn't far over: its largest proof, `made_2`, takes

| Commit | Million steps |
| --- | --: |
| fdc6c4a4b, the compiler of the last recorded run | 95.2 |
| 47e60d4f3, the parent of aaa4f493d | 96.8 |
| aaa4f493d and later: 54044eeb5, 729d3bdbc, 90a094ed8, 5fe818c54 | 117.9 |
| 5fe818c54 with a kernel that remembers calls (`claude/fast-kernel-types`) | 106.5 |

The test passed on 729d3bdbc only because `scripts/race --check` looks at what compiled in the last recorded run, and `json_scan` came into that list later, with 0e883e16f. The proofs in bars and `--timings` changed nothing here.

## Why

aaa4f493d asks for a length once before a loop. For that, `Graph::leading` ([walk.hthr](../lib/native/optimize/walk.hthr)) puts all operations at the start of a loop's body into the graph, for each loop, once in the plan (`through.hthr`) and once in the walk. So the graph
is larger for all that comes later. Nearly every program got dearer from fdc6c4a4b to 54044eeb5, and most of that is probably this commit: `insertion_sort` 38%, `automaton` 37%, `hash_probe` 36%, `checksum` 28%, `json_scan` 24%, `utf8_valid` 16%, `sha256_block` 1%.

Of the 117.9 million steps of `json_scan`, about 43 million go to looking things up in a `Table`: 66,591 times, with about 7 subtractions each. `sub` alone is 30 million. It is no fast operation of the kernel.

## What could cut it

1. **Look ahead only for what can be used before the loop**: a length, a division, and what these are computed from. Not tried.
2. **A lookup with fewer steps.** Done, see the log. A tree that goes by the bits of the number, as this said first, takes *more* steps: 1,026 for a lookup
   among 150, where it was 835. A halving costs the kernel no less than a subtraction.
3. **`string_end` as a routine of its own**, like `word_end` today: tried, and not enough, 103.3 million. And it is the workaround that [[optimizer-chooses-what-is-a-routine]] wants to be rid of.

## Done when

`json_scan` compiles again, with some room below the limit.

## Log

- 2026-12-24: `Table::get` finds out with one subtraction whether a number has a value and where it is, and `once` lets the kernel remember the search. With the kernel that remembers calls, the proof about `json_scan` takes 98.3 million steps, and 106.5 before. The other programs take 1 to 6% less. `json_scan` still doesn't compile: to work out its bytes first (`Native::outcome`) takes 100.1 million, 0.1% too many. With the first way it would have room.
