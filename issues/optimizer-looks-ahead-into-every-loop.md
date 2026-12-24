---
title: Looking into each loop before it starts costs the proof about a program up to 38% more steps
status: closed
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

The test passed on 729d3bdbc only because `scripts/race --check` looked at what compiled in the last recorded run, and `json_scan` came into that list later, with 0e883e16f. It looks at all programs of `bench/programs.toml` now. The proofs in bars and `--timings` changed nothing here.

## Why

aaa4f493d asks for a length once before a loop. For that, `Graph::leading` ([walk.hthr](../lib/native/optimize/walk.hthr)) puts all operations at the start of a loop's body into the graph, for each loop, once in the plan (`through.hthr`) and once in the walk. So the graph
is larger for all that comes later. Nearly every program got dearer from fdc6c4a4b to 54044eeb5, and most of that is probably this commit: `insertion_sort` 38%, `automaton` 37%, `hash_probe` 36%, `checksum` 28%, `json_scan` 24%, `utf8_valid` 16%, `sha256_block` 1%.

Of the 117.9 million steps of `json_scan`, about 43 million go to looking things up in a `Table`: 66,591 times, with about 7 subtractions each. `sub` alone is 30 million. It is no fast operation of the kernel.

## What could cut it

1. **Look ahead only for what can be used before the loop**: a length, a division, and what these are computed from. Tried, and it works. See below.
2. **A lookup with fewer steps.** `Tree::find` in [table.hthr](../lib/native/table.hthr) subtracts at each level. Halving is a fast operation (`BitVec::digit`), so a tree that goes by the bits of the number would need no `sub`. That helps every program, also the plan of the registers. A part of this is done (da89861e5): one subtraction in place of two, and the same lookup is free the second time. `json_scan` went from 106.5 to 98.3.
3. **`string_end` as a routine of its own**, like `word_end` today: not enough alone, 104.8 million at 2ca81742c. And it is the workaround that [[optimizer-chooses-what-is-a-routine]] wants to be rid of. The race's program has it now, since 1 alone isn't enough either.

## The first one, measured alone

A patch of 30 lines that asked first whether the start of a loop's body asks for a length or divides at all took `json_scan` from 87.8 to 75.6 million steps at b949e8730, `automaton` from 8.3 to 6.4, and `insertion_sort` from 11.3 to 9.3. In the middle of the race's programs it was 0.95 times as many steps, with the same code. What is in the optimizer now goes further: see the log.

The six rules that came with 21a5020ce cost nothing in `insertion_sort` and `automaton`: leaving one of them out saves no steps, and without `fewer_at_most` `insertion_sort` takes 4.5 million more.

`heather build --report --json` has `steps` for each function, and `--report` names those above 75 million.

## Done when

`json_scan` compiles again, with some room below the limit.

## Log

- 2026-12-24: The look ahead is only there now if a length, a division or a shift could go before the loop, and it stops at the last of these. Beside it, a guess about a loop is refuted from the end of its body, which took a quarter off json_scan. Its largest proof takes 65 million steps now, before 118. insertion_sort takes 10, automaton 7, hash_probe 7, checksum 12, find_in_lanes 16.
