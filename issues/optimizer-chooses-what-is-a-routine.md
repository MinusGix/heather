---
title: The compiler should choose which functions are routines of their own
status: closed
labels: [native,perf,optimizer,ergonomics]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

A function that another one calls is copied into it, unless somebody writes these two lines:

```heather
fn length::native → Native(length) { by read }
register native length::native;
```

One has to write them when a program gets larger, since the kernel runs the compiler for the proof, and that may take 100 million steps. This is the message for [json_scan](../bench/programs/json_scan/json_scan.hthr)
without them, when it was new:

> cannot compile json_scan: the kernel has to run the compiler for the proof, and this one takes more than the 100 million steps that one proof may take. … Split the function into shorter ones

But a routine costs a call, and a call saves and fetches registers. That can matter a lot. Cycles for a byte, the middle of eight places for the code:

| | in the first cache | in the second |
| --- | --: | --: |
| [lz4](../bench/programs/lz4/lz4.hthr) with four routines | 5.8 | 8.9 |
| with one, the least that compiles | 3.6 | 7.3 |
| `json_scan` with two routines | 6.6 | 10.4 |
| with one, the least that compiles | 6.5 | 10.2 |

Since then [proofs take fewer steps](optimizer-looks-ahead-into-every-loop.md). At 3b0f692c9, in the first cache and as the middle of eight places:

| | the largest proof, in million steps | cycles for a byte |
| --- | --: | --: |
| `lz4` with one routine | 49 | 3.6 |
| **with none**, as in the race now | 56 | 3.1 |
| `json_scan` with two | 50 | 4.7 |
| **with one**, as in the race now | 58 | 4.7 |
| with none | 95 | 4.4 |
| `radix_sort` with one | 31 | 16.7 |
| with none | more than 100 | |

Of the first four routines in `lz4`, three were called for each part of about nine bytes. In `json_scan` it made no difference. Nobody who writes the program can know which it will be.

## What should happen

- **More steps, or fewer needed.** A proof in pieces, one for each routine, is [[proof-about-a-program-in-pieces]].
- **The compiler chooses.** A small function, or one that is called from one place, is copied. If the whole gets too large, the compiler makes a routine of the largest piece outside the innermost loop.
  The `by read` can be written by the compiler, since it has no arguments.
- `heather build --report` names the routines, and what a call of each saves and fetches.

**Built so far:** a call of a tiny routine becomes its code: no loop, no call, at most 12 operations ([design](../docs/native/compiler-design.md#tiny-routines)). That is for small functions which are routines for another reason. `lz4` and the others above have loops in theirs.

## Done when

Neither `lz4` nor `json_scan` nor `radix_sort` in the race has the two lines, and none of them is slower.

## Log

- 2026-12-24: Built in heather build: a function that calls itself gets a routine, and if all in one is too much for a proof, the one that is called in the fewest loops, then the largest. Neither lz4 nor json_scan nor radix_sort has the two lines now, nor any other program of the race. What a call saves and fetches isn't in the report, which is in [[heather-build-tries-a-choice-of-routines-again]].
