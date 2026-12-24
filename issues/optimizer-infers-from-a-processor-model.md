---
title: Infer which tests can't be guessed, and what to fetch early, from a model of the processor
status: open
labels: [native,perf,optimizer,lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

In a search, the processor guesses each comparison wrong half of the time, and code without a jump is four times as fast (50 cycles and 193, for a table in the first cache). In a merge that the processor can learn,
code without a jump is four times as slow (10.4 cycles for a word and 2.7). Without a mark the compiler makes a jump in both. The mark is built (question 305):

```heather
if Native::unguessable(xs[m] < c) { lo := m + 1; } else { hi := m; }
```

Minus agreed to this mark on 24 December 2026, and added that it must not replace a compiler that finds this out by itself. The previous toolchain had
a model of the processor, and used it to choose and to fetch memory early. That should come back.

## Where the simple picture is wrong

These are measured, and a model that is worth having gets them right:

- **The same merge** of 131,072 words, which the processor can't learn, takes 11.2 cycles with a jump and 11.0 without. So "nobody can guess this test" isn't enough for a choice. In both, the chosen place says what is loaded next, so with a choice each round waits for the load of the one before. In a search the choice wins in spite of that, and in a merge it doesn't. Saying why, in numbers, is the first task of the model.
- **A search in 4 million words** takes 1007 cycles with a jump and 953 without. A jump that is guessed right has already asked for the next word, and that is worth nearly as much as the wrong guesses cost.
- **`a || b` with a random `a`**, where `b` is true whenever `a` isn't: a jump for each part takes 8.3 cycles, and one for both 3.6.

## What a very small model says

A trial on 24 December 2026, not kept as a program. It has three numbers: 6 operations at once, 5 cycles for a load, 14 to 17 for a wrong guess. It follows only which instruction waits for which, with a window of 512, and lets the test and its jump count as one. On loops without wrong guesses it was within 10% for `sum`, `dot`, `prefix_sums`, `find_byte`, `count_bits`,
`fnv1a`, `crc32` and `add_big`. It said 9.8 for the 13.6 cycles of SHA-256, and 1.5 for the 4.8 of `bubble_pass`, since it knew nothing of a stored word that is loaded again.

| Cycles | a choice | a jump, guessed right to half wrong | measured: choice, jump |
| --- | --: | --: | --: |
| a round of `merge` | 9.0 | 1.5 to 13 | 10.4 and 2.7 learned, 11.0 and 11.2 not learned |
| a search in 4,096 words | 25 | 18 to 186 | 50, 193 |
| a search in 4 million words | 500 | 106 to 960 | 953, 1007 |

- **Both are decided rightly without knowing the data,** by taking the smaller risk. In the merge a choice can lose 7.5 cycles for a round and a jump 4. In the search a choice can lose 7 for the whole search and a jump 160.
- **Why they differ:** in both, each round waits for the one before. But a search is over after 12 rounds, and what comes after it doesn't wait, so the processor does two searches at once. The merge goes on, so nothing is left to do beside it. So a model has to know whether a loop is short, and loops that halve something are.
- **Where it is too good:** in tables larger than the first cache its times for a choice are half of the measured ones.

[What each rule promises and brings](../bench/results/gains.md) is a second test: the column "the round" is one number for a round, by the prices of today.

## What the compiler can know without being told

- **From the shape of the loop.** A loop that halves `hi - lo` in each round gets one bit of information from each test. If all answers are equally likely, no test in it can be guessed.
- **From a run.** Count the wrong guesses on data that the project gives, such as the arguments of a benchmark.
- **From the model.** What a wrong guess costs, against what it costs that the next load has to wait for the comparison. This is what separates the search from the merge.

The mark stays for whoever knows more about their data. The output should say for each such test which way it went and why.

## Fetching early

A search in a large table knows some rounds ahead which lines of memory it may need. The old compiler had `prefetch` as a function that returns its argument, and chose the distance by the model. It never changes what a program returns, so the only
question is whether it helps.

## What to reuse

- [Performance models](../docs/native/performance-models-design.md): the parts of the model (what each instruction needs, the window of instructions, caches, fetching ahead, guessing), and how to fit it to a real processor.
- [The field report](../docs/native/performance-modeling-showcase.md): on one search in 4 MiB the model said 213.05 cycles and the processor needed 213.99. It also found why code with fewer instructions was slower there.
- The old programs: `git show legacy-final-2026-12:crates/cli/src/perf_sim.rs`, with `perf_fit.rs` and `perf_obj.rs` beside it.

The model is never trusted. It only chooses between programs that are proved to do the same.

[[machine-code-speed-tools]] is about showing a person why code is slow, and should use the same model. [[bytes-level-branchless-select]] has what is built for choices without a jump.

## Done when

- `lower_bound` in the race gets a choice and `merge` a jump, without a mark in either, and the output says why.
- The numbers that the planner has by hand come from the model: 4 for the arms of a choice and 8 with a mark, and 3 for the second part of `a || b`. The 48 operations for a loop that is split or written out are about the size of the code against its speed, so a model alone doesn't say them.
- A search in a table larger than the cache fetches ahead where the model says that it helps, and the race shows that it does.
