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

## The model is there

[`lib/std/cost/processor.hthr`](../lib/std/cost/processor.hthr) computes about how many cycles a loop takes, and [its design](../docs/native/processor-model-design.md) goes through the search and the merge from start to end.
A round is a list of steps: which part of the processor, how long, what it reads and gives, and how often it is guessed wrong.

```heather
golden_cove.for_100(round)                        // about how many cycles 100 rounds take
golden_cove.pays_from(by_jump, by_choice)         // from how many wrong guesses in 100 on the choice is faster
```

The second one is what to ask, since it needs no knowledge of the data. [choices.hthr](../lib/std/cost/processor/choices.hthr) has three loops written out:

| | with a jump | without | faster without from | measured |
| --- | --: | --: | --: | --- |
| a search, cycles for a round, half of the guesses wrong | 16 | 10 | 30 of 100 | a whole search: 214 and 52 |
| a merge that is easy to guess | 1.5 | 9 | 40 | 2.7 and 11.1 |
| `a \|\| b` with a jump for each, a third wrong | 7.8 | 4 | 20 | 8.3 and 3.6 |

**What to do in the optimizer:**

1. A function from `Op` to a `Step`, beside `usual_price`. The design has [the table](../docs/native/processor-model-design.md#the-two-sizes).
2. For a test whose arms are straight: the steps of the round with a jump, and those with a choice. Then ask this, which is in [choices.hthr](../lib/std/cost/processor/choices.hthr) since 2026-12-25:

   ```heather
   usual_processor.wants_choice(by_jump, by_choice, halves)     // : Bool
   ```

   `halves` says whether each round halves what is left, or whether the mark is there. The answers to 306 to 308 are in it: `usual_processor` is Golden Cove unless a project names another one, `wrong_guesses` is 50 of 100 or 10, and `is_worth` asks for more than the model is off on that processor (`off`, 23% for Golden Cove).
   `what_it_decides` proves that `lower_bound` gets a choice and `merge` a jump. For anything else that is unusual, there is `usual_processor.is_worth(usual, unusual)`.
3. The same for the second part of `a || b`, in place of `apart_enough`.
4. The report: both numbers with "about", and the last column as advice.

It takes 2 to 3 ms in the checker for a loop of 10 steps, and up to 20 ms for one of 70. So ask it for loops, and not for every test.

**It says no** to differences that are smaller than the model is off. For Golden Cove that is a fifth. And it is wrong about two things: a merge that nobody can guess (it says that a choice wins, and there is no difference), and the next point.

## Findings from the race for the optimizer

- **`sieve` lost its rounds with known steps, and a quarter of its speed** (2026-12-25): 1.80 cycles for a byte in place of 1.41, though it runs a little fewer instructions. Before, the optimizer wrote out the loops for 2 and 3, which are more than half of the work, with `add rcx, 2`. Since the source has no needless tests any more, it doesn't, and there is one loop with `add rcx, rax`.
  Golden Cove does `x + 2` before it takes a place, so that no round waits for the one before (`small_additions_free` in [the profile](../profiles/golden_cove.toml)), and `x + y` takes a cycle. So writing out known rounds is worth something also where it saves no test, and this is the first example where the profile decides: on Zen 3 both should take the same.
- **`add_add` costs something in `heapsort`**: 1.9 cycles in a round, and up to 0.8 of that can be where the code lies ([gains.md](../bench/results/gains.md), 2026-12-25). Without the rule it even has half an instruction fewer. It is the only rule of 46 changes where a loss is clearer than the noise.

- **A test that never fails isn't free.** `partition` in [quicksort](../bench/programs/quicksort/quicksort.hthr) asks `lo <= i && i <= j` in each round, for `omega`. Without `i <= j` ([by hand](../bench/what-if/never_false/quicksort.s)), a word takes 163 to 166 cycles in place of 179, and 161 without both. gcc needs 145. So half of the distance is there. In `lower_bound`, the optimizer finds that such a test holds, and leaves it out.
  Here it would have to see that `i` and `j` start equal, that `j` grows in each round, and `i` by at most as much.
- **A way through a loop with fewer jumps that are taken.** In `parse_decimal` each digit takes two, over code for the largest numbers that hardly ever runs, and gcc's takes one. With up to 300 numbers both take 31 to 34 cycles for a number. With 1,200, ours takes 60 and gcc's 40. The likely reason: the processor remembers a limited number of jumps, and ours fill that memory twice as fast. The replay shows the same slowdown. The arm that seldom runs should be out of the way, behind the loop. Not tried by hand yet.

## Where the simple picture is wrong

These were measured before the model was there:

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
