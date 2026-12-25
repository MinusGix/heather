# A model of the processor

The compiler has to choose: a jump or a choice without one, one round at a time or four, this instruction or that. Today it goes by fixed numbers. This is the design of a model that says about how long code takes, and of what is built of it.

Built, on 24 December 2026:

- [`Processor`](../../lib/std/cost/processor.hthr), a **small model** in Heather. It sees the instructions of one loop, and computes about how many cycles 100 rounds take.
- [`scripts/clock`](../../bench/clock/README.md), a **replay** outside of Heather. It runs a real program, writes down every instruction, and plays that back in a detailed model with caches and guesses.
- [How far both are off](../../bench/clock/results.md), for each program of the race.

Not built: the optimizer doesn't use it yet, and there are no theorems about cycles of a compiled program. Both are described here. This takes the place of [the design for the old compiler](performance-models-design.md), whose ideas it follows.

## In short

| | |
| --- | --- |
| **What does it see?** | The small model sees *steps*: a part of the processor, how long it takes, which values it needs, and which one it gives. Both the optimizer's operations and the final instructions can be written that way. The replay sees final instructions only |
| **Is it a Heather function?** | The small one is, so the compiler can ask it and a theorem can speak of it. The replay is a tool. It judges the small one, and finds out why a program is slow |
| **What does it cost in the checker?** | 2 to 3 ms for a loop of 10 steps, and 8 to 21 for one of 70. The small kernel counts in unary and doesn't finish such examples, which matters once a theorem rests on them |
| **How far is it off?** | The replay: 10% in the middle for 40 programs in three languages, and of 749 pairs of our programs, 4 are in the wrong order. The small one: 23% in the middle, and 18 of 601 pairs. [All numbers](../../bench/clock/results.md). [Two decisions](#where-it-is-wrong) it gets wrong are below |
| **What is measured?** | [All times of instructions](../../bench/clock/README.md#where-the-numbers-are-from), and what a wrong guess costs. Taken from tables: how many instructions are on the way at once |

## An example from start to end

Two loops ask `x < c` in each round, and nobody marked anything:

```heather
if xs[m] < c { lo := m + 1; } else { hi := m; }                 // a search
if xs[i] <= ys[j] { … i := i + 1; } else { … j := j + 1; }      // a merge
```

**1. Both can be done in two ways.** With a jump, the processor guesses, and is wrong now and then. With a choice (`cmov`), nothing is guessed, but the next round needs the result to know what to load. For the optimizer these look the same. In the race, the search is four times as fast with a choice, and the merge four times as slow.

**2. A round becomes steps.** Values have numbers. For the search, `lo` is 0, `hi` 1, `m` 2 and `xs[m]` 3:

```heather
fn middle → List<Step> {
    [
        step(simple, 1, [0, 1], 2),     // m := hi - lo
        step(shift, 1, [2], 2),         // m := m / 2
        step(simple, 1, [0, 2], 2),     // m := lo + m
        step(load, 5, [2], 3),          // xs[m]
    ]
}
```

After it comes either a jump that is wrong so many times in 100, or a comparison and two choices.

**3. The model has two numbers for a round**, and the larger one counts:

- **The chain**: the longest way through steps that wait for each other, from one round to the next. After a wrong guess, everything waits.
- **The crowd**: how many steps there are for each part of the processor, over how many of them that part does in a cycle.

| Cycles for a round | jump, never wrong | jump, half wrong | choice | the choice is faster from |
| --- | --: | --: | --: | --: |
| the search | 3.0 | 16.0 | 10.0 | 30 wrong guesses in 100 on |
| the merge | 1.5 | 13.0 | 9.0 | 40 |
| `a \|\| b` with a jump for each, or one for both | 4.0 | 13.0 | 4.0 | 20 |

**4. The last column needs no knowledge of the data**, and this is what the optimizer should ask for. `golden_cove.pays_from(by_jump, by_choice)` computes it. Then one guess is left, how often the test goes wrong, and it only has to be on the right side of 30 or 40:

- *A loop that halves what is left*, such as `hi - lo`, learns one bit in each round. If all answers are as likely, nobody can guess it: 50.
- *Any other test*: 10. Most tests are easier than that.

So the search gets a choice and the merge a jump. This is the first thing that the [issue](../../issues/optimizer-infers-from-a-processor-model.md) asks for.

**5. The report says why**, with the number that a person can check against their data. This is how it could look:

```
search.hthr:8   if xs[m] < c       without a jump: about 10 cycles a round, and 16 with one.
                                   The loop halves hi - lo, so nobody can guess this test.
merge.hthr:19   if xs[i] <= ys[j]  a jump: about 2 cycles a round if it is easy to guess. Without one, about 9.
                                   That is faster only if more than 40 of 100 guesses are wrong.
```

**6. The race decides whether this was right.** Cycles for a search, and for a word of a merge, with [the choices written by hand](../../bench/what-if/steers):

| | jump | choice | gcc -O2 |
| --- | --: | --: | --: |
| search in 4,096 words | 214 | **52** | 229 |
| search in 131,072 | 371 | **144** | 385 |
| search in 4 million | 1420 | **1260** | 1436 |
| merge of 4,096, which the processor learns by heart | **2.7** | 11.1 | 2.2 |
| merge of 131,072, which it can't | 10.9 | 11.2 | 10.3 |

Both decisions are right at each size, without a mark.

## A second example: why quicksort is slower than gcc's

Ours takes 179 cycles for a word, and gcc's 145. `scripts/clock --why quicksort` shows what each instruction did. This is the inner loop, which runs 14 times for a word:

| Instruction | Runs for a word | Wrong guesses in 100 |
| --- | --: | --: |
| `cmp r9,r10; ja` (is `i <= j`?) | 14.7 | 0 |
| `cmp r10,rax; jae` (is `j < hi - 1`?) | 14.7 | 8 |
| `mov r11d,[rdi+r10*4]` | 13.7 | |
| `cmp r11d,r8d; jae` (is the word below the last one?) | 13.7 | 31 |
| … the exchange, and `j + 1` | | |
| `cmp rdx,r9; jbe` (is `lo <= i`?) | 13.7 | 0 |

1. **Where the time goes.** There are 6.2 wrong guesses for a word, at about 21 cycles each. That is 130 of 179 cycles, and gcc has the same: 5.7 of them, so 120 of 145. A choice doesn't help, since the arm stores.
2. **What is ours alone:** the two tests that never fail. They are in the source, since `omega` needs `lo <= i` and `i <= j` in each round.
3. **What if they weren't there?** `scripts/clock --without 40251f,402522 quicksort` answers it: *one cycle less*.
4. **The processor says 12 to 16.** I replaced the first test by [bytes that do nothing](../../bench/what-if/never_false/quicksort.s): 163 to 166 cycles. Without both it is 161. So half of the distance to gcc is these two tests, and the model is wrong about them.

So the advice for the optimizer comes from the measurement, and not from the model: leave out a test that holds in every round, as it does in `lower_bound` already. The model found the place to look, and got the reason wrong.
This is why the replay is judged by the processor before anybody believes it.

## The two sizes

**Why two?** What decides in the search are 7 steps and one number for guesses. A detailed model adds the queue in front of the units, the caches, which jumps the processor remembers, and stores that are loaded again. For that it has to know every address and every jump of a real run, and it runs a million instructions. The compiler has neither, and a theorem about it would be about nothing that a person can follow.

So the small one chooses, and the detailed one says whether that choice was a good one, before a processor does. If they disagree, one of them is wrong, and the processor says which.

**From the optimizer's operations to steps.** This is a function on [`Op`](../../lib/native/op.hthr), beside `usual_price`, and belongs to the optimizer:

| Operation | Part | Cycles | Slots |
| --- | --- | --: | --: |
| `plus`, `minus`, `both`, `either`, `differ`, a comparison whose bit is needed | `simple` | 1 | 1 |
| `plus` with a small constant, on 64 bits | `free` | 0 | 1 |
| a shift, `select`, a jump with its comparison | `shift` | 1 | 1 |
| `times`, the high half, counting bits | `multiply` | 3 or 4 | 1 |
| a load | `load` | 5 | 1 |
| an operation whose load is needed only by it | its own | its own | 0 more |
| a store | `store` | 1 | 1 |
| a constant, a length, a prefix of a list | none | | 0 |

A comparison and the jump on it are one step. An address `xs[i]` is part of its load.

**From instructions to steps.** `scripts/clock --small` does this, to compare with the race. The tables for it are in [golden_cove.toml](../../profiles/golden_cove.toml). A function on `Ins` in Heather would be the next step for the theorems below. The order of the two matters: the optimizer sees a loop before registers are given out, so it can't know that a value will be kept on the stack.

## What the optimizer does with it

In this order, which is my guess of what is worth most:

1. **A jump or a choice**, as above. In place of the fixed 4 and 8.
2. **One jump or two for `a || b`.** In place of the fixed 3. The same question with other steps.
3. **Which way through a loop has no jump that is taken.** `parse_decimal` takes two for each digit, over code that hardly ever runs, and gcc one. The processor remembers a limited number of jumps, so ours probably fills that memory twice as fast: with 20 to 300 numbers both versions take 31 to 34 cycles for a number, and with 1,200 ours takes 60 and gcc's 40.
4. **Several rounds in one.** If the crowd is the larger number, this only saves the counting and the test at the end. If the chain is, as in `sum`, where each addition waits for the one before, then four sums side by side make it four times shorter, and the crowd says when more of them stop to help.
5. **What to say first in the report.** The loop with the most cycles that could go.

**The model never makes a program wrong.** It only chooses between programs that are proved to do the same.

**A small difference isn't one.** The small model is off by 18% on average. So the optimizer should leave its usual choice only for a difference of a fifth or more. Below that, take the smaller code.

**It says "about", and never a tenth of a cycle.** Three things go to the reader: which way it went, about how many cycles for each way, and what would change the decision. The last one is the most useful, since a person can know it.

## What a theorem can say

[Costs](../library/cost-design.md#several-cost-models) has a `CostModel` with a state, and a theorem names its model. The processor fits in there, with one idea and one change:

- **The idea.** A run adds up what each operation costs. In a processor many run at once, so what is the cost of one? *By how much it makes the end later.* A load that nobody waits for costs 0, and the multiplication in `fnv1a` costs 3. The sum over a run is the time from start to end. The state is the `Clock` of the small model, with the cache of one line that Costs has already.
- **The change.** A step has to know *when* each of its arguments is there. Now it gets their values and, for buffers, their addresses, in a table of numbers that goes along with the run. If that table held a note that the model chooses, and not always an address, a note could have both. Then `memory` stays as it is, and the processor is one more model.

`time_le` would then say for `fnv1a` something like: at most `4 * n + 12` cycles in `golden_cove`, for every input. It is a theorem about the model. How far the model is from the chip stands beside it, as a measurement.

What can't come out that way is a good bound where jumps are guessed. "At most" has to take each guess as wrong, as long as nobody proves something about the data.

## Where it is wrong

These are measured, and not repaired:

- **A test that never fails** costs up to 0.9 cycles in each round of quicksort. Both models say nearly 0. It is the jump and not the comparison. In a short loop of its own the same jump costs less than half a cycle, and nothing if the other jumps are easy to guess. I don't know the reason.
- **A merge that nobody can guess.** The small model says 13 with a jump and 9 with a choice, and the replay 14.9 and 10.0. On the processor there is no difference (10.9 and 11.2). A merge has a jump by default, so the decision is right anyway. With the mark on it, a choice would win nothing.
- `merge` with 4,096 words (the replay is 1.2 to 1.5 times too slow, in all three languages), `utf8_valid` (1.3) and Rust's `parse_decimal` (1.5).
- **A long row of jumps**, and [small inputs that the processor learns by heart](../../bench/clock/README.md#where-it-is-wrong). `json_scan` is the worst: 1.9 times too slow with a small text, and 1.2 with a larger one.

I don't correct a number to make one program of the race fit. Such a number would be wrong for the next program.

## What it leaves out

The small model:

- the memory, but for what one writes into `takes`: a load that has to go to the second cache takes 16, and the model can't know it
- one round that doesn't wait for the one before *for a long time*: a whole search is independent of the next one, so several run at once. Really a search with choices takes 51 cycles in place of 120
- what a store wrote and a load needs
- a loop in a loop, vectors, and `rep movs`
- a jump on a way that the processor hasn't seen lately

The replay knows these, and [leaves out others](../../bench/clock/README.md#what-it-leaves-out): where code lies in memory, what is done after a wrong guess and thrown away, and what else runs on the machine.

## Questions

306 to 308 are answered (Minus, 25 December).

**306. Which processor?** "Ideally we could tune it to the machine we're on, having a default profile for an arch and the particular machine someone is using." So there are two:

- **A usual profile for each architecture.** It is taken if nobody says anything, and it is the same wherever one compiles. For x86-64 that is Golden Cove for now.
- **A profile of one's own machine,** which a command measures and writes into a file. Whoever names it in `heather.toml` or on the command line gets code for that machine. The name stands in the report, so nobody wonders why two computers made different code. **The command is there:** [`heather processor`](../../profiles/README.md) runs about 60 loops for four seconds and needs no compiler. `heather build` takes the file with `processor = "processor.toml"` in `heather.toml` or `--processor`, and the report names it. No choice of the optimizer rests on it yet.

A profile only says what things *cost*. Which instructions may be used is another setting, and a profile never turns one on.

The old compiler had both parts (`git show legacy-final-2026-12:docs/native/performance-models-design.md`, section 4). `scripts/import-llvm-sched` made profiles for seven processors from LLVM's tables (`profiles/llvm`). `heather obj fit` ran 17 small loops, each of which shows one number, and took the 5th percentile, so that other programs on the computer didn't matter. On a Ryzen 5700X it found the known times, and 17 cycles for a wrong guess where LLVM says 13.

**307. How often is a jump guessed wrong?** The old compiler didn't guess that from the source. It ran the program on data that somebody had chosen, with a model of the predictor (`heather obj sim`), and compared that with the processor's own counters. For a binary search over 16,383 keys the model said 7.98 wrong guesses and the processor 7.92, and without the jump it took 144 cycles in place of 236. But its data was one case: random keys.

Minus asks: "How much can we measure in representative cases without overfitting to one particular case?" The proposal:

1. **From the shape of the loop,** as recommended: 50 of 100 if a round halves what is left, 10 otherwise. That needs no data, and is taken if there is none.
2. **From data, if a project has some.** It names several sets for a function, such as random, sorted and real keys. A run counts for each test how often it went wrong, and the counts go into a file in the project that one can read. So the code doesn't depend on who compiles.
3. **What is used is a side and not a number.** For each choice the model knows from which rate on it pays, for example 40 of 100. If all sets are on one side of that, by a margin, the choice is clear. If they disagree, the one is taken whose worst case is less bad, and the report says so. A choice that only one set wants isn't made. That is what keeps it from being fitted to one case.
4. **One set is left out and asked afterwards:** is the code faster on it, too?
5. **Each value is seen once.** A processor learns a small set by heart if it comes again and again, and real data is new each time. *Measured* on Golden Cove, for a test that is random with half of the answers yes: 3.6 cycles for each if the same 2,048 bytes come again, 8.6 for 8,192 and 13.6 for 32,768 ([the loops](../../bench/clock/results.md)). So only the first way through the data counts, and it has at least some ten thousand tests.

[An issue](../../issues/count-wrong-guesses-on-several-sets-of-data.md) says where to begin.

**308. How sure must the model be?** It depends on how exact the model is, so the number is not a constant of ours: it is the error that the clock measures for the profile (`bench/clock/results.md`). For Golden Cove and the small model that is about a fifth. A profile with a larger error changes less.
