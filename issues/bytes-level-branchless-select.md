---
title: Compute a choice without a jump when the jump is hard to predict
status: open
labels: [native, ownership, bytes-level, perf, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer, nc-way-down]
created: 2026-12-13
updated: 2026-12-25
---

In a search, the next step depends on a comparison that nobody can predict. A jump there is guessed wrong half of the time, and each
wrong guess costs 13 to 17 cycles. The code should compute the answer without a jump:

```
fn step(i, v, x: u64) → u64 { (i << 1) + (if v < x { 1 } else { 0 }) }
fn step::native → Native(step) { by read }
```

**Built on 2026-12-24** ([how](../docs/native/compiler-design.md#a-choice-in-place-of-a-jump)): `step` is a comparison and `setb`. `if c { a } else { b }` becomes `cmov` where both sides are cheap and can't go wrong, and where the chosen word doesn't decide a later
jump or from where a word is loaded. `Bool::select(c, a, b)` is always a choice.

**What is left:**

- **The search itself.** In `lower_bound` the chosen words steer, so it keeps its jump, and a choice would be [four times as fast](../bench/what-if/steers/lower_bound.s) for random keys. The compiler can't know that, and `omega` can't look into
  `Bool::select`, so the loop can't be written that way. Question 305 is a mark on the test that means nothing.
- **A load that is allowed in both cases** may also move out of its arm. Today none does.
- **A hint to fetch memory early**, below.
- **Finding out by itself** which test can't be guessed: [[optimizer-infers-from-a-processor-model]]. The mark is agreed since 2026-12-24.

Measured with the old compiler, on a search in 4,096 entries (Eytzinger order), nanoseconds for a lookup:

| Keys | with a jump | the same in Rust |
| --- | --- | --- |
| random | 38.38 | 9.38 |
| skewed | 29.04 | 23.29 |

It then learned to use `setb` and `cmov` here.

## What should happen

- `step` becomes a comparison, `setb` or `adc`, and no jump.
- `if c { a } else { b }` becomes `select` when both sides are cheap and can't go wrong, and the answer is hard to predict.
  A branch that is guessed right is cheaper, so this is a choice by the cost model, and the author can ask for one or the other.
- A load may only move out of its branch when it is allowed in both cases.
- **A hint to fetch memory early.** The same search gains from `prefetch`. It has no meaning, so it needs a function that returns its argument and
  that the compiler knows. The old one had it.

## Done when

`lower_bound` in `lib/native/examples` has no jump that depends on a key, and its time on random keys is close to gcc's (800 against 144 ticks
today, for this and other reasons).

## Worth reusing

`git show legacy-final-2026-12:lib/native/bytes_level/bytes_level_branchless.hthr`, `bytes_level_cmov.hthr`,
`bytes_level_prefetch.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/bytes-level-branchless-select.md`.

## Log

- 2026-12-25: The lexer's `run` (lib/heather/syntax/machine.hthr) has two choices with one test, `count + (if next <= 66 { 1 } else { 0 })` and `if next <= 66 { at } else { from }`. With `if` they become one test and one jump, and the loop takes 15.5 cycles a byte. With `Bool::select` in both it takes 10.6: words end in two of five rounds, and nothing says where. A third example for a mark on the test, or for doing both when each arm is one operation.
