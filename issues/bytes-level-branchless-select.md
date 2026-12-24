---
title: Compute a choice without a jump when the jump is hard to predict
status: open
labels: [native, ownership, bytes-level, perf, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer, nc-way-down]
created: 2026-12-13
updated: 2026-12-24
---

In a search, the next step depends on a comparison that nobody can predict. A jump there is guessed wrong half of the time, and each
wrong guess costs 13 to 17 cycles. The code should compute the answer without a jump:

```
fn step(i, v, x: u64) → u64 { (i << 1) + (if v < x { 1 } else { 0 }) }
fn step_native → Native(step) { by read }
```

This compiles today, but `if` always becomes a branch. The compiler has an operation `select` (`Op::select`, in `lib/native/op.hthr`),
and the way down can turn it into `cmov`. Nothing in a source function leads there.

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
