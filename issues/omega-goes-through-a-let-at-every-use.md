---
title: omega takes twice as long with each let that is used twice
status: open
labels: [tactics,performance]
area: tactics
created: 2026-12-25
updated: 2026-12-25
---

`omega` goes through the value of a `let` once for each use of it. So a
computation in which each step uses the one before it twice takes twice as long with each step:

```
import std::word;

fn next(y: u64, low: y.toNat() < 101) → u64 { y + 1 }

fn f(x: u64) → u64 {
    let a0 = x;
    let a1 = a0 * a0 + x;
    let a2 = a1 * a1 + x;
    // … and so on, up to `a10`
    if small: a10 < 100 { next(a10, by omega) } else { 0 }
}
```

| steps | `heather check` |
|---|---|
| 10 | 0.4 s |
| 16 | 5 s |
| 20 | "tactic kernel: ran out of steps before deciding the goal", after 31 s |

Nothing in this proof is about how `a10` was computed: `a10 < 100` is all that it needs. The terms are shared in
memory, and only the walk (or a normal form on the way) isn't.

**Seen in a real program:** `part` in [lz4](../bench/programs/lz4/lz4.hthr) takes 16 seconds to check, and nearly all of
them are in its nine `by omega`. It has two results of `length` in it, and later values are made of both.

The reader had the same trouble in two places, and there it was a walk without a set of what it had seen
(`Search::candidates` in `crates/elab-v2-arena/src/instance.rs`).

## What should happen

The time grows with the number of different parts of the goal, as it does for `by read`
(`a_hypothesis_about_a_long_computation_is_read` in `crates/k1-cli/tests/native_read.rs`, with 40 steps).
A value that the goal only has under `toNat` could also be an unknown of its own from the start, and be opened only
if the goal doesn't follow without that.
