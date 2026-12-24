---
title: That a loop ends isn't found through three nested ifs, and larger bodies run out of memory
status: open
labels: [elaborator,termination,omega,performance]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Each way through this loop moves `i` on, so `n - i` goes down:

```heather
import std::word;

fn skip(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs), small: n < 1000) → u64 {
    let mut i: u64 = 0;
    let mut sum: u64 = 0;
    while i < n {
        let x = xs[i];
        if x < 200 {
            if x < 199 {
                if x < 198 {
                    i := i + x.resize(64) + 1;
                } else { sum := sum + 3; i := n; }
            } else { sum := sum + 2; i := n; }
        } else { sum := sum + 1; i := n; }
    }
    sum
}
```

> error: nothing shows that this loop ends: counterexample to n.toNat() - (if xs[i] < 198 { { let _ = i + BitVec::resize(xs[i], 64) + 1; …

With two `if`s in place of three it checks. All decoders have loops of this kind: read something, test it, and go on or give up.

Two larger ones don't get as far as the message:

| Program | What happens | What helps |
| --- | --- | --- |
| [interpreter](../bench/programs/interpreter/interpreter.hthr) without its `decreases left.toNat()`. The test is `at < n && 0 < left`, and `left` goes down by one at the start of each round | 58 s, then "elaboration exceeded its limit (fuel)". Without two of its inner `if`s it needs more than 8 GiB | the `decreases`: 4 s. So the time goes into the first guess, `n - at`, which can't hold here |
| a decoder for LZ4 with everything in one loop, with or without `decreases` | more than 8 GiB after 23 s | [a function for one part](../bench/programs/lz4/lz4.hthr), and a test `i < next.i` in the loop |

## What should happen

- **One goal for each way through the body**, and not one with all `if`s in it. On each way, all tests on it are known.
- **Try the easiest guess first**: a word of the test that goes down by a constant before any `if`.
- **Give up early.** A guess that isn't found in a fraction of the steps shouldn't use up what the next one needs.

## Done when

`skip` checks, the interpreter checks without `decreases`, and LZ4 checks in one loop within a few seconds.
