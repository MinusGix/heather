---
title: That a loop ends isn't found through three nested ifs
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

A decoder for LZ4 with everything in one loop gets lost in the same place: "nothing shows that this loop ends: fuel", after 75 s. With `decreases n.toNat() - i.toNat()` it is "while decrease proof failed: fuel", after as long.
[The one in the race](../bench/programs/lz4/lz4.hthr) has a function for one part, and a test `i < next.i` in the loop, which the program doesn't need.

## What should happen

**One goal for each way through the body**, and not one goal with all `if`s in it. On each way, all tests on it are known, and `i` has one value.

## Done when

`skip` checks, and LZ4 checks in one loop within a few seconds. For LZ4, put `part` of the race's program into the loop.

A loop with two tests and many arms fails for another reason: [[loop-with-two-tests-and-many-arms]].
