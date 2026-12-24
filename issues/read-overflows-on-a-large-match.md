---
title: `heather build` overflows its stack for a precondition with a `match` on a large number
status: open
labels: [elaborator,native,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`heather build` ends with a stack overflow, for a precondition with a `match` on a large number:

```heather
import std::word;

fn too_large(limit, n: ℕ) → ℕ {
    match limit {
        0 => Succ(n),
        _ + 1 => limit,
    }
}

fn size(xs: List<u32>, fits: len(xs) < too_large(2 ^ 32, len(xs))) → u64 { BitVec::ofNat(len(xs)) }
```

```
$ heather build size.hthr --export size --obj size.o
thread '<unknown>' (13871) has overflowed its stack
fatal runtime error: stack overflow, aborting
```

With `2 ^ 16` it works, and with `len(xs) < 2 ^ 64` written out it says that the precondition isn't tested, and why.

## Cause

Not looked for in the code. The number seems to be counted down one by one when `read` looks for a test. The first version of `Fits<u64>(n)` was written like this. Now each kind of number gives its bound itself, so nothing in the library does it.

## Done when

`size` builds, or the message says what can't be read.
