---
title: '`read` counts up to a number one by one if it isn\'t written out'
status: open
labels: [elaborator,native,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`by read` compares with `2 ^ 64` at once. If the number comes out of a function, it runs out of steps:

```heather
import std::word;
import native::native;
import native::forms;

fn most(n: ℕ) → ℕ { 2 ^ 64 }

fn short(xs: List<u32>) → Bool { leb(Succ(len(xs)), 2 ^ 64) }
fn short::native → Native(short) { by read }                       // reads

fn shorter(xs: List<u32>) → Bool { leb(Succ(len(xs)), most(len(xs))) }
fn shorter::native → Native(shorter) { by read }                   // elaboration exceeded its limit (fuel)
```

`Form::list_fits` ([forms.hthr](../lib/native/forms.hthr)) needs `leb(2 ^ 64, n) == true`, and `n` is `most(len(xs))` here. It seems that `leb` goes through both numbers, since the second one is no literal before `most` is opened. A constant would be enough to say no.

With a `match` it is worse. `heather build --export low` gives up after 84 seconds here, and with `2 ^ 32` it was still busy after three minutes:

```heather
fn too_large(limit, n: ℕ) → ℕ {
    match limit {
        0 => Succ(n),
        _ + 1 => limit,
    }
}

fn low(x: u64, fits: x.toNat() < too_large(2 ^ 16, x.toNat())) → u64 { x }
```

Before `Form::list_fits`, on 24 December, `len(xs) < too_large(2 ^ 32, len(xs))` ended in a stack overflow.

## Where it hurts

The first two versions of `Fits<u64>(n)` ([[fits-in-a-word]]) were like this, and `checksum` didn't compile with them. Now each kind of number states the claim itself, as `n < 2 ^ 64`, so nothing in the library does it.

## Done when

`shorter` reads, and `low` builds or is refused at once.
