---
title: A loop with two tests and six arms that write uses up its fuel, and one word helps
status: open
labels: [elaborator,termination,performance]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A small machine that stops after a number of steps:

```heather
import std::word;
import std::data::list::buffer;

fn run(code: List<u32>, r: Buffer(u64, 256), n, steps: u64, fits: n.toNat() <= len(code)) → Buffer(u64, 256) {
    let mut r = r;
    let mut at: u64 = 0;
    let mut left = steps;
    while at < n && 0 < left {
        let i = code[at];
        let what: u8 = i.resize(8);
        let a: u8 = (i >> 8).resize(8);
        let b: u8 = (i >> 16).resize(8);
        at := at + 1;
        left := left - 1;
        if what == 0 { r[a] := r[a] + r[b]; }
        else if what == 1 { r[a] := r[a] + r[b]; }
        else if what == 2 { r[a] := r[a] + r[b]; }
        else if what == 3 { r[a] := r[a] + r[b]; }
        else if what == 4 { r[a] := r[a] + r[b]; }
        else if what == 5 { r[a] := r[a] + r[b]; }
        else if what == 6 { if r[a] < r[b] { at := i.resize(64); } }
    }
    r
}
```

> error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps

| Arms that write | without `decreases` | with `decreases left.toNat()` |
| --- | --: | --: |
| 4 | 3.8 s | |
| 5 | 4.8 s | |
| 6, as above | fails after 30 s | 3.6 s |
| 7 | fails after 39 s | |

So the body is fine, and the time goes into finding what goes down. `at < n` comes first in the test, so `n - at` is tried first. It can't work, since the last arm sets `at` to anything. `left` goes down by one before the
first `if`. The message doesn't lead there: it says to split the declaration.

## What should happen

- **The easiest guess first**: a word of the test that goes down by a constant, on every way and before any `if`.
- **A guess gets a part of the fuel**, so that a wrong one doesn't use up what the next one needs.
- If all fail for lack of fuel, the message says "nothing shows quickly that this loop ends" and names `decreases`.

## Done when

`run` checks as fast without its `decreases` as with it, and [interpreter](../bench/programs/interpreter/interpreter.hthr) doesn't need its own.
