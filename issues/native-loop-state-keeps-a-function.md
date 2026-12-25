---
title: A loop whose state holds a function that never changes is refused
status: open
labels: [k1,native,reader]
created: 2026-12-25
updated: 2026-12-25
area: heather-in-heather
---

A loop's state is one value. If a part of it has no place at run time, such as a function, the reader refuses the loop, though each round only hands that part on:

```heather
struct Count { fits: u8 → Bool, n: u64 }

fn count(xs: List<u8>) → u64 {
    let mut c := Count { fits: λ x => x = 7, n: 0 };
    for x in xs { if c.fits(x) { c.n := c.n + 1; } }
    c.n
}
```

> `read` can't make code for `v5.snd.fits(xs[v5.fst])`: this is matched on, but it is not there at run time (in `Pass::when_bit`, …, used by `count`)

The code needs no function here: `c.fits` is `λ x => x = 7` in every round, and the loop is one over a place and a number.

**Where it came up.** `Finds { search, text }` in `hgrep`, whose `search` stays the same through all blocks of the file. The library went around it: the search is a parameter of the type now. That is a fine design there, but nobody should have to choose it for the compiler.

**What it takes.** Each step of the loop gives the next state as a term, so the reader can see that a part of it is the old part. For such a part `k` and the rest `t` of the state, `g(t) := l.run((k, t))` solves the equation of a loop over `t` alone, whose step has the `k` of the start written in. `Loop::unique` in [loop.hthr](../lib/std/core/loop.hthr) says that it is that loop then, for all loops at once. The reader reads the smaller loop, with the start's `k` in place, where `fits(x)` is `x = 7`.

It is the same for a part that has a place but never changes: that is a value from before the loop, and needs no place in the state.

**Until then:** give the loop only what changes, with `let fits := …;` before it.

**Done when** `count` is read as it stands, and a state whose function does change is still refused, with the reason.
