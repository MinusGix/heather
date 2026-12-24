---
title: A loop takes every parameter of its function if a hypothesis has a type argument
status: open
labels: [elaborator,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A loop is a definition of its own, `f::loop`, and takes from `f` the parameters that it uses. If a hypothesis that it uses has a type argument, it takes all of them:

```heather
import std::word;

fn Under(n: ℕ) → Sort { n < 2 ^ 64 }

fn plain(n, m: ℕ, some: 0 < n, fits: Under(m)) → u64 { let mut i: u64 = 0; while i.toNat() < m { i := i + 1; } i }
fn typed(n, m: ℕ, some: 0 < n, fits: Fits<u64>(m)) → u64 { let mut i: u64 = 0; while i.toNat() < m { i := i + 1; } i }
```

```
plain::loop: (m: ℕ) → Under(m) → Loop<u64, u64>
typed::loop: (n: ℕ) → (m: ℕ) → 0 < n → Fits<u64>(m) → Loop<u64, u64>
```

Neither uses `n` or `0 < n`. `Fits<u64>(m)` is `m < 2 ^ 64` too.

## Cause

`record` in `crates/elab-v2-arena/src/loops.rs` takes every parameter if the loop has something in it that isn't settled yet (`let open = self.a.unsolved(term)? != 0`). The type argument of the hypothesis is settled later.

## Where it hurts

A proof writes out what a loop takes: `Loop::keeps(typed::loop(m, fits), …)`. So a new spelling of a hypothesis breaks proofs that have nothing to do with it. That is why `lib/std/data/lanes` still says `m < pow(2, 64)` instead of `Fits<u64>(m)` ([[fits-in-a-word]]).
The spelling pass would meet it in many places. Two loops that are compared with `Refl()` also have to have the same parameters, as in [levenshtein](../bench/programs/levenshtein/levenshtein.hthr).

## Done when

`typed::loop` takes `m` and `fits`.
