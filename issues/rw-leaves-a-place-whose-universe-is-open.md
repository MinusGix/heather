---
title: `rw` leaves a place unchanged if its universe isn't known yet
status: open
labels: [tactics,rw]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

[[rw-misses-a-list-under-less-than]] has an example that still fails after `rw` learned to change every place:

```heather
import std::data::list::list;
theorem t(f: ℕ → ℕ → ℕ, x: ℕ, xs: List<ℕ>, a, c: ℕ, s: foldl([x, ..xs], f, a) = foldl(xs, f, a), h: foldl(xs, f, a) = c ∨ foldl(xs, f, a) < c):
    foldl([x, ..xs], f, a) = c ∨ foldl([x, ..xs], f, a) < c
{ rw(s); h }
// expected: foldl(xs, f, a) == c ∨ foldl(Cons(x, xs), f, a) < c
```

`foldl` takes the universe of its result, and each `foldl` in the statement has one of its own. They are only solved at the end of the statement, and `rw` compares terms before that.
Two terms that differ in an open universe count as "undecided", and such a place stays as it was, without a word. The comparison is `alike` in `crates/elab-v2-arena/src/solve.rs`.

Two ways out: solve the universes of the statement before the proof starts, or let `rw` make them equal, as the ordinary comparison of two types does.
The first is better if nothing in a proof can still change what the statement says.

## Done when

The example checks, and `rw` says so if it leaves a place that would be equal.

## Log

- 2026-12-24: `by rw(…)` fails with another message where a universe is open: [[by-rw-refuses-an-open-universe]].
