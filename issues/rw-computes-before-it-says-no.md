---
title: rw computes far before it says that a place doesn't fit
status: closed
labels: [tactics,performance]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`rw(rule)` looks for the first place that fits. A place that doesn't fit can cost ten times as much as the whole rest of the proof:

```heather
import std::data::vec::build;
import std::num;

fn double({ n: ℕ }, x: [ℕ; n]) → [ℕ; n] { Array::build(λ i low => x[i] + x[i]) }

fn next({ n: ℕ }, x: [ℕ; n]) → [ℕ; n] { Array::build(λ i low => x[i] + 1) }

theorem next_at({ n: ℕ }, { x: [ℕ; n] }, { i: ℕ }, { low: i < n }): (next(x))[i] = x[i] + 1 { Array::build_at }

theorem alone(n: ℕ, x: [ℕ; n], i, k: ℕ, low: i < n): k + (next(x))[i] = k + (x[i] + 1) { rw(next_at); Refl() }

theorem other_first(n: ℕ, x: [ℕ; n], i: ℕ, low: i < n): (double(x))[i] + (next(x))[i] = (double(x))[i] + (x[i] + 1) { rw(next_at); Refl() }
```

`alone` takes about 3,000 steps of the elaborator, and `other_first` 25,000. The rule asks for `(next(?x))[?i]`, and the first place is `(double(x))[i]`. Both are `Array::at`, so the arguments are compared: `next(?x)`
with `double(x)`. Those are two different functions, so both are opened, down to `List::build` and the functions in it, before the answer is no. `double(double(double(x)))` costs no more than `double(x)`.

## Where it counts

In linear algebra nearly every rule is about an entry: `(A * B)[i, j]`, `(x + y)[i]`, `(A.take_row(p, …))[i, j]`, and nearly every goal has several entries of other matrices. Since a matrix is one block
([the design](../docs/library/matrices-design.md#one-type-kept-as-it-is-in-memory)) and `[i, j]` no longer computes, each entry is one more `rw`. Compared with the matrix that was a function:

| | Elaborator steps before | after | Thrown away in places that don't fit |
| --- | --- | --- | --- |
| `Solved::first_from`, one step of elimination | 0.44 million | 3.0 million | 69 % |
| the determinant, whole file | 6.0 million | 34 million | 40 to 63 % in the three largest proofs |

The proofs are as long as before, and the kernel isn't the reason.

## What could help

- For the *search*, compare the arguments without opening functions with different names. `next(?x)` against `double(x)` is then no at once. A place that fits only after opening is what `rw` rarely means. If
  nothing fits, a second round can open them, so nothing is lost but time in a case that is an error today or slow.
- Or a first look at the names: of the rule `(next(?x))[?i]`, `next` is the first name that isn't a variable, and a place without `next` in that position is left for the second round.

Done when `other_first` takes no more than twice the steps of `alone`.

## Done (2026-12-24)

`rw` takes the first place that is *written* like the rule (`written_alike` in `crates/elab-v2-arena/src/tactics/step.rs`). It compares names, and neither types nor instances nor proofs in bars. Only if none of
those fits, it opens functions in the others, as before. Two things came with it:

- A place that didn't fit isn't tried again. `rw` looks at the goal in up to four forms, and twice at each.
- `rw(next_at)` "found" `(next(?x))[?i]` at any `x[i]`, and the goal became `?6[?7] + 1 = 0`. Now it says that `rw` found no `next(_)[_]`. What the place doesn't answer may stay open only if the goal has a hole there itself.

`other_first` takes 1.5 times the steps of `alone`, and it was 8 times. Each further place costs 2,000 steps instead of 28,000, and in the program "rw past other places" of `crates/k1-bench` 1,700 instead of more than 100,000.

| Steps of the elaborator | Before | After |
| --- | --- | --- |
| `std::linear::determinant` | 28.6 million | 16.6 million |
| `std::linear::solve` | 7.9 million | 3.1 million |
| `std::linear::inverse` | 5.0 million | 3.6 million |
| `Solved::first_from` | 4.6 million | 0.55 million |
| all of `lib/std` and `lib/native` | 1,639 million | 1,619 million |

No proof in the library had to change.

## Together with `rw` along `↔` (2026-12-25)

A rule that fits nothing outside of the binders is read again below each one ([[rewrite-every-instance]]). There too, the place that is written like the rule comes first. What didn't fit outside isn't remembered below a binder,
since the same term is about another variable there. And below a binder the rule is read once for the whole body, not again for each part of it. With 32 parts beside the place, that is 0.64 million steps instead of 8.6 ("rw below a
binder" in `crates/k1-bench`).
