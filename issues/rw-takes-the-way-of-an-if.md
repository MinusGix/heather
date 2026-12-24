---
title: rw(h) should pick the way of an `if` whose test h decides
status: open
labels: [tactics,rw,ergonomics]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

In a proof, one often knows how the test of an `if` comes out. `rw(h)` with `h: b = true` puts it in, when the test is a `Bool`. When the test is a claim, one has to know the name of a lemma:

```heather
import std::core::condition;

theorem t(i, j: ℕ, a: ℕ, apart: ¬(i = j)): (if i = j { a } else { 0 }) = 0 { rw(Condition::skipped(apart)); Refl() }
```

`rw(apart)` says "rw takes proofs of `=` and `≈`, and this proves `¬(i == j)`". But it is clear what is meant: an `if` whose test is `i = j` is there, and it takes its second way.

And for `if i = i`, `rw(Condition::taken(Refl(i)))` is a lot of words for "of course". `by simp` doesn't see it either.

`lib/std/linear/matrix.hthr` has it four times, for the entries of the identity matrix.

## Proposal

- `rw(h)` with `h: P`, where `P` isn't an equation that occurs, takes the first way of each `if P`, and with `h: ¬P` the second. Where the equation `i = j` could be both, a rewrite of `i` or
  the test of an `if`, the rewrite stays what it is.
- `rw` and `simp` take the way of an `if` whose test `Refl()` proves.

## Done when

`t` is proved by `rw(apart); Refl()`, and `(if i = i { a } else { 0 }) = a` by `simp`.

## Log

- 2026-12-24: The determinant ([5-determinant.hthr](../docs/library/matrices/5-determinant.hthr)) has 22 uses of `Condition::taken` and `Condition::skipped`. 16 of its theorems, such as `insert_at` and `insert_other`, say nothing but which way one `if` goes, so that a proof can rewrite with it. With `rw(Matrix::insert, other)` they would go. After `if low: i < p { … }`, the ways of an `if i < p` in the goal are taken already, and that is the comfort one wants everywhere.
