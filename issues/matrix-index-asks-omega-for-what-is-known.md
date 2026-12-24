---
title: `A[i, j]` asks `omega` although a hypothesis says it, and theorems then fit only sizes that are variables
status: closed
labels: [elaboration,matrices]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`xs[i]` takes a hypothesis `i < len(xs)` before it asks `omega`. `A[i, j]` doesn't: its bound is `i < m ∧ j < n`, no hypothesis says both, and so `omega` proves it each time.
Its proof is another term for `j < Succ(n)` than for `j < n`, so a theorem about all sizes doesn't fit a matrix with `Succ(n)`, 3 or `n + p` columns:

```heather
import std::core;
import std::num;

struct Table(m, n: ℕ) {
    entry: ℕ → ℕ → ℕ
}

fn Table::at({ m, n: ℕ }, T: Table(m, n), i, j: ℕ, row: ∥i < m∥, column: ∥j < n∥) → ℕ { T.entry(i, j) }

instance<m: ℕ, n: ℕ> Operator::Index<Table(m, n), Pair<ℕ, ℕ>, ℕ> {
    within := λ T at => at.fst < m ∧ at.snd < n,
    get := λ T at inside => T.at(at.fst, at.snd, Squash::mk(inside.left), Squash::mk(inside.right))
}

theorem at_is({ m, n: ℕ }, { T: Table(m, n) }, { i, j: ℕ }, { row: i < m }, { column: j < n }): T[i, j] = T.entry(i, j) { Refl() }

theorem any_size({ m, n: ℕ }, T: Table(m, n), i, j: ℕ, row: i < m, column: j < n): T[i, j] = T.entry(i, j) { at_is }

theorem three_columns({ m: ℕ }, T: Table(m, 3), i, j: ℕ, row: i < m, column: j < 3): T[i, j] = T.entry(i, j) { at_is }

theorem one_more({ m, n: ℕ }, T: Table(m, Succ(n)), i, j: ℕ, row: i < m, column: j < Succ(n)): T[i, j] = T.entry(i, j) { at_is }
```

`any_size` checks. For the last two:

> error: unsolved implicit

The proofs of `at_is` contain `?column` somewhere inside of what `omega` built. The proofs in the goal are built in another way, so nothing says what `?column` is. In larger cases a hole is even
filled wrongly, and then the kernel refuses the declaration ("type mismatch" at the theorem's name), or the elaborator stops with "blocked conversion".

This stops [matrices as one block](../docs/library/matrices-design.md): `solve` takes one column away at a time, so its matrices all have `Succ(n)` columns.

## What repairs it

Each half of the bound is proved for itself, by the same function. Then the proofs are `row` and `column`, and the terms are much shorter too. In `inside` of `crates/elab-v2-arena/src/operators.rs`:

```rust
let mut bound = self.a.zonk(bound)?;
// A place in a matrix is two numbers. Each half has its own proof.
if matches!(self.ast[i].kind, X::Tuple(_)) { bound = self.a.plain(self.module, bound, d)?; }
if let Some((_, [p, q])) = self.both_parts(bound, d)? {
    let left = self.inside(p, i, d)?;
    let right = self.inside(q, i, d)?;
    return Ok(self.known_call("std::core::logic", "And::mk", &[(left, p), (right, q)])?.0)
}
```

and `both_parts` in `tactics.rs` becomes `pub(super)`. I tried it in a scratch build: the example checks, and so do all matrices of `lib/std/linear` in their new form.

## Done when

The example checks, and an entry outside of a matrix still says which of the two bounds is wrong.

## Log

- 2026-12-24: Done, with the repair above. The example is in `crates/k1-cli/tests/matrices.hthr`.
- 2026-12-24: Three more things belong to it:
  - `A[i, j]` was stored as an entry at `(i, j).fst` and `(i, j).snd`, and each `rw` and each check computed the pair away again. Now `plain` does it once, where `A[i, j]` is written, and the term is
    `Matrix::entry(A, i, j, row, column)`. No proof changed. `lib/std/linear/determinant.hthr` takes 27 million steps of the elaborator then, and 35 million without.
  - Goals show that term as `A[i, j]`. If the proofs are in bars, it doesn't matter which they are. If not, `A[i, j]` is only shown for those that it would find, the oldest hypothesis for each half.
  - A hypothesis that says the whole condition, as for two words with `i < m ∧ j < n ∧ m * n < 2 ^ w`, comes before the halves.
