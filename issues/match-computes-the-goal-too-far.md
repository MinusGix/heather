---
title: After `match k`, the goal `A ^ k ≈ B` is a statement about entries, though `if` leaves it as it is
status: closed
labels: [elaboration,tactics,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-30
---

```heather
import std::linear;

theorem by_match<K: Semiring>(A: Matrix<K, 2, 2>, k: ℕ): A ^ k ≈ A ^ k { match k { 0 => ?a, j + 1 => ?b } }

theorem by_if<K: Semiring>(A: Matrix<K, 2, 2>, k: ℕ): A ^ k ≈ A ^ k { if none: k = 0 { ?c } else { ?d } }
```

`?c` is `A ^ k ≈ A ^ k`. `?a` is `(n: Nat) -> (m: Nat) -> n < 2 -> m < 2 -> (A ^ 0).entry(n, m) ≈ (A ^ 0).entry(n, m)`. For a number `x: Rat`, `x ^ 0 ≈ x ^ 0` becomes `cross(x ^ 0, x ^ 0) == cross(x ^ 0, x ^ 0)`.

So `match` computes the goal further than it needs to put `0` in for `k`. Afterwards `rw(h)` says "rw can't change … in `(n: Nat) -> (m: Nat) -> …`: no theorem says that this respects `≈`", and `calc`
can't be used without saying the statement again. Every induction about matrices meets this.

**Workaround**: say the statement again, `have next: A ^ k * A * v ≈ v := { rw(…); … }; next`, as in `Matrix::pow_fixed` in [power.hthr](../lib/std/linear/power.hthr).

**Done when** `?a` is `A ^ 0 ≈ A ^ 0` and `?b` is `A ^ (j + 1) ≈ A ^ (j + 1)`.

## What was done

- `Elab::specialized_branch` in `crates/elab-v2-arena/src/nominal/index.rs` now reduces arm goals with `beta` and `plain_step` only, keeping named definitions and class relations (`≈`, `<=`) intact instead of calling `whnf`.
- `Elab::relation_ring` in `crates/elab-v2-arena/src/tactics/relation.rs` now unwraps named equation aliases (such as `DivModEquation`) via `whnf` when the outer head is not directly a ring relation.
- Simplified `Matrix::pow_fixed` in `lib/std/linear/power.hthr` and added regression tests for `Matrix` and `Rat` in `crates/k1-cli/tests/matches.rs`.

