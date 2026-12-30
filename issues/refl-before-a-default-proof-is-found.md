---
title: `Refl()` is refused if a proof in the statement is still to be found and the function has `decreases`
status: closed
labels: [elaboration,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-30
---

```heather
import std::core;
import std::num;
import std::tactic::ground;

fn halvings(n: ℕ) → ℕ decreases n { if n < 2 { 0 } else { halvings(n - 2) + 1 } }

fn positive(n: ℕ, pos: same(n, 0) = false := by ground) → ℕ { n }

theorem named: halvings(positive(5, Refl())) = 2 { Refl() }

theorem found: halvings(positive(5)) = 2 { Refl() }

theorem simple: positive(5) + 1 = 6 { Refl() }
```

`named` and `simple` check. `found` is refused:

> error: `Refl()` proves an equality only when both sides compute to the same value  
> goal: halvings(positive(5, ?0)) == 2

The proof that `by ground` has to find is still `?0` when `Refl()` is read. An ordinary function computes past it, since the proof isn't used. A function with `decreases` doesn't.

Matrices written into an expression meet this: `((Matrix::of([[1, 1], [1, 0]]): Matrix<ℕ, 2, 2>).fast_pow(100)).rows = …`, because `Matrix::of` finds the proof that its rows are equally long.

**Workaround**: give the matrix a name, `fn F → Matrix<ℕ, 2, 2> { … }`.

**Done when** `found` checks. Either the proofs of a statement are found before its proof is read, or `Refl()` waits for them.

## Log

- 2026-12-24: Matrices don't meet this any more: `[[1, 1], [1, 0]]` as a `Matrix<ℕ, 2, 2>` has its size checked where it stands.

## What was done

- Top-level statements already fill default proofs via `fill_statement`, and `Elab::check_inner` (`Refl()` arm in `crates/elab-v2-arena/src/lib.rs`) now runs `with_filled(&[x, y], ...)` when `self.unfilled` is non-empty so local `Refl()` goals (`have h := Refl()`) also solve default proof arguments before comparing endpoints.
- Simplified `Matrix::example_product` and `Matrix::example_three_steps` in `lib/std/linear/matrix.hthr` back to `Refl()`, and added top-level + local regression tests in `crates/k1-cli/tests/equality.rs`.

