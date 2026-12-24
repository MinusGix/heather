---
title: A goal shows `Vector::of([1, 2], Refl())` where one wrote `[1, 2]`
status: closed
labels: [frontend,diagnostics,collections]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;

theorem same_row(x: Vector<ℕ, 2>): x = [1, 2] { ?goal }

theorem same_table(A: Matrix<ℕ, 2, 1>): A = [[1], [2]] { ?goal }
```

> goal: x == Vector::of([1, 2], Refl())  
> goal: A == Matrix::of([Array::of([1], Refl(1)), Array::of([2], Refl())], Refl(2))

A set shows `FinSet::of([1, 2])` in the same way. The proof that the numbers are as many as they should be says nothing, and a table of `Array::of` is hard to read.

The printer can look at an application whose function is the `from_list` of an instance of `Operator::FromList`, and show the list alone if the type is known at that place, as it does for numbers:
beside `=` or `≈`, as an argument, and as the whole of a `let`. Where nothing says the type, `([1, 2]: Vector<ℕ, 2>)`.

**Done when** both goals show what one wrote, and the text can be read back.

## Log

- 2026-12-24: **Done**, for every type with an instance of `Operator::FromList`: the goals are `x == [1, 2]` and `A == [[1], [2]]`. Where nothing says the type, `A * ([[1, 2], [3, 4]]: Matrix<Nat>(2, 2))`.
  A list that isn't written out, as in `FinSet::of(xs)` or `[0, ..xs]`, still shows the function. The tests are in `crates/k1-cli/tests/sets.rs`. That numbers in `Int` and `Rat` show as `OfNat(1)` and `rone` is [[goals-at-rat-print-the-names-inside]].
