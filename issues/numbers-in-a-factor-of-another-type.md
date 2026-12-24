---
title: In `A * [1 / 2, 1]`, the list is taken for a matrix and its numbers for natural numbers
status: open
labels: [elaboration,ergonomics,operators]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;
import std::number::fractions;

fn weather → Matrix<Rat, 2, 2> { [[9 / 10, 1 / 2], [1 / 10, 1 / 2]] }

theorem in_the_long_run: weather * [5 / 6, 1 / 6] ≈ [5 / 6, 1 / 6] { ?goal }
```

> error: type mismatch  
> expected: [Rat; 2]  
> found: Nat

`*` finds the product of two matrices first and asks for a list of rows. With `+`, whose two sides have one type, the same vector on the right is read as it should be. `[1, 2] * A` has the same trouble the other way round.

`*` for two types infers its right side alone ([two_types.rs](../crates/elab-v2-arena/src/two_types.rs), `factors`). For a literal, each function for `*` that fits the left side can be tried: `Matrix::mul` asks for rows
of the type `[Rat; ?p]`, and `Matrix::apply` for numbers. How deep the brackets go tells which one is meant.

**Workaround**: `([5 / 6, 1 / 6]: Vector<Rat, 2>)`, or a name for the vector.

**Done when** the example prints its goal, and `weather * [[1, 0], [0, 1]]` is still a product of two matrices.

This is the second half of Minus's remark in [[collection-literal-spread]].
