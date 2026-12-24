---
title: In `A * Vector::of([1 / 2, 1])`, the numbers are read as natural numbers, whatever `A` is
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

fn weather → Matrix<2, 2, Rat> { Matrix::of([[9 / 10, 1 / 2], [1 / 10, 1 / 2]]) }

theorem in_the_long_run: weather * Vector::of([5 / 6, 1 / 6]) ≈ Vector::of([5 / 6, 1 / 6]) { ?goal }
```

> error: type mismatch  
> expected: Matrix(2, ?9, Rat)  
> found: Vector::<len([5 / 6, 1 / 6]), Nat>

The numbers of the vector are read as natural numbers, before anybody looks at `weather`. With `-1` in it, the message is that `-` has no meaning on `Nat`.
With `+`, whose two sides have one type, the same vector on the right is read as fractions.

`*` for two types infers its right side alone ([two_types.rs](../crates/elab-v2-arena/src/two_types.rs), `factors`). If one function is left after the left side is known, here `Matrix::mul` with `m = n = 2`
and `K = Rat`, the right side can be checked against `Matrix<2, ?p, Rat>`, and the numbers are fractions. The other way round, with the literal on the left, the right side has to go first.

**Workaround**: `(Vector::of([5 / 6, 1 / 6]): Vector<2, Rat>)`, or a name for the vector.

**Done when** the example prints its goal.
