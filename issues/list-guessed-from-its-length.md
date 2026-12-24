---
title: `Vector::of([1, 2]) ≈ Vector::of([2, 4])` is refused: the second list is guessed from the length of the first
status: open
labels: [elaboration,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;
import std::data::list::list;

theorem a: Vector::of([1, 2]) ≈ Vector::of([2, 4]) { ?goal }
```

> error: type mismatch

and it points at the `2` of the second list, without saying what was expected. With numbers that say their type, `[(2: ℕ), 4]`, it works. It also works with the same list on both sides.

`Vector::of(xs)` is a `Vector<K, len(xs)>`. The second side has to be a `Vector<ℕ, len([1, 2])>`. I think that `len(?xs)` and `len([1, 2])` are compared part by part before the second list is read, so `?xs` becomes `[1, 2]`,
and then `2` isn't `1`. But two lists of one length needn't be the same list. For a function that computes, such a guess has to wait until the argument is there.

The same for two matrices with one row, `Matrix::of([row]) ≈ Matrix::of([other])` with the lists written out, `=` in place of `≈`, and a function with two arguments of type `Matrix<ℕ, a, b>`. Everybody who tries matrices writes this in the first five minutes.

**Workaround**: say the type of one side, `(Vector::of([1, 2]): Vector<ℕ, 2>)`, or give the vectors names.

**Done when** the example prints its goal.
