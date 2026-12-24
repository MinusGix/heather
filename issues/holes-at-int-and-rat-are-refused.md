---
title: `Matrix::mul_assoc(_, _, _)` is a "type mismatch" for matrices of integers and of fractions
status: open
labels: [elaboration,classes,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;

theorem natural(A, B, C: Matrix<ℕ, 2, 2>): A * B * C ≈ A * (B * C) { Matrix::mul_assoc(_, _, _) }

theorem integers(A, B, C: Matrix<Int, 2, 2>): A * B * C ≈ A * (B * C) { Matrix::mul_assoc(_, _, _) }

theorem fractions(A: Matrix<Rat, 2, 2>): A ≈ A { (Matrix::setoid).refl(_) }
```

`natural` checks. The other two are refused at the whole theorem, with "type mismatch" and nothing else. With `Matrix::mul_assoc(A, B, C)` and `(Matrix::setoid).refl(A)` they check, and for a variable `K: Semiring` the `_` work too.

The difference: ℕ is a semiring by an instance of its own. `Int` is one because it is an ordered ring, and `Rat` because it is an ordered field. So with `_`, the matrices and the semiring have to be found from
`Matrix::Same(?K.same, …)` against `Matrix::Same(rSame, …)`. I think that a part of the instance is made up from its field `same` there, in place of a search for `Semiring<Rat>`, and that the kernel refuses the result.

In a `calc`, the next step suffers: after `:= Matrix::mul_assoc(_, _, _)`, a `by rw(h)` says that no theorem respects `≈`.

**Done when** all three check. If one can't, the message should say which `_` is open.
