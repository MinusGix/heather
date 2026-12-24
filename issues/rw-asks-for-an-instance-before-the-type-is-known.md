---
title: `rw` asks for the instance of `Setoid` before it knows the type, so two files can't both give one
status: open
labels: [rewriting,classes]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`rw(h)` with a theorem about matrices of any size works only if every instance of `Setoid` for matrices is from one file.

`std::linear::matrix` says when two matrices are the same, and that square ones are a `Semiring`, which has a `≈` too. For square matrices both are the same by computing. With the semiring in a file
of its own, `square.hthr`, this failed:

```heather
theorem Matrix::identity_apply<K: Semiring>({ n: ℕ }, x: Vector<K, n>): … {
    have same: (Matrix::identity<K, n> * x).column() ≈ x.column() := by rw(Matrix::apply_column, Matrix::identity_mul);
```

> error: two instances fit here, one from `std::linear::matrix` and `Semiring::Setoid` from `std::algebra::ring::classes`, because nothing says yet which type is meant in `Setoid::<Matrix::<?25>(?27, 1)>`. Write the type

`rw` asks for the instance while the sizes of `Matrix::apply_column` are still open. A moment later they are known, and only one instance fits. Giving the arguments of the theorem doesn't help for
`Matrix::identity_mul`, and there is no place to "write the type".

So [the semiring is in the same file](../lib/std/linear/matrix.hthr), which `come_together` in `crates/elab-v2-arena/src/instance.rs` accepts. But then nobody can add a class with a `≈` for some matrices in
another file without breaking every `rw` on matrices there.

**Done when** `rw` takes the instance of the place that it found, or asks for it after it knows where to rewrite.
