# Linear algebra

`import std::linear;` brings all of it.

```heather
import std::linear;

theorem four_at_once<K: Semiring>({ m, n, p, q, r: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, C: Matrix<p, q, K>, D: Matrix<q, r, K>):
    ((A.mul(B)).mul(C)).mul(D) ≈ (A.mul(B)).mul(C.mul(D))
{
    Matrix::mul_assoc(_, _, _)
}
```

| File | What is there |
| --- | --- |
| [matrix.hthr](matrix.hthr) | `Matrix<m, n, K>` and `Vector<n, K>`, `mul`, `transpose`, `dot`, and that the matrices of size `n × n` are a semiring |
| [paths.hthr](paths.hthr) | The powers of a matrix count the ways through a graph |
| [rows.hthr](rows.hthr) | `Rows<m, n, K>`, a matrix in memory, for programs. `R.matrix` is the matrix that it means |

`matmul_32` in [bench/programs/matmul](../../../bench/programs/matmul/matmul.hthr) is a program on `Rows` with the theorem that it computes the product.


- Write `A ≈ B`, not `A = B`. It says that all entries are the same.
- `A.at(i, j)` and `x[i]` ask for a position inside. In a sum, write `A.entry(i, k)`: there, nothing knows yet that `k < n`
  ([issue](../../../issues/sum-body-knows-its-range.md)).
- For square matrices, `A * B` and `A ^ k` work too. In all other cases the product is `A.mul(B)`, until `*` can stand for it
  ([issue](../../../issues/matrix-symbols.md)).
- To prove `A ≈ B`, start with `λ i j row column =>`, and use the theorems about sums: `K.sum_congr`, `K.sum_swap`, `K.mul_sum`,
  `K.sum_mul`, `K.sum_add` and `K.sum_single`. `rw(Matrix::at)` opens the entries where a step has to see an `if`.

[The design](../../../docs/library/matrices-design.md) says why a matrix is a function, how programs keep one, and what comes next.
