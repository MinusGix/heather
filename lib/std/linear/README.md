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
| [solve.hthr](solve.hthr) | `solve(A, b)` finds `x` with `A.mul(x) ≈ b`, or proves that there is none. An example with two unknowns and fractions is at the end |
| [inverse.hthr](inverse.hthr) | `A.inverse`, or a proof that there is none, and that a right inverse is a left inverse |
| [unknowns.hthr](unknowns.hthr) | With more unknowns than equations, `A.mul(x) ≈ 0` has an answer apart from 0. So a matrix with an inverse is a square |
| [rows.hthr](rows.hthr) | `Rows<m, n, K>`, a matrix in memory, for programs. `R.matrix` is the matrix that it means. `import std::linear::rows;` |

`matmul_32` in [bench/programs/matmul](../../../bench/programs/matmul/matmul.hthr) is a program on `Rows` with the theorem that it computes the product.

- Write `A ≈ B`, not `A = B`. It says that all entries are the same.
- `Matrix::of([[1, 2], [3, 4]])` and `Vector::of([5, 6])` write down numbers.
- `x[i]` asks for a position inside, and a sum over `i < n` knows that it is. `A.at(i, j)` asks too, but leaves its proofs in the term, so in a
  sum write `A.entry(i, k)`. `A[i, j]` will replace both ([issue](../../../issues/matrix-symbols.md)).
- `rw(h)` with `h: A ≈ B` goes through products, transposes and `dot`, and `rw(Matrix::mul_assoc)` finds its place. For a function of your own, prove
  `f_congr` and write `register rw f_congr;`.
- For square matrices, `A * B` and `A ^ k` work too. In all other cases the product is `A.mul(B)`, until `*` can stand for it
  ([issue](../../../issues/matrix-symbols.md)).
- `(solve(A, b)).is(x) = true` is proved by `Refl()` for matrices that are written down, and `A ≈ B` by
  `Matrix::by_test(K := Rat, Refl())` ([issue](../../../issues/goal-at-a-concrete-type-does-not-say-the-type.md)). For numbers mod 7, `solve` needs
  `inst fn seven → DecidableField<Mod(7)> { Mod::decidable_field(prime) }`.
- To prove `A ≈ B`, start with `λ i j row column =>`, and use the theorems about sums: `K.sum_congr`, `K.sum_swap`, `K.mul_sum`,
  `K.sum_mul`, `K.sum_add` and `K.sum_single`. `rw(Matrix::at)` opens the entries where a step has to see an `if`.

[The design](../../../docs/library/matrices-design.md) says why a matrix is a function, how programs keep one, and what comes next.
