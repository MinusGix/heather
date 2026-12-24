---
title: Use the cheaper algorithm when a matrix is known to have a shape
status: open
labels: [design,mathematics,performance]
area: mathematics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24:

> certain matrices have much cheaper algorithms we can use, but we need a proof about that matrix; and auto inferring or making it Easy would be cool but is a whole design thing

For `A` of size `m × n` and `B` of size `n × p`, the product takes `m * n * p` multiplications. With a fact about `A` it takes less:

| Fact about `A` | `A * B` takes |
| --- | --- |
| diagonal: 0 wherever `i ≠ j` | `n * p` |
| a permutation: it only moves rows | none, it copies rows |
| upper triangular: 0 wherever `j < i` | about half, and `A * x = b` is solved in `n²` steps, not `n³` |
| `u * vᵀ`, for two vectors | `2 * n * p`, as `u * (vᵀ * B)` |
| most entries are 0 | the number of the others, times `p` |

## Three ways to know the fact

**A type of its own.** The type keeps only what is needed, and `*` finds the algorithm through the type:

```heather
struct Diagonal<K, n> { items: Vector<K, n> }

theorem Diagonal::mul_right(D: Diagonal<K, n>, B: Matrix<K, n, p>): (D * B).matrix ≈ D.matrix * B.matrix
```

`D * E` for two of them is a `Diagonal` again, so the fact goes on by itself. It is also the only way that saves memory.

**A proof about an ordinary matrix.** An instance search can put such proofs together, since they follow the operations:

```heather
theorem IsDiagonal::mul({ A, B: Matrix<K, n, n> }, a: A.is_diagonal, b: B.is_diagonal): (A * B).is_diagonal
```

**A test when the program runs.** Looking for a diagonal takes `n²` steps, and the product takes `n³`. So the test can pay off, and it gives the proof:

```heather
match Diagonal::find(A) {
    Some(D, same) => D * B,    // same: D.matrix ≈ A
    None => A * B,
}
```

The first is needed where memory counts. For everything else the next section is better.

## Rules that rewrite the source

**Agreed** (Minus, 2026-12-24: "Yep I like this").

Minus, 2026-12-24:

> some of that could possibly be smart rules if we can somehow rewrite at the high-level. So you can just write a matmul and it tries to find if there's a proof of it being Diagonal in context and rewrites it to the proven diagonal specific mul

```heather
rule theorem Matrix::mul_diagonal(A: Matrix<K, n, n>, B: Matrix<K, n, p>, d: A.is_diagonal): A * B = A.scale_rows(B)
```

One writes `A * B`. Before the compiler opens `*`, it looks for a proof of `A.is_diagonal`: first in the context, then by instances, as for the product of two diagonal matrices. If it finds one, it
takes `A.scale_rows(B)`. The rule is a theorem, so nothing new has to be trusted, and what the function returns stays the same.

`rule theorem` exists for operations on words, with conditions such as `popcount(c) == 1`. It refuses calls and loops, and it asks for conditions that a program could test. New would be:

- **The left side is a call of a named function,** and the rule is tried before that function is opened. Later there are only loops, and nobody can see that they were a product.
- **A condition is any proposition,** and its proof is found when compiling.
- **`A * B = …` with `=`.** A program can't replace a matrix by one that is only `≈` to it. As functions, two matrices with the same entries can't be proved equal, so this needs [one type kept as it is in memory](../docs/library/matrices-design.md#one-type-kept-as-it-is-in-memory).

**[The design](../docs/native/compiler-design.md#rules-on-whole-functions)** says who does what, with a sorted list and `contains` as the first example. A trial of the reader's part worked.

What can go wrong:

- **A rule doesn't fire, and nobody notices.** The proof was one function further out. So the compiler has to say which rules it used, and which it would have used with one more proof ([[optimizer-says-what-it-did]]). There is no
  special way to demand a rule: whoever has the proof and cares writes `A.scale_rows(B)`.
- **Two rules fit.** Then the costs decide, or an order that is written down.
- **The search gets slow.** It should look only for the conditions of rules whose left side is there.

`A * B * x` into `A * (B * x)` is such a rule without a condition. But which side is cheaper depends on the sizes, so it needs [the design of costs](../docs/library/cost-design.md), for sizes that are only known when it runs too.

For numbers that round, as floats do, `(A * B) * x` and `A * (B * x)` differ, and leaving out the zeros of a diagonal matrix is wrong if `x` is infinite. There the theorem can't be proved, so there is no such rule.

## Done when

A program that writes `A * B` and has a proof that `A` is diagonal compiles to the cheap product, and one can see that it did. The same for triangular matrices and permutations. A design says who
puts `A * B * x` in the better order.

It comes after [one type for a matrix](../docs/library/matrices-design.md#one-type-kept-as-it-is-in-memory) and after the product for any size and any `K`. See also [[linked-views]] and [[finite-linear-algebra]].
