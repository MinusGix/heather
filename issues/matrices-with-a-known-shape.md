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

The first is the base. The other two lead to it: from a proof or a test one gets a `Diagonal`, and the theorem says that the result is the same.

## The question behind it

Even without a fact, `A * B * x` is cheaper as `A * (B * x)`, and `Matrix::mul_assoc` is the proof. So one writes the mathematics, and something looks for a cheaper program with
the same meaning. Who does it?

- **a tactic** in the source, for example `by cheaper`: one sees what it chose, and it can use every theorem in the library;
- **the optimizer**: nobody has to ask for it. But it sees loops and words, and no longer that this was a matrix;
- **the types alone**: there is nothing to search, and nothing surprising. `A * B * x` stays as it was written.

To compare two programs it needs to know what each costs, for sizes that are only known when it runs. [The design of costs](../docs/library/cost-design.md) is about that.

For numbers that round, as floats do, `(A * B) * x` and `A * (B * x)` differ. A choice that needs a law of `K` has to ask for it. Leaving out the zeros of a
diagonal matrix needs a law too: `0 * x = 0` is false for floats, if `x` is infinite.

## Done when

`Diagonal`, `Triangular` and a permutation have their product with its theorem, `(D * E) * B` picks the cheap one without a word from whoever writes it, and a design says who
puts `A * B * x` in the better order.

It comes after the trial of [question 404](../docs/questions.md#404-how-library-code-is-written) and after the product for any size and any `K` in `lib/std/linear/rows.hthr`. See also [[linked-views]] and [[finite-linear-algebra]].
