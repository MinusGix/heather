# Matrices

A design for `lib/std/linear`. The [first file](../../lib/std/linear/matrix.hthr) is there. What isn't in the library yet stands in four trials in
[matrices/](matrices), and all of it passes `check --deny-axioms`. **Checked** means that the library or a trial contains it, or, for something that is refused, that I
tried it. **Planned** means that nobody has. The trials go when the library has what they show. A [fifth one](matrices/5-after.hthr) is only about how the file reads,
and isn't checked yet ([why](surface-plan.md#minuss-reading-of-matrixhthr-2026-12-24)).

## What one writes

```heather
fn A → Matrix<2, 3, Int> { Matrix::of([[1, 2, 3], [4, 5, 6]]) }

fn B → Matrix<3, 2, Int> { Matrix::of([[1, 2], [3, 4], [5, 6]]) }

theorem example: (A * B).rows = [[22, 28], [49, 64]] { Refl() }

theorem mul_assoc<K: Semiring>({ m, n, p, q: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, C: Matrix<p, q, K>): (A * B) * C ≈ A * (B * C)

theorem transpose_mul<K: CommSemiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>): (A * B)ᵀ ≈ Bᵀ * Aᵀ

theorem dot_transpose<K: CommSemiring>({ m, n: ℕ }, A: Matrix<m, n, K>, x: Vector<n, K>, y: Vector<m, K>): dot(A * x, y) ≈ dot(x, Aᵀ * y)
```

All of this is checked, in the spelling of the trials: `A.mul(B)` and `A.transpose`. Since then it can be written as here
([what was missing](#what-is-missing-in-the-language)). `Matrix::of` takes both sizes from the rows. A row that is too short is an error there, and so is
`Matrix<2, 4, Int>` for `A`.

No statement and no proof here has a cast. `B` has `n` rows since `A` has `n` columns, and both say `n`.

## What a matrix is

There are two views, and a theorem that connects them.

```heather
// For proofs. Only entries with `i < m` and `j < n` count.
struct Matrix<m: ℕ, n: ℕ, K> { entry: ℕ → ℕ → K }

// For programs: row after row in one list.
struct Rows<m: ℕ, n: ℕ, K> { items: List<K>, full: len(items) = m * n }
```

Two matrices are the same, `A ≈ B`, when all entries inside are. A product is `∑ k < n, A[i, k] * B[k, j]`, as in a book.

A program with three loops works on `Rows` (`mul_into` in the [third trial](matrices/3-rows.hthr)), and this is its theorem, checked:

```heather
theorem Rows::mul_into_right(out, R, S): (Rows::mul_into(out, R, S)).matrix ≈ R.matrix * S.matrix
```

So whoever proves something writes `Matrix`, and never sees where a number is kept. Whoever writes a program takes `Rows`, and what it does is said with
`.matrix`. After that, every theorem about `*` holds for the program too.

**Why not one of them alone?** A function is computed again at each use. With `F = [[1, 1], [1, 0]]`, the
12th power runs out of steps as a function, and the 16th is no trouble if each product is kept as rows (checked). The other way round, a proof about `items[i * n + j]` has
to show each time that places are different. Only `Rows` does that, once, in `set_entry`.

**Why may `entry` be asked about places outside?** The alternative is a function that takes the proofs, `entry: (i, j: ℕ) → i < m → j < n → K`, or `Fin(m) → Fin(n) → K`. The
[second trial](matrices/2-proofs-inside.hthr) has the first of them:

| | a function of all numbers | with proofs inside |
| --- | --- | --- |
| Sums | the ones we have | a second `sum_below`, with all its theorems again: 53 lines |
| `A` next to `B`, and then `C` | split into cases, and each is `refl` | after the split, the proofs are part of the goal, and `rw` doesn't find the place any more |
| `A` with `n + m` rows in place of `m + n` | the same function | the proofs have to be changed |

What we lose is that nothing stops `A.entry(7, 9)`. That is what `A[i, j]` is for: it demands `i < m ∧ j < n`, and leaves the proof out of the term. One writes that,
and `entry` is only for definitions. `matrix.hthr` still has `A.at(i, j)` from before `A[i, j]` could be written. It demands the same, but the proofs stay in its term, so
inside of a sum it has to be `entry`: the terms of a sum are a function of `k` alone.

**This is open again.** Minus, 2026-12-24: "We should perhaps make so Matrix requires proofs you're in bound. I heavily dislike junk values, the proofs can be inferred in context 98% of the times". The three rows of the table are weaknesses of our tools, more than reasons.
A new trial is to do `mul_assoc`, `beside_assoc`, `solve` and the determinant with

- one kind of sum, which hands `k < n` to its terms ([[sum-body-knows-its-range]], the second kind of access there), and no second set of theorems,
- the proofs in bars, `entry: (i, j: ℕ) → ∥i < m∥ → ∥j < n∥ → K`. The kernel treats any two proofs of a proposition in bars as the same, so `rw` shouldn't care which one is there. The second trial didn't use this. A value may not be computed from such a proof, and an entry of a list, `rows[i]`, wants the bare proof, so
  `Matrix::of` has to get one back. `i < m` can be decided, and for such propositions `Squash::recover` does it. Whether that computes well enough is one of the things to find out,
- a cast for `m + n` where `n + m` is expected.

**This trial isn't needed any more:** the next section settles it. In one block there is nothing outside, and `A[i, j]` asks for the proofs.

### One type, kept as it is in memory

Minus, 2026-12-24: "having separate `Rows` for matrix in memory is imo wonky. Ideally we'd either have our computational representation the standard version; or we make so `Matrix` compiles sanely in the first place."

**Decided: the first one** (Minus, 2026-12-24: "let's standardize on that"). It is not built or checked yet. `Rows` goes, and so does the matrix that is a function of all numbers.

```heather
struct Matrix<K, m, n> { items: Array<K, m * n> }

// Each entry is computed once.
fn Matrix::build(f: ∀ i < m, ∀ j < n, K) → Matrix<K, m, n>

theorem Matrix::build_at(f, i, j): (Matrix::build(f))[i, j] = f(i, j)
theorem Matrix::ext({ A, B: Matrix<K, m, n> }, same: ∀ i < m, ∀ j < n, A[i, j] = B[i, j]): A = B

fn Matrix::mul as *(A: Matrix<K, m, n>, B: Matrix<K, n, p>) → Matrix<K, m, p> {
    Matrix::build(λ i j => ∑ k < n, A[i, k] * B[k, j])
}
```

It is how `List` works already: a proof sees the list of mathematics, compiled code keeps an address and a length, and there is no second type for programs.

| | A function (today) | One block |
| --- | --- | --- |
| Outside | a value that means nothing | nothing is there |
| `A = B` | can't be proved, even if all entries are the same. So there is `A ≈ B`, and a theorem for each function that it respects `≈` | is proved from the entries. `rw` works everywhere, and one matrix may replace another in a program |
| `(A * B) * C` | computes entries of `A * B` again at each use, unless someone keeps them | `A * B` is computed once |
| `(A * B)[i, j]` is the sum | by computing | by `build_at`. So a proof has one more `rw`, or `ground` does it |
| `i * n + j` | isn't there | is in `build_at` and `ext`, and nowhere else. The two theorems about places are in `Rows` today |
| `Aᵀ`, a column | nothing is computed | copies, until a program can look at a part of a matrix in place. A row is a slice of the block |

`≈` stays for a `K` where equal numbers can be written in two ways, such as real numbers.

**Why not the second one, a function that the compiler keeps as a table?** Then nobody sees in the source when a matrix is computed: `(A * B)[0, 0]` could be one sum or `m * p` of them. And `A = B` still can't be proved.

**How the product runs** is a second function, and a theorem says that it is the same. So there is one `*`, whoever writes it:

```heather
rule theorem Matrix::mul_by_loops(A: Matrix<K, m, n>, B: Matrix<K, n, p>): A * B = A.mul_loops(B)
```

`rule theorem` exists for operations on words ([the compiler's design](../native/compiler-design.md)). For whole functions it is planned there and not built.

## Vectors

A vector is a matrix with one column: `Vector<n, K>` is `Matrix<n, 1, K>`, and `x[i]` is its entry (checked). Then `A * x` is the product that we have,
`(A * B) * x ≈ A * (B * x)` needs no proof of its own, and `dot(A * x, y) ≈ dot(x, Aᵀ * y)` follows from the theorem about `(A * x)ᵀ` and from `mul_assoc`. Several right
sides at once are `A * X ≈ B`, and the inverse is one of these.

The price is `A.row(i)` for a row, since `A[i]` with one number is only there for vectors.

**To be tried: a type of its own.** Minus, 2026-12-24: "so Vector gets its own linear algebra focused type". The list of `n` items is called `Array<A, n>` from now on, so the name `Vector` is free for this one. As a type of its own, `struct Vector<K, n> { entry: … }`, it has no `entry(i, 0)`, no
`match j` in `Vector::ext`, and goals that say `Vector`. Then `A * x` is a second product, and `(A * B) * x ≈ A * (B * x)` is a second theorem. The next trial shows how much is needed twice.

## Sizes

| Sizes | Today | Then |
| --- | --- | --- |
| `Matrix<2 * 3, …>` and `Matrix<6, …>` | different | the same: `*` computes ([[nat-times-sealed-in-refl]], done after the trials) |
| `m + 1`, `1 + m` and `Succ(m)` | `1 + m` is `Succ(m)`, and `m + 1` isn't | all three the same, once `m + 1` is read as `Succ(m)` ([[k1-math-notation]], decided) |
| `m + n` and `n + m`, or `m + (n + p)` and `(m + n) + p` | different | different, and `↑A` goes from one to the other |

For the last row there is `A.resize(n + m, 2)` in the trial. `omega` proves the sizes equal, and the entries stay the same function: `turned_entry` is `Refl()`. With
`rw(add_comm(n, m)); A` one gets there too, but the entry of the result doesn't compute.

I propose to write it `↑A`, with the new size taken from the place. That is what [the design for casts](../language/casting-design.md) says of numbers: the step is always
written, and its target is found. The size is wrong or `omega` proves it, and no kernel has to know that `m + n = n + m`.

Blocks need nothing more. `A.beside(B)` has the size `m × (n + p)`, and `(A.beside(B)).beside(C) ≈ A.beside(B.beside(C))` is a split into three cases (checked).

## What each theorem needs

| | |
| --- | --- |
| `Aᵀ`, blocks, `row`, `rows` | nothing |
| `A ≈ B` | `Setoid` |
| `A + B` and its laws | `AddCommMonoid` |
| `(A * B) * C`, `1 * A`, `A * (B + C)` | `Semiring`, so also `ℕ`, as for counting paths |
| `(A * B)ᵀ`, `dot(A * x, y)` | `CommSemiring`, a semiring with `a * b ≈ b * a`. It is new: `CommRing` would leave out `ℕ`. Every `CommRing` has an instance (checked) |
| `-A` | `Ring` |
| elimination | `Field`, and a test for zero |

Matrices of size `n × n` are a `Semiring` themselves (checked), so `A + B`, `A ^ 2` and `0` work there, and `A * B` is the same term as the general product.

## Elimination

Checked, in the [fourth trial](matrices/4-solve.hthr). `solve` answers every system `A * x ≈ b`, for all sizes and over every field whose zero can be tested. It
never gives up, and the answer proves itself, whichever it is:

```heather
inductive Solution<m: ℕ, n: ℕ, K: Field>(A: Matrix<m, n, K>, b: Vector<m, K>) {
    solved(x: Vector<n, K>, right: A * x ≈ b),
    none(y: Vector<m, K>, orthogonal: Aᵀ * y ≈ 0, apart: ¬(dot(b, y) ≈ 0)),
}

fn solve<K: Field>(test: ∀ x: K, x ≈ 0 ∨ ¬(x ≈ 0), { m: ℕ }, n: ℕ) → (A: Matrix<m, n, K>) → (b: Vector<m, K>) → Solution<m, n, K>(A, b)
```

The second case says why there is no solution. If `A * x ≈ b`, then `dot(b, y) ≈ dot(A * x, y) ≈ dot(x, Aᵀ * y) ≈ 0`, which is `dot_transpose` (`none_is_right`).

The recursion is on the columns. A row `p` whose first number isn't 0 is subtracted from all rows, `c(i)` times from row `i`, and the other columns are a system with one unknown
less. Its `x` gets the first unknown from row `p`. Its `y` goes back to the rows of `A` by one theorem about sums, `sum_back`, which serves the first column, the others and `b`.

Mod 7 it finds `x = 2, y = 1` for `2x + y = 5, x + 3y = 5`, and for `2x + y = 5, 4x + 2y = 1` the reason `(5, 1)`: five times the first row and once the second are 0 on the left and 5
on the right. Both are `Refl()`.

Each step is kept as rows (`Matrix::kept`), and `Solution::move` takes the answer back to the matrix that was meant. So a system with 16 unknowns computes in the kernel, and one with 20
runs out of steps. As functions alone it was 7 and 8. The rows have to be an argument: bound by `let`, they were no better than functions
([[let-before-a-matrix-computed-for-each-entry]]).

What has to happen before it goes into the library:

- **A test for zero.** `test` is an argument now. `Mod(p)` has one in `Mod::decide`. A class for it is better, so that one writes `solve(A, b)`. Planned.
- **`Field<Rat>`.** `Rat` is only an `OrderedField` today. Real numbers can't be used, since nothing decides whether one is zero.

The rank and the determinant don't fall out of this: `solve` doesn't return the steps that it took.

## What is missing in the language

In the order in which I would like them. I leave all of them to whoever has the elaborator.

1. [[rw-between-two-types]]: `rw(h)` with `h: A ≈ B` in `A * C`. **Done**, also for `rw(Matrix::mul_assoc)` without arguments. It needs
   `register rw Matrix::mul_congr;`.
2. [[matrix-symbols]]: `A * B` and `c * A` for two types, `Aᵀ`, `A[i, j]`, and goals that show them. **Done**, and written like that in `crates/k1-cli/tests/matrices.hthr`. The goal shows an entry as `A.entry(i, j)`.
3. [[sum-body-knows-its-range]]: `∑ k < n, A[i, k]` has to know that `k < n`. **Done.** For `∑ i < len(xs), xs[i]` the message says what to write.
4. [[omega-proves-and]]: the bound of `A[i, j]` is `i < m ∧ j < n`. **Done.**
5. [[calc-along-an-instance-of-setoid]]: `calc` doesn't chain `A ≈ B ≈ C` for matrices, though it does for numbers.
6. [[ring-without-commutativity]]: `by ring` for `n × n` matrices.

The first file does without them, with `A.mul(B)` and `A.transpose`. When the symbols come, only the spelling changes.

## Not decided

- `mul_into_right` has 35 lines, and two of its three loops only say "everything up to here is written". That is the same for each program that fills a matrix. One theorem about
  `out[i, j] := value(i, j)` should do it, as `Written` does for lists. Planned.
- The compiler. `matmul_32` of `bench/programs` compiles with `Rows<32, 32, u32>` for its arguments and its result, with 64-bit words as counters (tried), and so does a sum over
  `Rows<1, n.toNat(), u32>`, whose size is only known when it runs. C passes a pointer and a length, and the size of the matrix is listed under "Assumed about the caller". For now, the proof that the
  result is long enough has to be a theorem of its own ([[publishing-a-function-with-loops-panics]]). The theorem that connects `matmul_32` with `R.matrix.mul(S.matrix)` is planned.

An entry is written `A[i, j]` (Minus, 2026-12-24). Questions 234 and 235 in [questions.md](../questions.md) are about this page.
