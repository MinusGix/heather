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

All of this is checked. The first three trials still write `A.mul(B)` and `A.transpose`, since they are older than the symbols
([what was missing](#what-is-missing-in-the-language)). `Matrix::of` takes both sizes from the rows. A row that is too short is an error there, and so is
`Matrix<2, 4, Int>` for `A`.

No statement and no proof here has a cast. `B` has `n` rows since `A` has `n` columns, and both say `n`.

## What a matrix is

There are two views, and a theorem that connects them.

```heather
// For proofs. Only entries with `i < m` and `j < n` count.
struct Matrix<m: ℕ, n: ℕ, K> { entry: ℕ → ℕ → K }

// For programs: row after row in one list.
struct Rows<m: ℕ, n: ℕ, K> { items: List<K>, full: m * n <= len(items) }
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
and `entry` is for definitions, and for the few places where the bound isn't known, like `∀ j: ℕ, j < n → A.entry(p, j) ≈ 0` ([[all-and-some-below-a-bound]]).
So a sum is written `∑ k < n, A[i, k] * B[k, j]`, and `dot(x, y)` is `∑ i < n, x[i] * y[i]`.

**This is open again.** Minus, 2026-12-24: "We should perhaps make so Matrix requires proofs you're in bound. I heavily dislike junk values, the proofs can be inferred in context 98% of the times". The three rows of the table are weaknesses of our tools, more than reasons.
A new trial is to do `mul_assoc`, `beside_assoc`, `solve` and the determinant with

- one kind of sum, which hands `k < n` to its terms ([[sum-body-knows-its-range]], the second kind of access there), and no second set of theorems,
- the proofs in bars, `entry: (i, j: ℕ) → ∥i < m∥ → ∥j < n∥ → K`. The kernel treats any two proofs of a proposition in bars as the same, so `rw` shouldn't care which one is there. The second trial didn't use this. A value may not be computed from such a proof, and an entry of a list, `rows[i]`, wants the bare proof, so
  `Matrix::of` has to get one back. `i < m` can be decided, and for such propositions `Squash::recover` does it. Whether that computes well enough is one of the things to find out,
- a cast for `m + n` where `n + m` is expected.

If the proofs don't get longer and checking doesn't get slower, the library changes. If they do, the trial says at which step, and that becomes an issue. See question 404 in [questions.md](../questions.md).

## Vectors

A vector is a matrix with one column: `Vector<n, K>` is `Matrix<n, 1, K>`, and `x[i]` is its entry (checked). Then `A * x` is the product that we have,
`(A * B) * x ≈ A * (B * x)` needs no proof of its own, and `dot(A * x, y) ≈ dot(x, Aᵀ * y)` follows from the theorem about `(A * x)ᵀ` and from `mul_assoc`. Several right
sides at once are `A * X ≈ B`, and the inverse is one of these.

The price is `A.row(i)` for a row, since `A[i]` with one number is only there for vectors.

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
| elimination | `CommRing + DecidableField`: each number is 0, or the program finds its inverse |

Matrices of size `n × n` are a `Semiring` themselves (checked), so `A + B`, `A ^ 2` and `0` work there, and `A * B` is the same term as the general product.

## Elimination

[solve.hthr](../../lib/std/linear/solve.hthr) answers every system `A * x ≈ b`, for all sizes. It never gives up, and the answer proves itself, whichever it is:

```heather
inductive Solved<m: ℕ, n: ℕ, K: CommRing>(A: Matrix<m, n, K>, b: Vector<m, K>) {
    solution(x: Vector<n, K>, right: A * x ≈ b),
    none(y: Vector<m, K>, gone: Aᵀ * y ≈ 0, one: dot(b, y) ≈ 1),
}

fn solve<K: CommRing + DecidableField>({ m, n: ℕ }, A: Matrix<m, n, K>, b: Vector<m, K>) → Solved<m, n, K>(A, b)
```

The second case says why there is no solution: `y[i]` times equation `i`, all added up, is `0 = 1`. If `A * x ≈ b`, then `1 ≈ dot(b, y) ≈ dot(A * x, y) ≈ dot(x, Aᵀ * y) ≈ 0`
(`none_is_right`, with `dot_transpose`).

The recursion is on the columns. A row `p` whose first number isn't 0 is subtracted from all rows, `c(i)` times from row `i` (`take_row`), and the other columns are a system with one unknown
less. Its `x` gets the first unknown from row `p`. Its `y` goes back to the rows of `A` by one theorem, `dot_put_back`, which serves the first column, the others and `b`.

**What the numbers have to do.** `solve` asks one question: is `x` 0, and if not, what is its inverse? That is the class `DecidableField` in
[field.hthr](../../lib/std/algebra/field.hthr). It also asks how to write a number as short as possible, which is where a fraction is reduced. The rational numbers and the numbers mod a prime have it. The real numbers can't, since nothing decides whether one is 0.

I first wanted `Field`, with an instance for `Rat`, and `DecidableRel` for the test. But `Rat` is an `OrderedField`, whose `⁻¹` asks for `x < 0 ∨ 0 < x`, and the one of `Field` asks for `¬(x ≈ 0)`.
With both instances, `1 / 3` in `Rat` has two meanings, and is refused. A class without a symbol can't collide, and one question is easier to answer than two.

**What it computes.** Each step is kept as rows (`Matrix::kept`), and `Solved::replace` takes the answer back to the matrix that was meant. The rows hold reduced fractions:
`x.reduced` in [fractions.hthr](../../lib/std/number/fractions.hthr) is `≈ x`, with a numerator and a denominator that are coprime. Without that, every step makes the numbers longer, and 8 unknowns
were too many for the matrices `1 / (i + j + 1)`. Now 16 work in the kernel, as many as mod 7, and more than that runs out of steps with both. The rows have to be an argument: bound by `let`, they are no better
than functions ([[let-before-a-matrix-computed-for-each-entry]]).

## The inverse, and the dimension

| Theorem or function | What it says |
| --- | --- |
| `A.inverse` in [inverse.hthr](../../lib/std/linear/inverse.hthr) | `B` with `A * B ≈ 1` and `B * A ≈ 1`, or a `y` with `Aᵀ * y ≈ 0` and a 1 in it |
| `Matrix::other_side` | For square matrices, `A * B ≈ 1` gives `B * A ≈ 1` |
| `Matrix::more_unknowns` in [unknowns.hthr](../../lib/std/linear/unknowns.hthr) | With fewer equations than unknowns, `A * x ≈ 0` has an answer with a 1 in it |
| `Matrix::inverse_is_square` | If `A * B ≈ 1` and `B * A ≈ 1`, then `A` has as many rows as columns |

A basis for the solutions of `A * x ≈ 0` is more work, and so is the rank: `solve` doesn't return the steps that it took.

## Spaces and the dimension

The [fourth trial](matrices/4-spaces.hthr) has all of this, checked:

| Name | What it says |
| --- | --- |
| `V: Space<K>` | The elements of `V` can be added and multiplied by a number of `K`: `v + w`, `v.scale(c)`. Over a ring this is called a module |
| `Basis<K, V>(e)`, for a list `e` | Every `v` is a combination `e₀ * x₀ + e₁ * x₁ + …`, and only the numbers 0 give 0 |
| `Basis::same_length` | Two bases have the same number of elements |
| `Dimension<K, V>(n)` | There is a basis with `n` elements. `Dimension::unique`: at most one `n` has this |
| `Linear::is_matrix` | A linear map between spaces with bases is a matrix, whose columns say where the basis goes |

**One fact carries both theorems:** `e * (A * x) = (e * A) * x`, where `e` is a row of vectors and `A` a matrix of numbers (`combine_mul`). If `f = e * A` has more elements than `e`, then `A * x ≈ 0` has an answer
apart from 0 (`more_unknowns`), so `f * x = e * (A * x) = 0`, and `f` is no basis. If `A` has the coordinates of `map(e₀), map(e₁), …`, the same line says that `map` is `A`.

**The dimension doesn't need a choice.** It is a relation and not a function, so nobody has to pick a basis to say it, or to compare two of them. `K` has to be a `DecidableField`, since
`more_unknowns` looks for numbers that aren't 0.

**A basis is something one computes with.** `spans` finds the coordinates, so a basis is an `fn` and no theorem. In the example, polynomials of degree below 3 are functions `ℚ → ℚ` that are
`a + b * x + c * x²` for some `a`, `b` and `c`. The kernel computes the matrix of `p(x) ↦ p(x + 1)` for the basis `1, x, x²`, and it is Pascal's triangle.

`∑` works for vectors, since it only needs `+` and `0`. For that, it moved from `Semiring` to `AddCommMonoid`. `c * v` waits for [[matrix-symbols]].

## The determinant

The [fifth trial](matrices/5-determinant.hthr) has it over any commutative ring, so also for whole numbers and polynomials, without dividing:

| Name | What it says |
| --- | --- |
| `det(A)` | By the first column: `A[0, 0] * det(…) - A[1, 0] * det(…) + …` |
| `Alternating(D)` | `D` is linear in each row, and 0 if two neighbouring rows are equal. `det_alternating`: `det` is one |
| `Alternating::is_det` | `D(A) ≈ det(A) * D(1)`: up to a number, there is no other |
| `det_mul` | `det(A * B) ≈ det(A) * det(B)`. `A ↦ det(A * B)` is `Alternating`, and at the identity it is `det(B)` |
| `det_transpose` | `det(Aᵀ) ≈ det(A)` |
| `det_dependent` | If a combination of the rows is 0 and one row counts once in it, the determinant is 0. It follows from `det_mul` and `det_transpose` |
| `Matrix::inverse_of_det`, `Inverse::det_apart` | Over a field, `A` has an inverse exactly if `det(A)` isn't 0 |

I took the three laws and not the sum over all permutations, since the laws are what one uses. The definition is opened in four proofs only: `det_congr`, `det_alternating`, `det_column_linear` and `det_one`.

- For columns: if two are equal, `A` is `A * E`, where `E` takes the first one for both. The other row of `E` is 0, so `det(A) ≈ det(A) * 0`. With that, `A ↦ det(Aᵀ)` is `Alternating` too,
  and `is_det` gives `det_transpose`.
- As a program, the definition takes `n!` steps. `find_det(A)` takes `n³`, with the same elimination as `solve`, and returns the number with the proof that it is `≈ det(A)`. That taking a multiple
  of one row from the others changes nothing follows from the laws alone (`Alternating::without_row`). With it, the kernel computes the determinant of Hilbert's matrix with 10 rows,
  `1 / 46206893947914691316295628839036278726983680000000000`.
- A good part of the file is about which row is where: 14 theorems only say which way an `if` goes ([[rw-takes-the-way-of-an-if]]).

## What is missing in the language

In the order in which I would like them. I leave all of them to whoever has the elaborator.

1. [[rw-between-two-types]]: `rw(h)` with `h: A ≈ B` in `A * C`. **Done**, also for `rw(Matrix::mul_assoc)` without arguments. It needs
   `register rw Matrix::mul_congr;`.
2. [[matrix-symbols]]: `A * B` and `c * A` for two types, `Aᵀ`, `A[i, j]`, and goals that show them. **Done**, and written like that in `crates/k1-cli/tests/matrices.hthr`. The goal shows an entry as `A.entry(i, j)`.
3. [[sum-body-knows-its-range]]: `∑ k < n, A[i, k]` has to know that `k < n`. **Done.** For `∑ i < len(xs), xs[i]` the message says what to write.
4. [[omega-proves-and]]: the bound of `A[i, j]` is `i < m ∧ j < n`. **Done.**
5. [[calc-along-an-instance-of-setoid]]: `calc` chains `A ≈ B ≈ C` for matrices only with an instance that says so (`Matrix::steps`).
6. [[ring-without-commutativity]]: `by ring` for `n × n` matrices.

When the symbols came, only the spelling changed: 73 lines by a script, and no proof.

## Programs

- `mul_into_right` has 35 lines, and two of its three loops only say "everything up to here is written". That is the same for each program that fills a matrix. `Rows::fill_rule` in
  [rows.hthr](../../lib/std/linear/rows.hthr) says it once. With it, the theorem of a program has two parts: where the place `(i, j)` is, and that the value written there is the entry. For `matmul_32`
  the first is arithmetic ([[omega-forgets-products-of-its-numbers]]), and the second is the inner loop.
- The compiler. `matmul_32` of [`bench/programs`](../../bench/programs/matmul/matmul.hthr) takes and returns `Rows<32, 32, u32>`, with 64-bit words as counters, and so does a sum over
  `Rows<1, n.toNat(), u32>`, whose size is only known when it runs. Two theorems meet there. [matmul.hthr](../../bench/programs/matmul/matmul.hthr) proves
  `(matmul_32(to, a, b)).matrix ≈ a.matrix * b.matrix`, and [compiled.hthr](../../bench/programs/matmul/compiled.hthr) proves the same of a call of the machine code. C passes a pointer and a
  length, and the size of the matrix is listed under "Assumed about the caller", where it was tested before ([[proof-in-an-argument-is-not-tested]]).

An entry is written `A[i, j]` (Minus, 2026-12-24). Questions 234 to 236 in [questions.md](../questions.md) are about this page.
