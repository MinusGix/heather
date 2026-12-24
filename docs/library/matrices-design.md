# Matrices

A design for `lib/std/linear`. The [first file](../../lib/std/linear/matrix.hthr) is there. What isn't in the library yet stands in trials in
[matrices/](matrices), and all of it passes `check --deny-axioms`. **Checked** means that the library or a trial contains it, or, for something that is refused, that I
tried it. **Planned** means that nobody has. The trials go when the library has what they show. [5-after.hthr](matrices/5-after.hthr) is only about how the file reads,
and can't be checked yet ([why](surface-plan.md#minuss-reading-of-matrixhthr-2026-12-24)).

## What one writes

```heather
fn A → Matrix<Int, 2, 3> { Matrix::of([[1, 2, 3], [4, 5, 6]]) }

fn B → Matrix<Int, 3, 2> { Matrix::of([[1, 2], [3, 4], [5, 6]]) }

theorem example: (A * B).rows() = [[22, 28], [49, 64]] { Refl() }

theorem mul_assoc<K: Semiring>({ m, n, p, q: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>, C: Matrix<K, p, q>): (A * B) * C ≈ A * (B * C)

theorem transpose_mul<K: CommSemiring>({ m, n, p: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>): (A * B)ᵀ ≈ Bᵀ * Aᵀ

theorem Matrix::dot_transpose<K: CommSemiring>({ m, n: ℕ }, A: Matrix<K, m, n>, x: Vector<K, n>, y: Vector<K, m>): (A * x).dot(y) ≈ x.dot(Aᵀ * y)
```

All of this is checked. The first three trials still write `A.mul(B)` and `A.transpose`, since they are older than the symbols
([what was missing](#what-is-missing-in-the-language)). `Matrix::of` takes both sizes from the rows. A row that is too short is an error there, and so is
`Matrix<Int, 2, 4>` for `A`.

No statement and no proof here has a cast. `B` has `n` rows since `A` has `n` columns, and both say `n`.

## What a matrix is

There are two views, and a theorem that connects them.

```heather
// For proofs. Only entries with `i < m` and `j < n` count.
struct Matrix<K, m: ℕ, n: ℕ> { entry: ℕ → ℕ → K }

// For programs: row after row in one list.
struct Rows<K, m: ℕ, n: ℕ> { items: List<K>, full: m * n <= len(items) }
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

**Why may `entry` be asked about places outside?** Because our tools want it. A trial without that is the next section. Until the library changes, `A[i, j]` demands
`i < m ∧ j < n` and leaves the proof out of the term. One writes that, and `entry` is for definitions, and for the few places where the bound isn't known, like
`∀ j: ℕ, j < n → A.entry(p, j) ≈ 0` ([[bounded-forall]]). So a sum is written `∑ k < n, A[i, k] * B[k, j]`, and `x.dot(y)` is `∑ i < n, x[i] * y[i]`.

## No entries outside

Minus, 2026-12-24: "We should perhaps make so Matrix requires proofs you're in bound. I heavily dislike junk values, the proofs can be inferred in context 98% of the times".
**The next section settles it.** In one block there is nothing outside, and `A[i, j]` asks for the proofs. This section stays for what it found out about proofs in bars. The [sixth trial](matrices/6-no-junk.hthr) does it, from `Matrix::of` to `solve`:

```heather
struct Matrix<K, m, n> { entry: (i: ℕ) → ∥i < m∥ → (j: ℕ) → ∥j < n∥ → K }
```

**It works, and it needs three repairs of our tools, of which two are done.** It is the form to compare [the next one](#one-type-kept-as-it-is-in-memory) with. The bars are what was missing in the trial before this one: the kernel treats any two proofs of `∥i < m∥` as the same.

- **One kind of sum is enough.** `K.sum_below(n, f)` hands `∥k < n∥` to `f`. The sum of the library is the same one, for an `f` that doesn't look at the proof (`sum_is_below`).
- **It computes.** `Matrix::of` gets the bare proof of `i < m` back, since `i < m` can be tested. Products and `solve` for small systems are `Refl()`, as today. A product of lists with 8 or 10 rows takes about twice
  as long as today, since each step of the sum wraps `f` once more. A sum with a fixed `f` took 1.4 times as long. With 12 rows, both run out of steps.
- **Sizes.** `A.cast(rows, columns)` changes the proofs and nothing else, so its entries compute. `omega` finds both equations. That is `↑A` below.

What it costs, against the same theorems with today's entries. "Short form" is how the trial reads when the three repairs are there. I made a rough version of them in a scratch build, and it took
this form, except where a term of a sum is an unknown function `f(k, low)`:

| Lines, characters | Today's entries | Trial, today's tools | Trial, short form |
| --- | --- | --- | --- |
| `mul_assoc` | 9, 539 | 9, 933 | 9, 568 |
| `1 * A` | 14, 381 | 14, 499 | 14, 424 |
| `beside_assoc` | 23, 536 | 16, 546 | 16, 518 |
| determinant of a 2 × 2 | 4, 219 | 1, 106 | 1, 106 |
| one step of elimination (`first_from`) | 25, 1002 | 28, 1233 | 25, 1012 |
| `solve` | 15, 740 | 15, 730 | 12, 694 |
| the 47 declarations that both have | 254, 11198 | 261, 13445 | 249, 11959 |

Checking the whole trial takes about 1.7 times as long as the file with today's entries. A part of that is its own sums and lists, which the library would have once. The rest is terms that carry proofs.

The repairs, in the order in which they help:

1. [[any-two-proofs-in-bars]] (done): the elaborator and every tactic take `f(k, p)` and `f(k, q)` for one term.
2. [[infer-through-squash-hypothesis]] (done): `omega` reads and proves `∥i < n∥`. So `A[i, k]` finds its proofs in a definition.
3. [[sum-body-knows-its-range]]: `∑ k < n, …` hands its proof on, with the one kind of sum.

Two smaller ones are [[rw-changes-a-proof-in-bars]] (done: `rw(i = j)` takes the proof along) and [[nat-plus-depends-on-imports]]. Before the three, the change would make each definition longer, and it would have to be done twice.

## One type, kept as it is in memory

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

Today a vector is a matrix with one column: `Vector<K, n>` is `Matrix<K, n, 1>`, and `x[i]` is its entry (checked). Then `A * x` is the product that we have,
`(A * B) * x ≈ A * (B * x)` needs no proof of its own, and `(A * x).dot(y) ≈ x.dot(Aᵀ * y)` follows from the theorem about `(A * x)ᵀ` and from `mul_assoc`. Several right
sides at once are `A * X ≈ B`, and the inverse is one of these.

The price is `A.row(i)` for a row, since `A[i]` with one number is only there for vectors.

**As a type of its own.** Minus, 2026-12-24: "so Vector gets its own linear algebra focused type". The list of `n` items is called `Array<A, n>` from now on, so the name is free. The sixth trial has both forms next to each other, and `solve` with both (the second one only in a scratch file):

```heather
struct Vector<K, n> { at: (i: ℕ) → ∥i < n∥ → K }           // its own
fn Vector<K, n: ℕ> → Sort { Matrix<K, n, 1> }              // one column
```

Little is needed twice, since `x.column()`, the same numbers as a matrix, leads back to the theorems about matrices. `Matrix::apply_column: (A * x).column() ≈ A * x.column()` holds by computation, and so do
the entries. That makes these proofs one line each:

```heather
theorem Matrix::apply_apply(A, B, x): A * B * x ≈ A * (B * x) { λ i row => Matrix::mul_assoc(A, B, x.column(), i, row, 0, by omega) }

theorem Matrix::identity_apply(x): Matrix::identity<K, n> * x ≈ x { λ i row => Matrix::identity_mul(x.column(), i, row, 0, by omega) }

theorem Matrix::dot_transpose(A, x, y): (A * x).dot(y) ≈ x.dot(Aᵀ * y) {
    have same: (A * x.column())ᵀ * y.column() ≈ x.column()ᵀ * (Aᵀ * y.column()) := by rw(Matrix::transpose_mul, Matrix::mul_assoc);
    same(0, by omega, 0, by omega)
}
```

| | Its own | One column |
| --- | --- | --- |
| Only there because of the choice | `≈`, `+` and `0`, `x.column()`, `A * x` with `apply_congr`, `apply_apply` and `identity_apply`, `b.take(…)` beside `A.take_row(…)`: 28 lines | `Vector::ext` and the entries as a function: 7 lines |
| `any_first`, `first_from` and `solve` | 49 lines, 2289 characters | 49 lines, 2485 characters |
| `x ≈ y` | `λ i row => …` | `Vector::ext(λ i row => …)`, 6 times in `solve` and its lemmas |
| What `h: x ≈ y` says about entry `i` | `h(i, row)` | `h(i, row, 0, by omega)` |
| Goals | `x.at(i, row)` | `x.entry(i, row, 0, …)`, with a proof of `0 < 1` |

I recommend the type of its own. The 28 lines are written once, and whoever uses vectors no longer meets the column 0. An `Array<K, n>` becomes
a vector with `Vector::of`.

## Sizes

| Sizes | Today | Then |
| --- | --- | --- |
| `Matrix<2 * 3, …>` and `Matrix<6, …>` | different | the same: `*` computes ([[nat-times-sealed-in-refl]], done after the trials) |
| `m + 1`, `1 + m` and `Succ(m)` | `1 + m` is `Succ(m)`, and `m + 1` isn't | all three the same, once `m + 1` is read as `Succ(m)` ([[k1-math-notation]], decided) |
| `m + n` and `n + m`, or `m + (n + p)` and `(m + n) + p` | different | different, and `↑A` goes from one to the other |

For the last row there is `A.resize(n + m, 2)` in the [first trial](matrices/1-function.hthr), and `A.cast(rows, columns)` in the sixth. `omega` proves the sizes equal, and the entries stay the same function: `turned_entry` is `Refl()`. With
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
| `(A * B)ᵀ`, `(A * x).dot(y)` | `CommSemiring`, a semiring with `a * b ≈ b * a`. It is new: `CommRing` would leave out `ℕ`. Every `CommRing` has an instance (checked) |
| `-A` | `Ring` |
| elimination | `CommRing + DecidableField`: each number is 0, or the program finds its inverse |

Matrices of size `n × n` are a `Semiring` themselves (checked), so `A + B`, `A ^ 2` and `0` work there, and `A * B` is the same term as the general product.

## Elimination

[solve.hthr](../../lib/std/linear/solve.hthr) answers every system `A * x ≈ b`, for all sizes. It never gives up, and the answer proves itself, whichever it is:

```heather
inductive Solved<K: CommRing, m: ℕ, n: ℕ>(A: Matrix<K, m, n>, b: Vector<K, m>) {
    solution(x: Vector<K, n>, right: A * x ≈ b),
    none(y: Vector<K, m>, gone: Aᵀ * y ≈ 0, one: b.dot(y) ≈ 1),
}

fn solve<K: CommRing + DecidableField>({ m, n: ℕ }, A: Matrix<K, m, n>, b: Vector<K, m>) → Solved<K, m, n>(A, b)
```

The second case says why there is no solution: `y[i]` times equation `i`, all added up, is `0 = 1`. If `A * x ≈ b`, then `1 ≈ b.dot(y) ≈ (A * x).dot(y) ≈ x.dot(Aᵀ * y) ≈ 0`
(`none_is_right`, with `Matrix::dot_transpose`).

The recursion is on the columns. A row `p` whose first number isn't 0 is subtracted from all rows, `c(i)` times from row `i` (`take_row`), and the other columns are a system with one unknown
less. Its `x` gets the first unknown from row `p`. Its `y` goes back to the rows of `A` by one theorem, `Matrix::dot_put_back`, which serves the first column, the others and `b`.

**What the numbers have to do.** `solve` asks one question: is `x` 0, and if not, what is its inverse? That is the class `DecidableField` in
[field.hthr](../../lib/std/algebra/field.hthr). It also asks how to write a number as short as possible, which is where a fraction is reduced. The rational numbers and the numbers mod a prime have it. The real numbers can't, since nothing decides whether one is 0.

I first wanted `Field`, with an instance for `Rat`, and `Decidable(≈)` for the test. But `Rat` is an `OrderedField`, whose `⁻¹` asks for `x < 0 ∨ 0 < x`, and the one of `Field` asks for `¬(x ≈ 0)`.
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
- The compiler. `matmul_32` of [`bench/programs`](../../bench/programs/matmul/matmul.hthr) takes and returns `Rows<u32, 32, 32>`, with 64-bit words as counters, and so does a sum over
  `Rows<u32, 1, n.toNat()>`, whose size is only known when it runs. Two theorems meet there. [matmul.hthr](../../bench/programs/matmul/matmul.hthr) proves
  `(matmul_32(to, a, b)).matrix ≈ a.matrix * b.matrix`, and [compiled.hthr](../../bench/programs/matmul/compiled.hthr) proves the same of a call of the machine code. C passes a pointer and a
  length, and the size of the matrix is listed under "Assumed about the caller", where it was tested before ([[proof-in-an-argument-is-not-tested]]).

An entry is written `A[i, j]` (Minus, 2026-12-24). Questions 234 to 236 in [questions.md](../questions.md) are about this page.
