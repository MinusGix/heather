# Matrices

The design of [`lib/std/linear`](../../lib/std/linear/README.md). What isn't in the library yet stands in one trial, [4-spaces.hthr](matrices/4-spaces.hthr), and passes `check --deny-axioms`.
**Checked** means that the library or the trial contains it, or, for something that is refused, that I tried it. **Planned** means that nobody has.
[5-after.hthr](matrices/5-after.hthr) is only about how a file reads, and can't be checked yet ([why](surface-plan.md#minuss-reading-of-matrixhthr-2026-12-24)).

## What one writes

```heather
fn A → Matrix<Int, 2, 3> { [[1, 2, 3], [4, 5, 6]] }

fn B → Matrix<Int, 3, 2> { [[1, 2], [3, 4], [5, 6]] }

theorem example: (A * B).rows() = [[22, 28], [49, 64]] { Refl() }

theorem mul_assoc<K: Semiring>({ m, n, p, q: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>, C: Matrix<K, p, q>): (A * B) * C ≈ A * (B * C)

theorem transpose_mul<K: CommSemiring>({ m, n, p: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>): (A * B)ᵀ ≈ Bᵀ * Aᵀ

theorem Matrix::dot_transpose<K: CommSemiring>({ m, n: ℕ }, A: Matrix<K, m, n>, x: Vector<K, n>, y: Vector<K, m>): (A * x).dot(y) ≈ x.dot(Aᵀ * y)
```

All of this is checked. `[[1, 2, 3], [4, 5, 6]]` is a list of lists by itself, and a matrix where a matrix is expected. The same goes for `[5, 6]` and a vector or an array.
How many numbers there are is checked where they stand: "this list has 2 items, and `[Int; 3]` takes 3". `[0, ..xs]` fits a `Vector<K, 5>` if `omega` proves `len(xs) = 4`.

`A * [5, 6]` doesn't work yet, since `*` takes the second factor for a matrix ([[numbers-in-a-factor-of-another-type]]). One writes `A * ([5, 6]: Vector<Int, 2>)`, or gives the vector a name.

No statement and no proof here has a cast. `B` has `n` rows since `A` has `n` columns, and both say `n`.

## What a matrix is

### One type, kept as it is in memory

One type, for proofs and for programs (Minus, 2026-12-24: "let's standardize on that"). It is kept row after row, as in memory:

```heather
struct Matrix<K, m: ℕ, n: ℕ> { items: [K; m * n] }

theorem Matrix::build_at: (Matrix::build(f))[i, j] = f(i, j, row, column)

theorem Matrix::ext(same: ∀ i, j: ℕ, ∀ row: i < m, ∀ column: j < n, A[i, j] = B[i, j]): A = B

theorem Matrix::mul_at: (A * B)[i, j] = ∑ k < n, A[i, k] * B[k, j]
```

It is how `List` works already: a proof sees the list of mathematics, compiled code keeps an address and a length, and there is no second type for programs. Before, a matrix was a function `ℕ → ℕ → K`, and `Rows` was the
one in memory. What changed:

| | A function | One block |
| --- | --- | --- |
| Outside | a value that means nothing | nothing is there. `A[i, j]` asks for `i < m ∧ j < n`, and `omega` finds it |
| `A = B` | can't be proved, even if all entries are the same | follows from the entries. One matrix may replace another in a program |
| `A * B * C` | computes entries of `A * B` again at each use | `A * B` is computed once |
| `(A * B)[i, j]` is the sum | by computing | by `Matrix::mul_at`, so a proof has one more `rw` |
| `i * n + j` | isn't there | is in `build_at` and `ext`, and in the programs |
| `Aᵀ`, a column | nothing is computed | copies, until a program can look at a part of a matrix in place. A row is a slice of the block |

**`≈` and `=`.** `A ≈ B` says that the entries are `≈`. The laws are stated with it, since they hold for every `K`, also for fractions and real numbers, where equal numbers can be written in two ways. If `≈` of `K` is `=`, as for
`ℕ`, `Int`, words and `Mod(n)` (`Discrete<K>`), then `Matrix::eq_of_same` makes `A = B` of it. So `matmul_32(to, a, b) = a * b` is a theorem.

**Why not a function that the compiler keeps as a table?** Then nobody sees in the source when a matrix is computed: `(A * B)[0, 0]` could be one sum or `m * p` of them. And `A = B` still can't be proved.

### What it costs

The same theorems, before and after. A step of the elaborator or the kernel doesn't depend on the machine.

| | Lines, characters | Steps of the elaborator | Steps of the kernel |
| --- | --- | --- | --- |
| `mul_assoc` | 9, 539 → 11, 667 | 0.33 → 0.33 million | 15,000 → 34,000 |
| `matrix.hthr` | 225, 10473 → 254, 13126 | 2.2 → 2.8 million | 0.35 → 0.36 million |
| `first_from`, one step of elimination | 25, 1031 → 36, 1247 | 0.44 → 4.6 million | 56,000 → 60,000 |
| `solve` | 17, 846 → 17, 829 | 0.15 → 0.19 million | 41,000 → 96,000 |
| `solve.hthr` | 206, 8670 → 261, 11676 | 2.0 → 7.9 million | 1.6 → 6.9 million |
| `find_det`, the determinant by elimination | 17, 645 → 19, 683 | 0.19 → 0.24 million | 106,000 → 55,000 |
| `determinant.hthr` | 859, 36401 → 804, 36771 | 6.0 → 30 million | 2.3 → 9.7 million |

A product of matrices costs what it did. What costs more is a proof that changes the *place* of an entry, and there are two reasons. Neither is the statement or the idea of a proof:

- **Entries don't compute any more**, so there are more `rw`s, and `rw` is expensive at the places that *don't* fit: with the rule `(x.take(…))[?i]` it opens `(y.times(c))[i]` down to the lists before it says no. In `first_from`
  that is 69 % of the work, and 40 to 63 % in the three largest proofs about the determinant ([[rw-computes-before-it-says-no]]). This is the weakness to repair.
- **The kernel computes with `i * n + j`**, and with `/` and `%` in `Matrix::build`. That is why `det_hilbert` and the examples take more steps. `solve` for Hilbert's matrix went up to 18 unknowns before and goes up to 11 now, within the same limit, and mod 7 it is
  the same. An item of a block is also found by walking through the list, which has `n * n` items and not `n`.

**A row of rows** would cost less: `struct Matrix<K, m, n> { rows: [[K; n]; m] }` has no `i * n + j`, no division, and `A.row(i)` is there without a copy. In a trial, a product with 8 rows took the kernel 9.6 million steps,
against 23 million with one block and 7.3 million with a function, and `solve` was between them too. If an array of arrays lies in one piece in memory, as it does in C, the machine sees the same numbers in the same order. Only
the first part of `matrix.hthr` and `program.hthr` would change. One block is what is decided and built.

## Vectors

`Vector<K, n> { items: [K; n] }` is a type of its own (Minus, 2026-12-24: "so Vector gets its own linear algebra focused type"). `x.column()` is the same numbers as a matrix with one column, and one theorem connects them:

```heather
theorem Matrix::apply_column(A: Matrix<K, m, n>, x: Vector<K, n>): (A * x).column() ≈ A * x.column()
```

So the theorems about matrices serve vectors too. `A * B * x ≈ A * (B * x)` and `(A * x).dot(y) ≈ x.dot(Aᵀ * y)` come from `mul_assoc` and `transpose_mul`, in three and seven lines.

**What is there twice:** `build`, `build_at`, `ext`, `≈`, the test whether two are `≈`, `+` and `0` with their laws, and `short`. That is most of the 94 lines of [vector.hthr](../../lib/std/linear/vector.hthr), but none is longer than ten lines, and no proof has an idea.
`A * x` with `apply_at` and `apply_congr` are 15 lines more, in [apply.hthr](../../lib/std/linear/apply.hthr). A vector as a matrix with one column would save them, and then `h: x ≈ y` gives an entry as `h(i, row, 0, by omega)`, with a proof of `0 < 1` in each goal.

## Sizes

| Sizes | Today | Then |
| --- | --- | --- |
| `Matrix<2 * 3, …>` and `Matrix<6, …>` | different | the same: `*` computes ([[nat-times-sealed-in-refl]], done after the trials) |
| `m + 1`, `1 + m` and `Succ(m)` | `1 + m` is `Succ(m)`, and `m + 1` isn't | all three the same, once `m + 1` is read as `Succ(m)` ([[k1-math-notation]], decided) |
| `m + n` and `n + m`, or `m + (n + p)` and `(m + n) + p` | different | different, and `↑A` goes from one to the other |

For the last row, `rw(add_comm(n, m)); A` works, but the result doesn't compute. A trial had `A.cast(rows, columns)`, which changes only the proofs and does. I propose to write it `↑A`, with the new size taken from the place. That is what [the design for casts](../language/casting-design.md) says of numbers: the step is always written, and its target is found. The size is wrong or `omega` proves it, and no kernel has to know that `m + n = n + m`.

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

**What it computes.** Each step makes the numbers short (`A.short()`), and `Solved::replace` takes the answer back to the matrix that was meant. For fractions,
`x.reduced` in [fractions.hthr](../../lib/std/number/fractions.hthr) is `≈ x`, with a numerator and a denominator that are coprime. Without that, every step makes the numbers longer, and 8 unknowns
were too many for the matrices `1 / (i + j + 1)`. Now 11 work in the kernel, and mod 7 it isn't more.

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

[determinant.hthr](../../lib/std/linear/determinant.hthr) has it over any commutative ring, so also for whole numbers and polynomials, without dividing:

| Name | What it says |
| --- | --- |
| `A.det()` | By the first column: `A[0, 0] * (…).det() - A[1, 0] * (…).det() + …` |
| `Alternating(D)` | `D` is linear in each row, and 0 if two neighbouring rows are equal. `det_alternating`: `det` is one |
| `Alternating::is_det` | `D(A) ≈ A.det() * D(1)`: up to a number, there is no other |
| `det_mul` | `(A * B).det() ≈ A.det() * B.det()`. `A ↦ (A * B).det()` is `Alternating`, and at the identity it is `B.det()` |
| `det_transpose` | `Aᵀ.det() ≈ A.det()` |
| `det_dependent` | If a combination of the rows is 0 and one row counts once in it, the determinant is 0. It follows from `det_mul` and `det_transpose` |
| `Matrix::inverse_of_det`, `Inverse::det_apart` | Over a field, `A` has an inverse exactly if `A.det()` isn't 0 |

I took the three laws and not the sum over all permutations, since the laws are what one uses. The definition is opened in four proofs only: `det_congr`, `det_alternating`, `det_column_linear` and `det_one`.

- For columns: if two are equal, `A` is `A * E`, where `E` takes the first one for both. The other row of `E` is 0, so `A.det() ≈ A.det() * 0`. With that, `A ↦ Aᵀ.det()` is `Alternating` too,
  and `is_det` gives `det_transpose`.
- As a program, the definition takes `n!` steps. `A.find_det()` takes `n³`, with the same elimination as `solve`, and returns the number with the proof that it is `≈ A.det()`. That taking a multiple
  of one row from the others changes nothing follows from the laws alone (`Alternating::without_row`). With it, the kernel computes the determinant of Hilbert's matrix with 10 rows,
  `1 / 46206893947914691316295628839036278726983680000000000`.
- A good part of the file is about which row is where: 14 theorems only say which way an `if` goes ([[rw-takes-the-way-of-an-if]]).

## What is missing in the language

In the order in which I would like them.

1. [[rw-between-two-types]]: `rw(h)` with `h: A ≈ B` in `A * C`. **Done**, also for `rw(Matrix::mul_assoc)` without arguments. It needs
   `register rw Matrix::mul_congr;`.
2. [[matrix-symbols]]: `A * B` and `c * A` for two types, `Aᵀ`, `A[i, j]`, and goals that show them. **Done**, and written like that in `crates/k1-cli/tests/matrices.hthr`. 
3. [[sum-body-knows-its-range]]: `∑ k < n, A[i, k]` has to know that `k < n`. **Done**, and there is one kind of sum, whose terms always get the proof.
4. [[omega-proves-and]]: the bound of `A[i, j]` is `i < m ∧ j < n`. **Done.**
5. [[calc-along-an-instance-of-setoid]]: `calc` chains `A ≈ B ≈ C` for matrices. **Done.**
6. [[any-two-proofs-in-bars]]: `f(k, p)` and `f(k, q)` are the same if `p` and `q` prove the same thing in bars. **Done** for every tactic, and `rw(same)` takes the proof along with the number. Together with [[matrix-index-asks-omega-for-what-is-known]], no proof here has a detour for it any more.
7. [[rw-computes-before-it-says-no]]: see [what it costs](#what-it-costs).
8. [[ring-without-commutativity]]: `by ring` for `n × n` matrices.
9. [[numbers-in-a-factor-of-another-type]]: `A * [3, 4]`, where nobody says yet that the list is a vector.

When the symbols came, only the spelling changed: 73 lines by a script, and no proof.

## Programs

A program works on the same `Matrix`. With words, `a[i, k]` reads and `out[i, j] := total` writes, and `omega` finds that both are inside. The product as a program is in [program.hthr](../../lib/std/linear/program.hthr):

```heather
fn Matrix::mul_into<K: Zero + Add + Mul>({ m, n, p: ℕ }, to: Matrix<K, m, p>, a: Matrix<K, m, n>, b: Matrix<K, n, p>, small: …) → Matrix<K, m, p>

theorem Matrix::mul_into_right<K: Semiring>(…): Matrix::mul_into(to, a, b, small) ≈ a * b
```

- **The program asks for `0`, `+` and `*`, and the theorem for the laws.** So floating-point numbers can use the program, for which `(x + y) + z = x + (y + z)` is false.
- **Its proof has two parts**, both for other programs too. `Loop::sum_rule`: a loop that adds up `value(k)` is the sum. `Matrix::fill_rule`: two loops that write `value(i, j)` at `(i, j)` give the matrix with these entries.
- **It compiles.** [`matmul_32`](../../bench/programs/matmul/matmul.hthr) is `Matrix::mul_into(to, a, b)` for 32 × 32 words, and [compiled.hthr](../../bench/programs/matmul/compiled.hthr) proves the same of its machine code.
  The sizes have to be written down where it is compiled ([[read-an-array-whose-size-is-a-word]]).
- **The result is written into `to`**, until a program can ask for memory.

**Planned:** a rule that says "to compute `A * B`, run this", so that programs write `*` too. Everything that it needs is proved:

```heather
rule theorem Matrix::mul_by_loops(A: Matrix<K, m, n>, B: Matrix<K, n, p>): A * B = A.mul_loops(B)
```

`rule theorem` exists for operations on words ([the compiler's design](../native/compiler-design.md)). The same way serves matrices with a known shape: `Matrix::mul_diagonal` in [diagonal.hthr](../../lib/std/linear/diagonal.hthr) says
`A * B ≈ A.scale_rows(B)` if `A` is diagonal, which takes `n` times fewer products. A rule with `=` needs `Discrete<K>`. For fractions, both sides are the same numbers and can be written differently.

Questions 234 to 236 in [questions.md](../questions.md) are about this page.
