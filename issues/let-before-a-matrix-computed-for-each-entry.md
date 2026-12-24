---
title: Rows bound by `let` cost the kernel far more steps than rows as an argument
status: closed
labels: [performance,elaborator,kernel]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

A matrix that is kept as rows is cheap to compute if the rows are an argument of a function. If they are bound by `let`, the kernel runs out of steps after a few
rounds of a recursion. It looks as if the rows were computed again for each entry, which multiplies the work in each round. I haven't confirmed that in the kernel.

```heather
import std::linear::matrix;
import std::core;
import std::data::list::list;

fn table<A>(n: ℕ, f: ℕ → A) → List<A> {
    match n generalizing (f) {
        0 => Nil,
        k + 1 => Cons(f(0), table(k, λ i => f(Succ(i)))),
    }
}

fn by_let<K: Semiring>({ m, n: ℕ }, A: Matrix<m, n, K>) → Matrix<m, n, K> {
    let rows := table(m, λ i => table(n, A.entry(i)));
    Matrix { entry: λ i j => or_pad(nth(or_pad(nth(rows, i), Nil), j), 0) }
}

fn reading<K: Semiring>({ m, n: ℕ }, rows: List<List<K>>) → Matrix<m, n, K> { Matrix { entry: λ i j => or_pad(nth(or_pad(nth(rows, i), Nil), j), 0) } }

fn by_argument<K: Semiring>({ m, n: ℕ }, A: Matrix<m, n, K>) → Matrix<m, n, K> { reading(table(m, λ i => table(n, A.entry(i)))) }

fn power(n: ℕ) → Matrix<2, 2, ℕ> {
    match n {
        0 => Matrix::of([[1, 0], [0, 1]]),
        k + 1 with (before) => by_let(before.mul(Matrix::of([[1, 1], [1, 0]]))),
    }
}

theorem r: same((power(12)).entry(0, 0), (power(12)).entry(0, 1) + (power(12)).entry(1, 1)) = true { Refl() }
```

`r` says that the kernel ran out of steps. With `by_argument` in `power` it checks, and with `power(24)` too. With `by_let`, `power(8)` still checks.

**Cause.** Not known. Smaller programs don't show it: a recursion over `ℕ → ℕ`, or over a struct with one such field, where each step binds a number or a list by `let` and reads the
step before at two places, checks for 40 steps. So it isn't every `let`. Different here are the implicit and class parameters around the `let`, and the rows inside of rows. I didn't try these one by one.

**What it costs.** `solve` in `lib/std/linear/solve.hthr` answers a system with 16 unknowns in the kernel with the rows as an argument. With `let` it stops at 7.
In `lib/std/linear/matrix.hthr`, `Matrix::kept` goes through the function `Matrix::from_rows` for this reason.

## Done when

`r` checks as it stands.

## Log

- 2026-12-24: The example checks as it stands, and with `power(24)` too: a function with repeated `let`s is given to the kernel with a variable for each (ef0793d90). `Matrix::reading` in `docs/library/matrices/4-solve.hthr` may no longer be needed; not tried.
