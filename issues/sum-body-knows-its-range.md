---
title: In ∑ i < n, f(i) the body should know that i < n
status: closed
labels: [notation,elaborator]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

In `∑ i < n, f(i)` nothing knows that `i < n`. So the most common sum of all is refused:

```heather
import std::algebra::ring;
import std::data::list::list;

fn total<K: Semiring>(xs: List<K>) → K { ∑ i < len(xs), xs[i] }
```

> nothing here shows that this position is in range: counterexample to i < len(xs) [len(xs) = 0, i = 0]

The same happens with `∑ k < n, A[i, k] * B[k, j]` for matrices ([design](../docs/library/matrices-design.md)).

There are two kinds of access, and they need different things.

1. **The proof is checked and then left out.** `A[i, k]` on a matrix is `A.entry(i, k)`, a function of all numbers. The bound
   only has to be proved while the sum is elaborated. The term stays `K.sum(n, λ k => …)`, and all theorems about sums fit.
   If the elaborator puts `i < n` in scope for the body and the finished body doesn't mention it, this is done.
2. **The proof is in the term.** `xs[i]` on a list takes it. Then the body is a function of `i` and the proof, and `Semiring::sum`
   doesn't take one. A trial with a second sum for this works, but each theorem about sums is needed twice
   (`Semiring::sum_below` in the second trial of the design, which the sixth replaced: see below). So for lists this needs a decision. Perhaps such a sum should go over the list, `∑ x ∈ xs, x`.

## Done so far

2026-12-24: the first kind works in `∑` and `∏`, also nested and with `<=`, and in calls that find a proof themselves (`h: i < n := by omega`). The term is the
one that it would be without the proof. The tests are in `crates/k1-cli/tests/notation.hthr`.

For the second kind the message is

> `∑` needs a term for every number `i`, and this one is only there for `i < len(xs)`. Write `if i < len(xs) { … } else { 0 }`

## Decided: it always knows

Minus, 2026-12-24, question 415: what follows `i < n` knows it, after `∀`, `∃`, `∑` and `∏` alike. So `∑ i < len(xs), xs[i]` works as it stands.

**Preferred: one kind of sum, whose terms get the proof,** `(i: ℕ) → i < n → K`. A term that doesn't need it ignores it. Then there is one set of theorems, and the one type for a matrix ([design](../docs/library/matrices-design.md#one-type-kept-as-it-is-in-memory)) uses the same.
`sums_below.hthr` on `claude/matrices` has most of these theorems already, as a second set. To be tried: whether everyday sums get longer to prove or slower to check. If they do, say by how much before choosing something else.

*Not wanted:* a hidden value outside, as in the next lines. Minus "heavily dislikes junk values".

## What the language does (2026-12-24)

**The declaration decides.** If the function behind `∑` takes its terms as `(i: ℕ) → i < n → K`, every term gets the proof, and `∑ i < len(xs), xs[i]` works as it stands:

```heather
fn total as ∑(n: ℕ, f: (i: ℕ) → i < n → K) → K { … }

fn of_list<K: Adds>(xs: List<K>) → K { ∑ i < len(xs), xs[i] }
theorem total_congr(n: ℕ, { f, g: (i: ℕ) → i < n → K }, h: ∀ i < n, f(i, _) = g(i, _)): ∑ i < n, f(i, _) = ∑ i < n, g(i, _)
```

A term that doesn't need the proof ignores it: `∑ i < n, 2 * i` is `total(n, λ i _ => 2 * i)`. The library's `∑` and `∏` are of this kind. For a function that takes `ℕ → K`, nothing changed. The two kinds can be
there at the same time, for different types. `crates/k1-cli/tests/sums_that_know.hthr` has a small sum of this kind with its theorem.

- Two proofs of `i < n` that are written differently are two different things to the kernel. Two in bars, `∥i < n∥`, are the same. With plain proofs one has to write the same term in both places. That is less
  trouble than it sounds: `by omega` gives the same proof for the same statement in the same scope, and the test checks with `by omega` in all places. The type of the proof is read from
  the declaration, so `f: (i: ℕ) → ∥i < n∥ → K` works in `∑` too, but then `xs[i]` doesn't find `i < n` before [[infer-through-squash-hypothesis]] is there. So plain proofs come first.

## The other way that was considered

Should `∑ i < len(xs), xs[i]` mean just that, `∑ i < len(xs), if i < len(xs) { xs[i] } else { 0 }`? The elaborator knows when it is needed. All theorems about sums fit,
and under `sum_congr`, `rw(Condition::taken(small))` takes the branch. Against it: goals show an `if` that nobody wrote. The alternative is a sum over the list, `∑ x ∈ xs, x`.

## Log

- 2026-12-24: The second kind of access with one kind of sum: a trial (`6-no-junk.hthr` of 3142422f9) has `K.sum_below(n, f)` with `f: (k: ℕ) → ∥k < n∥ → K`. The proof is in bars, so that no theorem depends on which one it is. `K.sum(n, f)` is `K.sum_below(n, λ k _ => f(k))` (proved there), so there would be one sum and one set of theorems. In place of the `if … else { 0 }` of the open question, `∑ i < len(xs), xs[i]` could then mean just that (not tried). In a scratch build, on no branch, `∑ k < n, …` built the new sum, and `∑ k < n, A[i, k] * B[k, j]` checked with entries that ask for proofs. What it needs from elsewhere: [[any-two-proofs-in-bars]] and [[infer-through-squash-hypothesis]].
- 2026-12-24: **One kind of sum was tried on all of `lib/std`, and nothing speaks against it.** In a scratch build `∑ i < n, t` is `K.sum(n, λ i low => t)`, and there is one definition:

  ```heather
  fn sum as ∑(n: ℕ, f: (i: ℕ) → i < n → K) → K {
      match n {
          0 => 0,
          m + 1 with (before) => before(λ i low => f(i, wider(low))) + f(m, newest(m))
      }
  }
  ```

  `sum_congr`, `sum_zero`, `sum_add`, `sum_swap`, `sum_first`, `sum_append`, `sum_single`, `sum_pair`, `mul_sum`, `sum_mul` and `sum_cauchy` are stated once, for it: 150 lines, where `sums.hthr` and `below.hthr` have 167 together. All 657 files of `lib/std` check.

  - **Everyday proofs stay as they are.** Outside of the matrices, nine lines changed in six files, and one of them is an import. `binomial.hthr` has 97 lines before and after. What changed is where someone wrote `K.sum_first(m, f)` with an `f: ℕ → K`: now it is `λ i _ => f(i)`, or `_`.
    A step such as `K.sum_congr(m, λ i _ => …)` and an induction on `n` read as before.
  - **A few percent slower where a file is about sums, and nothing overall.** Steps of the elaborator: `binomial` +7 %, `difference` +8 %, `cost::sums` +10 %, `cost::growth` +6 %, `hurwitz` and `series` +4 %. The kernel: +1 to 3 %. For all modules together it is -0.2 %.
    The largest single one is `BigO::sum`, with +30 %. The general theorems themselves cost more to prove, once.
  - **`∑ k < n, A[i, k] * B[k, j]` and `∑ i < len(xs), xs[i]` work as they stand**, also with the new `Matrix`.

  One thing is left: a statement about any `f: (i: ℕ) → i < n → K` is `K.sum(n, f)`, or `K.sum(n, λ i low => f(i, low) * c)`. `∑ i < n, f(i, _) * c` says the same.
- 2026-12-24: **It is the library now**, with the language side of bf7bcfdb3: one `∑` and one `∏`, in [sums.hthr](../lib/std/algebra/ring/sums.hthr), for matrices as for everything else. `(A * B)[i, j] = ∑ k < n, A[i, k] * B[k, j]` is `Matrix::mul_at`.
  `ring/below.hthr` with the second set of theorems is gone. All of `lib` checks: `std`, `native`, `k1` and `x86`.
