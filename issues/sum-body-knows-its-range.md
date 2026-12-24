---
title: In ∑ i < n, f(i) the body should know that i < n
status: open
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

## The other way that was considered

Should `∑ i < len(xs), xs[i]` mean just that, `∑ i < len(xs), if i < len(xs) { xs[i] } else { 0 }`? The elaborator knows when it is needed. All theorems about sums fit,
and under `sum_congr`, `rw(Condition::taken(small))` takes the branch. Against it: goals show an `if` that nobody wrote. The alternative is a sum over the list, `∑ x ∈ xs, x`.

## Log

- 2026-12-24: The second kind of access with one kind of sum: [trial 6](../docs/library/matrices/6-no-junk.hthr) has `K.sum_below(n, f)` with `f: (k: ℕ) → ∥k < n∥ → K`. The proof is in bars, so that no theorem depends on which one it is. `K.sum(n, f)` is `K.sum_below(n, λ k _ => f(k))` (proved there), so there would be one sum and one set of theorems. In place of the `if … else { 0 }` of the open question, `∑ i < len(xs), xs[i]` could then mean just that (not tried). In a scratch build, on no branch, `∑ k < n, …` built the new sum, and `∑ k < n, A[i, k] * B[k, j]` checked with entries that ask for proofs. What it needs from elsewhere: [[any-two-proofs-in-bars]] and [[infer-through-squash-hypothesis]].
