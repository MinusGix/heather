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
   (`Semiring::sum_below` in the second trial of the design). So for lists this needs a decision. Perhaps such a sum should go over the list, `∑ x ∈ xs, x`.

## Done when

The first kind works in `∑` and `∏`, and for the second kind the message says what to write.
