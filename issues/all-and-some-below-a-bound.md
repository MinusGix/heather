---
title: `∀ j < n, xs[j] = 0` and `∃ j < n, …`, like `∑ j < n, …`
status: open
labels: [language,syntax,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;
import std::data::list::list;

fn all_zero(n: ℕ, xs: List<ℕ>, same: n = len(xs)) → Sort { ∀ j < n, xs[j] = 0 }

fn some_zero(n: ℕ, xs: List<ℕ>, same: n = len(xs)) → Sort { ∃ j < n, xs[j] = 0 }

fn all_same(n: ℕ, xs: List<ℕ>, same: n = len(xs)) → Sort { ∀ i, j < n, xs[i] = xs[j] }
```

> error: expected : after universal binder, found `<`

A sum has this form since [[sum-body-knows-its-range]]: `∑ j < n, xs[j]`. For "all" and "some" one writes

- `∀ j: ℕ, j < n → xs.entry(j) = 0`. Here `xs[j]` is refused: `j < n` has no name, and what follows the arrow doesn't know it. There are about a hundred of these in `lib/std`, and thirty in the
  [determinant](../docs/library/matrices/5-determinant.hthr).
- `∀ j: ℕ, ∀ low: j < n, xs[j] = 0`, with a name that nobody uses.

[The design of ownership](../docs/language/ownership-k1-design.md) already writes `∀ i < len(nodes). …`.

## Proposal

`∀ j < n, P` is `∀ j: ℕ, ∀ _: j < n, P`, where the elaborator can find `j < n` while it reads `P`. `∃ j < n, P` is `∃ j: ℕ, j < n ∧ P`, and there too `P` may use it.
The same for `<=`. A goal is printed like that as well. A proof stays `λ j low => …`.

Apart from that: should the right side of `j < n → xs[j] = 0` know the left side? For `∧` too, `j < n ∧ xs[j] = 0` is what one writes. Then the first line works as it is.

## Done when

The three functions above are accepted, and the determinant is written with them.
