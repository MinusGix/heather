---
title: `∀ { a: A }, …` is only read in a field
status: open
labels: [parser,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

An implicit variable after `∀` is read in a field of a structure and nowhere else:

```heather
import std::core;

struct S { h: ∀ { a: ℕ }, a = a }

fn f(h: ∀ { a: ℕ }, a = a) → ℕ { 0 }
```

> 5:11: error: expected identifier, found `{`

The same comes up for `fn P → Sort { ∀ { a: ℕ }, a = a }`. In the field it works, and the law can then be used as `h(proof)`.

I met it in [5-determinant.hthr](../docs/library/matrices/5-determinant.hthr): `Alternating` has a field `congr: ∀ { A, B: Matrix<K, m, n> }, A ≈ B → D(A) ≈ D(B)`, and a function that builds an `Alternating` can't take the same thing as an argument. It takes `∀ A, B: …` and passes `λ A B h => congr(A, B, h)`.

**Done when** the example checks, or the message says that an implicit variable is only possible in a field.
