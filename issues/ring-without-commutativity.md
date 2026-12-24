---
title: ring where a * b and b * a differ
status: open
labels: [tactics,ring]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::algebra::ring;

theorem t<R: Ring>(a, b: R): (a + b) * (a - b) ≈ a * a - a * b + b * a - b * b { by ring }
```

> ring expected a Id

`by ring` works in a `CommRing`. Matrices of size `n × n` are a ring where `a * b` and `b * a` differ, and nothing proves such an
equation there except single steps with `add_mul` and `mul_assoc`. The message doesn't say that the missing piece is `mul_comm`.

The normal form is a sum of products where each product is a list of factors in the order in which they stand. That is simpler than
the one for `CommRing`, since nothing inside a product moves. `h: a * b ≈ 1` as a fact would also be useful: `c * a * b ≈ c`.

The same for `*` of matrices with different sizes can't come from a ring. There, `rw` and the theorems have to do ([[rw-between-two-types]]).

Next to this: [[ring-in-a-commutative-monoid]], which is about `+` alone.

## Done when

The theorem above checks for every `Ring`, or the message says that `ring` needs `a * b ≈ b * a`.
