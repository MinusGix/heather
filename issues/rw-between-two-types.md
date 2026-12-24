---
title: rw(h) along ≈ through a function between two types
status: closed
labels: [tactics,rw,setoids]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`rw(h)` with `h: a ≈ b` changes a term only if every part of it has the same `≈` as `a`. Two examples, the first
without any declarations:

```heather
import std::algebra::ring;

theorem t<A: Setoid, B: Setoid>(f: A → B → A, respects: ∀ x, y: A, ∀ u, v: B, x ≈ y → u ≈ v → f(x, u) ≈ f(y, v), a, b: A, c: B, h: a ≈ b): f(a, c) ≈ f(b, c) {
    rw(h);
    A.refl(_)
}
```

> rw can't change `a` to `b` in `f(a, c)`: no theorem says that this respects `≈`.

With a function and a registered theorem, the proof is built and then refused by the kernel:

```heather
fn keep<A, B>(x: A, y: B) → A { x }

theorem keep_congr<A: Setoid, B: Setoid>({ x, x': A }, { y, y': B }, h: x ≈ x', g: y ≈ y'): keep(x, y) ≈ keep(x', y') { h }

register rw keep_congr;

theorem t<A: Setoid, B: Setoid>(a, b: A, c: B, h: a ≈ b): keep(a, c) ≈ keep(b, c) {
    rw(h);
    A.refl(_)
}
```

> K1 rejected declaration

## Done

2026-12-24: both examples check, and `rw(h)` changes `A` in `A.mul(C)` for three sizes, `B` in `A.mul(B.mul(D))`, and `c` in `c * A` (tried with the
matrices of `docs/library/matrices`). The tests are in `crates/k1-cli/tests/goals.hthr`.

- `rw` kept one `≈`, that of the rule, and took its `refl` for a part that stays the same, whatever type it had. Now each part has the `≈` of its own
  type. The theorem that is applied says which one it is, or the goal does.
- `rw(Matrix::mul_assoc)`, without saying which matrices, failed too. To find the place, `rw` compared the left side with each part of the goal. A struct with
  one field, such as `Matrix`, computes to almost anything, so it took parts of another type, or left an equation open that nothing answered later. Now a place has to
  have the right type and leave nothing open, and calls of the function that the rule names come first.

## Who needs it

- Matrices ([design](../docs/library/matrices-design.md)). In `A * C ≈ B * C` with sizes `m × n` and `n × p` there are three types.
  Also `c * A` with a number `c`.
- Everything that goes from one type with a `≈` to another: polynomials at a point, limits, `dot(x, y)`.

The toolchain before K1 could do it: [[rewrite-setoid-heterogeneous]].
