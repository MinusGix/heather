---
title: A structure's parameters can't be implicit
status: open
labels: [elaborator,language]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
struct S({ n: ℕ }, x: Mod(n)) { ok: x = x }

theorem use({ n: ℕ }, x: Mod(n), h: S(x)): x = x { h.ok }
// type mismatch. expected: Nat, found: Mod(n)
```

A function returning a `Sort` can have them, but then its proofs lose the name, and with it the methods:

```heather
fn P({ n: ℕ }, x: Mod(n)) → Sort { ∃ y: Mod(n), x * y = 1 }
theorem P::same({ n: ℕ }, { x: Mod(n) }, h: P(x)): P(x) { h }
theorem use({ n: ℕ }, { x: Mod(n) }, g: P(x)): P(x) { g.same }
// unknown field or method `same` on `Exists`
```

So `Invertible(x)` in `lib/std/number/units.hthr` is written `Invertible::cancel(h, same)` where `Prime` has `h.divides_mul(g)`, and `MontgomeryWords(w, n, inverse)` names its width.

## Done when

`S(x)` works, and a method on `P` is found before `P` is unfolded.
