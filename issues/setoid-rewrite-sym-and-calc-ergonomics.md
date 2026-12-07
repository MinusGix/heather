---
title: rewrite/calc: setoid `≈` ergonomics (reverse step, auto `rel_refl`, `calc` block rewrites)
status: closed
labels: [tactics,elab,ergonomics,setoid]
area: tactics
created: 2026-12-07
updated: 2026-12-07
---

Dogfooding `View<A, out V>` over pointwise setoid models (`MapModel`, `SetModel`,
`BagModel` in `lib/_tests/std/data/view_prototype_tests.hthr`) showed that
setoid `rewrite` along `≈` already works cleanly via `Equivalence`, `Respects2`,
and `PreservesRelation`, but three small ergonomic gaps create noise compared to
propositional `=`:

1. **No uniform reverse-direction rewrite for `≈`:** `sym(h)` only accepts
   propositional `=`, so reversing a setoid step requires spelling the carrier's
   symmetry theorem (`SetModel::same_sym(h)`). Either a setoid-aware `sym` (or
   `rel_sym` / `rewrite(<- h, ...)` direction) should work via `Symmetric<A>(R)`.
2. **Trailing `rewrite h;` does not auto-close with `Equivalence::rel_refl`:**
   For propositional `=`, ending a block with `rewrite h1, h2;` automatically
   closes by `refl`. For setoid `≈`, ending with `rewrite h1, h2;` requires an
   explicit trailing `MapModel::same_refl(...)` / `BagModel::same_refl(...)`
   even though `Equivalence<A>(R)` is already resolved for the rewrite.
3. **Block-statement `rewrite` inside a `calc` step:** Writing
   `≈ rhs := { rewrite h; ... }` inside a `calc` chain fails with
   `rewrite(h, …, e) needs an expected type`, forcing the inline expression form
   `rewrite(h, SetModel::same_refl(...))` instead.

## Done when

- Ending a block with `rewrite h;` on a reflexive relation goal (`a ≈ a`)
  auto-closes via `Reflexive::rel_refl` / `Equivalence::rel_refl`.
- Reversing a setoid step works cleanly without naming `Carrier::same_sym`
  (e.g. setoid-aware `sym(h)` inside `rewrite` or `<- h` direction syntax).
- `calc` steps check block-statement `rewrite h;` against the step's expected
  relation type (`lhs ≈ rhs`).
- Covered by regression tests on `SetModel` / `MapModel` / `BagModel` in
  `lib/_tests/std/data/view_prototype_tests.hthr`.
