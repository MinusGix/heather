---
title: `x / y` mod any prime, and `positivity` in a field without an order
status: open
labels: [tactics,classes,mathematics]
area: language
milestone: [math-number-theory]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr). `Field` there gives `x⁻¹` and `x / y` in every field where a number is zero or it isn't, and
`x / y * y ≈ x` is `by ring`. For the numbers mod a given prime it works with an instance:

```heather
inst fn seven → Field<Mod(7)> { Mod::field(Prime::by_test(Refl())) }
theorem in_seven(x, y: Mod(7), h: ¬(y = 0)): x / y * y = x { by ring }
```

For any prime it doesn't, because the instance needs `h: Prime(p)`:

```heather
theorem local({ p: ℕ }, h: Prime(p), x, y: Mod(p), some: ¬(y = 0)): 0 = 0 {
    let F: Field<Mod(p)> := Mod::field(h);
    have s: y * y⁻¹ = 1 := by ring;   // no class gives `⁻¹` a meaning for `Mod(p)`
    Refl()
}
```

`F.inv(y)` works there, and so does a parameter `F: Field<Mod(p)>`. So a `let` with an instance of a class should count as one, as a parameter does. In a
theorem's statement the parameter is the only way today. An instance with a condition, found from the scope as `x⁻¹` finds its own, would be better still:
`inst fn at(implicit p: ℕ, implicit h: Prime(p)) → Field<Mod(p)>` is accepted, but never used.

The second gap is `positivity` in a field without an order. It uses a fact from the scope, but knows nothing about operations:

```heather
theorem product<K: Field>(x, y: K, hx: ¬(x ≈ 0), hy: ¬(y ≈ 0)): (x * y)⁻¹ ≈ x⁻¹ * y⁻¹ { by ring }
// positivity proves `0 < x`, … in an ordered ring, and this is `¬(x * y ≈ 0)`
```

With `hxy: ¬(x * y ≈ 0)` in scope `ring` proves it. `register positivity` could accept theorems that end in `¬(… ≈ 0)`.

`Field` is a class of its own next to `OrderedField`, and neither extends the other. The inverse of a real number is computed from its distance to zero, which `x < 0 ∨ 0 < x`
contains and `¬(x ≈ 0)` doesn't. Whether the name and the place are right is question 183 in [questions](../docs/questions.md).

## Done when

`local` and `product` check, and a theorem can say `x / y` for `x, y: Mod(p)` with `h: Prime(p)` in scope.
