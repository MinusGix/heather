---
title: "One order hierarchy for carriers at Type and at Type<1>"
status: open
labels: [stdlib,mathematics,order,design,classes]
area: mathematics
milestone: [math-order-fixpoints,math-classes]
created: 2026-11-10
updated: 2026-12-23
---

The open sets of a space form an ordered type one universe up: an open set is
a predicate, so its type is `Sort(1)` and not `Sort`. So the library has two
order hierarchies. `lib/std/order/order.hthr` and `lattice.hthr` have
`Preorder`, `PartialOrder` and the lattice classes for small types.
`lib/std/topology/locale/frame.hthr` has `Preorder1`, `FiniteMeets` and
`SupLattice` for `A: Sort(1)`. A theorem about meets is proved twice, and a
Galois connection between a frame and a small lattice can't be stated.

Minus, 2026-11-10: "We should unify the order hierarchy ideally, may need
language bits but that's fine."

The language part is there now. This checks today:

```heather
class P.[u]<A: Sort(u)>(le: A → A → Sort): Sort(max(1, u)) { r: (x: A) → le(x, x) }
fn a() → P<Nat>(λ x y => x = y) { ⟨λ x => Refl()⟩ }
fn b() → P<Sort>(λ x y => x → y) { ⟨λ x h => h⟩ }
```

## To decide, for Minus to review

- Do frames keep `≤` alone, or also an equality `≈` that means both
  directions? `lattice.hthr` has both, with antisymmetry into `≈`
  (`docs/library/lattice-structure-design.md`).
- Do joins over any index type (`sup: (I: Sort) → (I → A) → A`) sit above the
  two-element joins in the same hierarchy?

## Done when

`frame.hthr` uses the classes of `order.hthr` and `lattice.hthr`, and
`Preorder1` is gone. `nucleus.hthr` then cites the closure operators of
[[galois-connections-and-checked-fixpoints]].

This is a change to the shape of the classes, so Minus merges it.

The text before the move to K1: `git show legacy-final-2026-12:issues/order-hierarchy-across-universes.md`.
