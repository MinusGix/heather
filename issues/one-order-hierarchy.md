---
title: One hierarchy of orders, by type: Preorder, PartialOrder, LinearOrder
status: open
labels: [library,classes,design]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24, on `class Domain<L: Operator::Order>` in `lib/std/graph/solve.hthr`: "Do we have a proper order typeclass hierarchy?" No. There are two, and nothing connects them.

**By type.** `x <= y` works, and `K.le_trans(h, g)` finds the law.

| Class | What it has |
|---|---|
| `Operator::Order` | the signs `<` and `<=`, and no laws |
| `Order` in `algebra/order.hthr` | the laws of a *linear* order, one that the real numbers have too. Its name says less than it asks |
| `Compare` | `Order`, and one can test it. 321 uses in 57 files |
| `Max` | `Order` with a largest of two |

**By relation.** `Preorder<A>(r)`, `PartialOrder<A>(r)`, `LinearOrder<A>(r)`, `PartialOrderRel<A>(same, le)`, and six classes for lattices, in `lib/std/order`. The relation is an
argument, so there is no `<=`, and a proof reads `d.le_preorder.rel_trans(x, y, z, h, g)`. No file outside `lib/std/order` uses the lattices.

What is missing is a partial order by type. Sets with `⊆`, multisets and tables have `<=`, and no class says that it is transitive. So `Domain` asks for `le_refl` and `le_trans` itself, and `Joined`
in `lib/std/graph/flow.hthr` is a lattice made again.

## Proposed

One hierarchy by type. The first three names are also those of Mathlib:

```heather
class Preorder<A> {
    le as <=: A → A → Sort,
    le_refl: ∀ x: A, x <= x,
    le_trans: ∀ { x, y, z: A }, x <= y → y <= z → x <= z,
}

// Sets with `⊆` are one, and nobody says that of two sets one is in the other.
class PartialOrder<A: Setoid> extends Preorder<A> {
    le_antisymm: ∀ { x, y: A }, x <= y → y <= x → x ≈ y,
}

// What `Order` is today, with `<`.
class LinearOrder<A: Setoid> { … }
inst fn LinearOrder::partial<A: LinearOrder> → PartialOrder<A> { … }

class Join<A: PartialOrder> { join as ⊔: A → A → A, le_join_left: …, le_join_right: …, join_le: … }
class Meet<A: PartialOrder> { meet as ⊓: A → A → A, … }
class Bottom<A: PartialOrder> { bottom as ⊥: A, bottom_le: ∀ x: A, bottom <= x }
```

Then `solve` asks for `<L: Preorder>` and a test of `<=`, and `flow` for `<L: Join + Bottom>`:

```heather
theorem solve_le<L: Preorder>({ f: L → L }, mono: Monotone(f), …)
```

- `LinearOrder` gives a `PartialOrder` by an instance and doesn't extend it. So the instances of today's `Order` stay as they are, and nobody has to prove `le_refl` for `Nat` again.
- `Monotone(f)` asks for two preorders.
- The classes by relation stay for relations that aren't *the* order of a type, such as `∣` on `ℕ` or an order turned around. They move into a namespace, `Relation::Preorder<A>(r)`, and
  an instance leads there from `<=`.
- `lib/std/order/lattice.hthr`, `fixpoint.hthr` and `galois.hthr` are rewritten over the new classes. `solve` and the fixed points of `fixpoint.hthr` then are about the same thing.

`⊥` is also a name for `False`. If a class can't have it, `bottom` stays a word.

Minus agreed on 2026-12-24: "One hierarchy by type is good."

## How far it is

- [x] `Preorder` and `PartialOrder` by type, in `lib/std/algebra/order.hthr`. Every `Order` gives a `PartialOrder`. Sets and multisets are partial orders.
- [x] `JoinSemilattice`, `MeetSemilattice`, `OrderBottom` and `OrderTop` in `lib/std/order/semilattice.hthr`. `Domain` and `Joined` are gone. The names are longer than
  proposed above, because `Join` is a constructor in `lib/std/tactic/bv`.
- [x] `settle` in `lib/std/order/fixpoint.hthr`, for every preorder that can be tested. `Fintype::settle_fixed` says how many steps are enough for a type with finitely many values.
- [x] `lib/std/order/galois.hthr` over these classes.
- [x] The classes by relation are `Relation::Preorder<A>(r)` and so on.
- [ ] `⊔` and `⊓` for `join` and `meet` ([[append-and-other-operators-k1]]).
- [ ] `calc` along `<=` in every preorder.
- [ ] `lib/std/order/lattice.hthr`, lattices by relation. Nothing uses them. Two things in it have no counterpart: the order that a commutative operation with `x ⊓ x = x` makes, and the
  componentwise order of pairs. `<=` on pairs already is the order of a dictionary, so the second one needs a type of its own or stays a relation.
- [ ] `Order` becomes `LinearOrder`. `crates/elab-v2-arena/src/tactics/ordered.rs` knows the old name.

`PartialOrder` also says that `x ≈ y` gives `x <= y`. That doesn't follow from the other laws.

[[mathematical-order-hierarchy]] and [[lattice-structure-api]] decided on classes by relation, before the operators of a class existed.

## Done when

`Domain` and `Joined` are gone, a theorem about every partial order writes `x <= y` and `A.le_trans(h, g)`, and `lib/std` has one class for each of these words.
