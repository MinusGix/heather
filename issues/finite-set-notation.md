---
title: "Notation for finite sets: `∈`, `∪`, `∩`, `⊆` and `∑ x ∈ s`"
status: open
labels: [notation,sets]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/finite` has finite sets, multisets and finite maps. The lexer has none of `∈ ∉ ∪ ∩ ⊆ ∅`, and `∑` only
ranges over numbers, `∑ i < n, f(i)`. What one writes today, and what one would like to write:

| Today | Wanted |
|---|---|
| `s.has(a) = true` | `a ∈ s` |
| `s \| t`, `s & t`, `s - t` | `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `s <= t` | `s ⊆ t` |
| `s.sum(λ x => f(x))` | `∑ x ∈ s, f(x)` |
| `FinSet::of([1, 2])` | `[1, 2]`, where a set is expected |

The operators can be fields of `Operator` classes, as `|` is in `Operator::Bits`. `∈` needs two types, like
`Operator::Index`.
`∑ x ∈ s, f(x)` needs what [[big-operator-semantics]] says about bound variables, with a set in place of a bound.

## Decided (Minus, 2026-12-24)

- **All the signs:** `∈ ∉ ∪ ∩ ∖ ⊆` and `∑ x ∈ s, f(x)`.
- **No `{1, 2}`,** since it looks like a block. A set is written like a list, and the type says which it is, as `2` is a natural number or a real one:

  ```heather
  let small: FinSet<ℕ> = [1, 2, 3];
  theorem both: [1, 2] ∪ [2, 3] = ([1, 2, 3]: FinSet<ℕ>)
  ```

  Where nothing says that a set is meant, `[1, 2]` is a list. A class says how a type is made from a list, so maps and multisets can have it too. The previous toolchain had this
  ([[collection-literal-protocol]]). Swift does the same. Other languages have a sign of their own, such as `#{1 2}` in Clojure, and that would be one thing more to learn.
- **`a ∈ s` is a proposition, `s.Has(a)`,** and nobody writes `s.has(a) = true`. This is the rule of 16 August ([[class-ops-prop-vs-bool]]): in a statement, a relation is a proposition, as `a < b` is.
  An `if a ∈ s { … }` finds the test by itself. `s.has(a)` is the test as a `Bool`, for programs that keep the answer as data.

`s.Has(a)` can unfold to `s.has(a) = true`, as `SwissTable::Has` does, so that `ground` decides it as now. `a ∉ s` is `¬(a ∈ s)`, and `ground` should take `s.has(a) = false` for it.

## What is there (2026-12-24)

The language has all of it. `crates/k1-cli/tests/sets.hthr` declares a set and uses every sign, also with the `FinSet` of the library:

```heather
namespace Set<A> {
    fn Has as ∈(s: Set<A>, a: A) → Sort { s.holds(a) }
    fn union as ∪(s, t: Set<A>) → Set<A> { Set { holds: λ a => a ∈ s ∨ a ∈ t } }
    fn Within as ⊆(s, t: Set<A>) → Sort { ∀ a: A, a ∈ s → a ∈ t }
    instance Operator::FromList<Set<A>, A> { from_list := of }
    theorem union_comm(s, t: Set<A>): s ∪ t ⊆ t ∪ s { … }
}
theorem both: [1, 2] ∪ [2, 3] = ([1, 2]: Set<ℕ>) ∪ [2, 3] { Refl() }
```

- A function carries the sign, as for `A * B` and `Aᵀ`, and there is no class for it. So the sign is only another way to write the call, and a theorem about one is about the other.
  The set comes first, so that `a ∈ s` is `s.Has(a)`. `a ∉ s` is `¬(a ∈ s)`.
- `∑ x ∈ s, f(x)` is `s.sum(λ x => f(x))`. Lists, multisets and sets have a `sum`, so it works for them now. Only `FinMap` doesn't fit, since its `f` takes a key and a value.
- For `[1, 2]` there is the class `Operator::FromList`, in `std::data::list::core`. A goal shows `Set::of([1, 2])`, since `[1, 2]` alone would read as a list.

What is left is `lib/std/finite` itself: which functions get the signs, an instance of `Decide<a ∈ s>`, and an instance of `FromList`.

Not there, and nobody asked for it yet: `∀ x ∈ s, P(x)` and `∃ x ∈ s, P(x)`, `∅` (it is `[]`), and `∈` on lists, where `Mem(x, xs)` takes the value first.

## Done when

The files in `lib/std/finite` and `lib/std/graph` use the notation, and `docs/proof-guide.md` lists it.
