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
- **`a ∈ s` is a proposition,** and nobody writes `s.has(a) = true`. It stands for that same term, since a test may stand where a proposition is expected ([[bool-as-proposition]], question 407). There is no `s.Has(a)`.
  An `if a ∈ s { … }` finds the test by itself. `s.has(a)` is the test as a `Bool`, for programs that keep the answer as data.

`a ∉ s` is `¬(a ∈ s)`, and `ground` should take `s.has(a) = false` for it. It fails on that today where it is half of a premise ([[ground-premises-that-are-true]]).

## Proposal: the functions carry the signs

From the notation thread, which owns the lexer, the parser and how goals are shown, with the answers of the thread that owns `lib/std/finite`. A function can carry a sign already, as
`fn transpose as ᵀ(A: …)` does in `lib/std/linear/matrix.hthr`. So no class `Member` or `Sets` is needed:

```heather
namespace FinSet<A: Compare> {
    fn has as ∈(s: FinSet<A>, a: A) → Bool { s.elems.has(a) }     // `a ∈ s` is `s.has(a)`: the set comes first, as in every method
    fn union as ∪(s, t: FinSet<A>) → FinSet<A> { … }
    fn inter as ∩(s, t: FinSet<A>) → FinSet<A> { … }
    fn diff as ∖(s, t: FinSet<A>) → FinSet<A> { … }
    fn le as ⊆(s, t: FinSet<A>) → Sort { … }
}
```

- **`∈` belongs to `has`, the test.** There is no `Has`. Where a proposition is expected, `a ∈ s` is `s.has(a) = true` ([[bool-as-proposition]]). In a program, `s.filter(λ a => a ∈ t)` needs no second name.
  Until that is built, `a ∈ s = true` would be the term, so the two belong together.
- **`a ∉ s`** is `¬(a ∈ s)`, as a proposition. The laws that say `s.has(a) = false` today become `a ∉ s`, and for them `ground` has to take either ([[ground-premises-that-are-true]]).
- **`∑ x ∈ s, f(x)`** is `s.sum(λ x => f(x))`, and `∏` is `s.prod(…)`: whatever `sum` belongs to the type of `s`. `FinSet` and `Multiset` have it. The `sum` of a `FinMap` takes the key and the value, so it has no sign.
- **`∩` and `∖` bind like `*`, `∪` like `+`, and `∈` and `⊆` like `=`,** as in Lean.
- **`|`, `&`, `-` and `<=` on `FinSet` go away** when the signs are there, so there is one way to write each. `Multiset` keeps `+`, `-` and `<=`, since they count.
- **Maps don't get `∈` now.** `lib/std/finite` asks for a key with `m.get(k)`, and nothing there needs more.
- **For lists,** `a ∈ xs` is `Mem(a, xs)`, where the element comes first ([[list-membership-notation]]). So a sign has to know which argument is which.
- **Only `[1, 2]` for a set needs a class:** `class Operator::FromList<S: Sort, A: Sort> { from_list: List<A> → S }`, with an instance by `FinSet::of`, and one for multisets.

Then `lib/std/finite` and `lib/std/graph` change, about 149 places with `= true` or `= false`. The session that wrote them does it. The terms stay the same, so the proofs should too.

## What is there (2026-12-24)

The language has all of it, as proposed here. `crates/k1-cli/tests/sets.hthr` declares types of its own and uses every sign.

- `∈` can belong to a test or to a proposition. The set is the first value whose type has a name, so `fn Mem as ∈<A>(x: A, xs: List<A>)` works, and `x ∈ xs` is there for lists.
- Goals show the signs, and `Set::of([1, 2])` for a set made from a list, since `[1, 2]` alone would read as a list.
- `Operator::FromList` is in `std::data::list::core`. `[1, 2] ⊆ [1]` says that nothing tells what is meant, and asks for a type.
- `if a ∈ s && b ∉ s` finds its test for a proposition with a `Decide` instance. For a test one writes `!(b ∈ s)`.

`lib/std/finite` and `lib/std/graph` use it, and the signs replace `|`, `&`, `-`, `⊕` and `<=` on `FinSet`. The proofs stayed as they were, except where
`s.has(a) = false` became `a ∉ s`, which is another statement, and in the second branch of an `if` ([[bool-as-proposition]]).

- `<=` for sets is left in one place, an instance in `lib/std/graph/solve.hthr`. `Monotone(f)` and `Domain` ask for it, until there is one hierarchy of orders ([[one-order-hierarchy]]).
- `s ⊕ t` is gone. Nothing used it.
- Equations between tests keep `has`, as in `(s ∪ t).has(a) = (s.has(a) || t.has(a))`.

What is left: `[x]` as the first argument of a call ([[set-literal-as-first-argument]]), and `[]` in an arm of a `match` ([[set-literal-in-a-match-arm]]).

## Done when

The files in `lib/std/finite` and `lib/std/graph` use the notation, and `docs/proof-guide.md` lists it.
