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
- **`a ∈ s` is a proposition,** and nobody writes `s.has(a) = true`. It stands for that same term, since a test may stand where a proposition is expected ([[bool-as-proposition]], question 407). There is no `s.Has(a)`.
  An `if a ∈ s { … }` finds the test by itself. `s.has(a)` is the test as a `Bool`, for programs that keep the answer as data.

`a ∉ s` is `¬(a ∈ s)`, and `ground` should take `s.has(a) = false` for it. It fails on that today where it is half of a premise ([[ground-premises-that-are-true]]).

## Proposal: the classes behind the signs

For the notation thread, which owns the lexer, the parser and how goals are shown. The names can change. These would stand in `lib/std/num/operators.hthr`, beside `Operator::Bits` and
`Operator::Index`:

```heather
// `x ∈ s`. `x ∉ s` is `¬(x ∈ s)`.
class Member<S: Sort, A: Sort>: Sort(1) { member: S → A → Sort }

// `s ∪ t`, `s ∩ t`, `s ∖ t` and `s ⊆ t`.
class Sets<S: Sort>: Sort(1) {
    union: S → S → S,
    inter: S → S → S,
    diff: S → S → S,
    within: S → S → Sort,
}

// `[x, y]` where an `S` is expected, and `S` isn't `List`.
class FromList<S: Sort, A: Sort> { of: List<A> → S }
```

- The instances for finite sets are `member := λ s a => s.has(a) = true` and functions that exist. So `a ∈ s` unfolds to `s.has(a) = true`. For lists
  `member` is `Mem`, and for maps `a ∈ m` says that `a` is a key. The classes and these instances were checked on 24 December, without the signs.
- `∩` and `∖` bind like `*`, `∪` like `+`, and `∈` and `⊆` like `=`, as in Lean.
- `∑ x ∈ s, f(x)` is `s.sum(λ x => f(x))`.
- `|`, `&`, `-` and `<=` on finite sets go away when the signs are there, so that there is one spelling.
- Then `lib/std/finite` and `lib/std/graph` change, about 149 places with `= true` or `= false`. The session that wrote them does it. The terms stay the same, so the proofs should too.

## Done when

The files in `lib/std/finite` and `lib/std/graph` use the notation, and `docs/proof-guide.md` lists it.
