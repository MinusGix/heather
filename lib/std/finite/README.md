# Multisets, finite sets and finite maps

`import std::finite;` brings all of it. The three types answer "what does this data structure hold?":
a sort keeps the *multiset* of a list, a search tree is a *finite map*, and so on.

```heather
import std::finite;

theorem small: ([3, 1, 2, 3]: FinSet<ℕ>) ∪ [5, 1] = [1, 2, 3, 5] { Refl() }

theorem absorb<A: Compare>(s, t: FinSet<A>): s ∪ (s ∩ t) = s {
    FinSet::ext(λ a => by ground(FinSet::has_union(s, s ∩ t, a), FinSet::has_inter(s, t, a)))
}

theorem still_there<A: Compare>(s, t: FinSet<A>, a: A, h: s ⊆ t, m: a ∈ s): a ∈ t { h(a, m) }
```

| File | What is there |
| --- | --- |
| [compare.hthr](compare.hthr) | `Compare`: a type with an order that can be decided. Elements and keys are of such a type |
| [orders.hthr](orders.hthr) | Integers, words, `Bool`, pairs and lists can be compared. `Compare::along(f, …)` compares by a number or a name |
| [sorted.hthr](sorted.hthr) | `xs.count(a)`, `Sorted`, insertion sort, and that a list has one sorted permutation (`List::sort_unique`) |
| [multiset.hthr](multiset.hthr) | `Multiset`: `+`, `-`, `<=`, `size`, `filter`, `image`. `Multiset::of(xs) = Multiset::of(ys)` says that `ys` is a permutation of `xs` |
| [distinct.hthr](distinct.hthr) | Lists in order and without repetitions |
| [set.hthr](set.hthr) | `FinSet`: `∈`, `∪`, `∩`, `∖`, `⊆`, `size`, `filter`, `image`, `all`, `any`, `find`, and induction |
| [entries.hthr](entries.hthr) | Lists of keys with values |
| [map.hthr](map.hthr) | `FinMap`: `get`, `insert`, `remove`, `keep`, `restrict`, `merge`, `map_values`, `keys`, and `tabulate(s, f)` for a function on a set |
| [sum.hthr](sum.hthr) | `∑ x ∈ s, f(x)`, which is `s.sum(f)`, over lists, multisets and sets, for every commutative `+`, and `∏ x ∈ s, f(x)`. `m.sum(f)` for a map |
| [counting.hthr](counting.hthr) | Inclusion and exclusion, sizes of subsets and images, the pigeonhole principle |
| [product.hthr](product.hthr) | Pairs, subsets and lists of length `n` over a set: `m * n`, `2 ^ n` and `m ^ n` of them |
| [examples.hthr](examples.hthr) | What insertion sort, a heap and a search tree mean |

## How to prove something

1. Two of these are equal if they agree at every element: `Multiset::ext` with `count`, `FinSet::ext` with
   `has`, `FinMap::ext` with `get`.
2. Each operation has a theorem that says what it does at one element: `count_add`, `has_union`, `get_insert`, …
3. `by ground(…)` with these theorems does the rest. It decides `&&`, `||`, `!` and `if`, and knows about numbers. Where
   two elements are compared, give it `A.eq_bit(a, b)`.

`grind` isn't enough for membership, and `ground` is, once the instances are named. It can't find them alone:
a rule for every set doesn't work yet for an abstract type ([issue](../../../issues/ground-takes-data-for-proofs.md)). With that repaired, the lists
of theorems above go away, and a separate tactic for membership isn't needed.

For a longer change, use the laws as equations: `rw(FinMap::insert_merge(m, n, k, v))`. In
[examples.hthr](examples.hthr), that is how inserting into a tree is shown to be inserting into its map.

## Why equal, and not only equivalent

Heather's kernel has no quotients. Two ways are left to forget the order of a list, and we tried both on multisets:

- **`≈`**: a multiset is a list, and `xs ≈ ys` says that they are permutations. Nothing has to be sorted, and elements need no order.
  But each function has to come with a proof that it respects `≈`. `rw` takes such a rule for `xs + ys`, and refuses one
  that ends in a plain equation, such as `xs.size() = ys.size()`. A structure that contains a multiset isn't equal to another one when the multisets
  are `≈`, so it needs an `≈` of its own. And for an unknown `f`, `f(xs) = f(ys)` can't be had at all.
- **Canonical forms**: a multiset is a list *in order*, and a set is one in order without repetitions. Then the same elements give the
  same list, `=` is the equality of the kernel, `rw` works everywhere, and nothing has to respect anything.

We chose canonical forms. The price is that elements have to be comparable, and that `of` sorts. Sorting costs something only
when a closed example computes. In a proof, `of(xs)` stays as it is, and `count_of`, `has_of` and `get_of` say what it holds.
The proof that the list is in order is hidden (`∥…∥`), so it never stands in the way of an equation.

Sets have no order of their own to compare elements by, since inclusion is `⊆`. So a set can't be an element of a set, and `s.subsets()` is a list. An instance of `Compare`
that compares the lists of elements would change that.

## Signs

| Written | Is | |
| --- | --- | --- |
| `a ∈ s`, `a ∉ s` | `s.has(a)`, `¬(a ∈ s)` | A test in a program, a statement in a theorem |
| `s ∪ t`, `s ∩ t`, `s ∖ t` | `s.union(t)`, `s.inter(t)`, `s.diff(t)` | `∩` and `∖` bind like `*`, and `∪` like `+` |
| `∀ a ∈ s, P(a)`, `∃ a ∈ s, P(a)` | `∀ a: A, a ∈ s → P(a)`, `∃ a: A, a ∈ s ∧ P(a)` | `h(a, m)` uses the first |
| `s ⊆ t` | `∀ a ∈ s, a ∈ t` | |
| `[1, 2]`, `[]` | `FinSet::of([1, 2])` | Where a set is expected and its type is known. Elsewhere `FinSet::of([1, 2])` |
| `∑ x ∈ s, f(x)` | `s.sum(λ x => f(x))` | Also for lists and multisets |

Multisets have `+`, `-` and `<=`, because they count. Laws that say how a test comes out are equations between tests, so
that `rw` and `ground` can use them: `(s ∪ t).has(a) = (s.has(a) || t.has(a))`.

## What this should replace

New code should use these files. The older ones stay until someone moves what depends on them:

| Older | Instead |
| --- | --- |
| `data/set/finite.hthr` (laws of an abstract finite set, up to `Iff`), `data/set/dec.hthr` | `set.hthr` |
| `algebra/finite_fold.hthr`, sums over a list and over a finite type | `sum.hthr`. For a type with a list `d` of its values it is `d.elems.sum(f)` |
| `occurrences` in `core/perm.hthr` | `List::count` |
| `Sorted` and insertion in `data/vec/sorting.hthr` | `sorted.hthr` |
| the pigeonhole and size theorems in `core/fintype_card.hthr` | `counting.hthr` |

Sums from `0` to `n` live in `std::algebra::ring::sums` (`∑ i < n, f(i)`).

## Where the ideas come from

The three types, and proving equality through `count`, `has` and `get`, follow `Multiset`, `Finset` and `Finmap` in Mathlib, which
has quotients. Sorted lists in their place are known from `finmap` in Mathematical Components. All text and proofs here are our own.
