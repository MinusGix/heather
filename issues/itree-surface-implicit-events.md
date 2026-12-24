---
title: "Interaction trees: leave out the events, and write ≈"
status: open
thread: Make compiler correctness proofs elegant
labels: [itree,surface,proofs]
area: interaction-trees
created: 2026-11-16
updated: 2026-12-24
---

Operations on interaction trees take the family of events as an explicit first argument, so a sequence can't be read:

```heather
import std::codata::itree::core;
fn two(E: Events, t: ITree<Nat>(E)) → ITree<Nat>(E) {
    ITree::bind(E, t, λ x => ITree::bind(E, t, λ y => Ret(x + y)))
}
```

`Events::linux()` alone stands about 175 times in `lib`. The language can do better today. With `{ E: Events }` in the signature, this checks:

```heather
fn ITree::then<A, B>({ E: Events }, t: ITree<A>(E), h: A → ITree<B>(E)) → ITree<B>(E) { ITree::bind(E, t, h) }
fn two(E: Events, t: ITree<Nat>(E)) → ITree<Nat>(E) { t.then(λ x => t.then(λ y => Ret(x + y))) }
```

## Wanted

1. Make `E` implicit in `lib/std/codata` for `bind`, `map`, `iter`, `translate`, `ITree::Same` and the laws, and the same for `CoTree`, `Bisim` and `Eutt`. All callers in `lib/std/sys/os/linux` change with it.
2. `≈` for `ITree::Same`, `Bisim` and `Eutt`, so that a chain is a `calc`.
3. Moving a claim from one tree to an equal one by `rw` along `≈`, without writing both trees out. [[carrier-respects-as-rewrite-evidence]] and [[rewrite-setoid-sequenced-arguments]] are about rewriting along a relation.

## Done when

The first example is written as `t.bind(λ x => t.map(λ y => x + y))`, and one proof in `lib/std/sys/os/linux/trees` uses `≈` in a `calc`.

The text before the move to K1: `git show legacy-final-2026-12:issues/itree-surface-implicit-events.md`.
