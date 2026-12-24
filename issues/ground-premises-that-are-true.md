---
title: "`ground` doesn't use `A ∧ ¬B → C` when it knows `A` and `¬B`, nor `A ∨ B → C` when `B` is plainly true"
status: closed
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

## Two small examples

For the thread on checking speed, which has `ground`. Both are tried on 2026-12-24, and in both `ground` knows the two halves of the premise:

```heather
theorem one(P, Q, U: Sort, h: P ∧ ¬Q → U, p: P, n: ¬Q): U { by ground(h, p, n) }                                               // can't prove `U`
theorem two(p, q, u: Bool, h: u = true ↔ p = true ∧ ¬(q = true), r: p = true, n: q = false): u = true { by ground(h, r, n) }   // can't prove `Empty`
```

With two arrows, `P → ¬Q → U`, the first is proved. With `q = false` in the place of `¬(q = true)`, the second is.

`two` is in the way of the law that one would like to write for the difference of two sets, `a ∈ s ∖ t ↔ a ∈ s ∧ a ∉ t`. In a trial, the same form of law for union, intersection and a single element was enough for `ground` in
all of `lib/std/finite`. The one for the difference failed in 3 laws of `set.hthr` and in 5 proofs of `counting.hthr`, `product.hthr` and `lib/std/graph/solve.hthr` (72eb3486 on `claude/finite`, which isn't merged). A test may soon
stand as a proposition ([[bool-as-proposition]]), and then `¬q` is `¬(q = true)`, so this comes up more often. `mem_strike` in `lib/std/number/sieve.hthr` is of this kind too: `Mem(q, rest) ∧ ¬(p ∣ q) → Mem(q, strike(p, rest))`.

## Other premises

A hypothesis with a disjunction or a conjunction as its premise isn't used, though one part of that premise is true by itself:

```heather
theorem t({ a, b: ℕ }, { P: Sort }, h: a = b ∨ b = b → P): P { by ground(h) }
```

It stops with `a == b ∨ b == b -> P` among the facts. The same goes for a conjunction with a true part, `b = b ∧ Q → P` where `Q` is known, and for `¬(A ∧ B)` and
`¬(A ∨ B)`, which are functions to `Empty`.

An equation between classes gives such premises every time. `UnionFind::union_joins` says

    a2 = j2 ↔ a = j ∨ (a = a ∧ j = b) ∨ (a = b ∧ j = a)

and `ground` could do both cases of `UfImage::right_join` with it. They are written by hand now, in `in_either` and `in_same` of `lib/std/data/uf/explain.hthr`.
`Trie::Pruned` in `lib/std/data/map/trie.hthr` is written with two arrows in place of a `¬(A ∧ B)` for the same reason.

## Done when

`in_either` and `in_same` are one `by ground` each, and `one` and `two` are proved.

A premise about a value of `Unit` is [[ground-one-value-of-unit]].

## Log

- 2026-12-24: Done. A condition is opened up like a fact before `ground` looks for it, so `¬q` in it is the same as the fact `¬q`. And `ground` makes `¬(p ∧ q)`, `¬(p ∨ q)` and `¬¬p` from what is known about the parts (`refuted` in `crates/elab-v2-arena/src/tactics/ground.rs`). `one`, `two`, `in_either` and `in_same` are one `by ground` each. The laws of difference on `claude/finite` weren't tried again. `Sound::carries` in lib/x86 takes 0.3 million steps and took 8.3.
