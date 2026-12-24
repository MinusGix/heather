---
title: "`ground` doesn't use `A ∨ B → C` when `B` is plainly true"
status: open
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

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

A premise with a negation in it isn't used either, when it isn't the whole premise:

```heather
theorem alone(D, S: Sort, no: D → Void, h: (D → Void) → S): S { by ground(no, h) }                      // proved
theorem part(D, S, R: Sort, r: R, no: D → Void, h: R ∧ (D → Void) → S): S { by ground(r, no, h) }       // can't prove `S`
```

`mem_strike` in `lib/std/number/sieve.hthr` has this form: `Mem(q, rest) ∧ ¬(p ∣ q) → Mem(q, strike(p, rest))`.

## Done when

`in_either` and `in_same` are one `by ground` each, and `part` is proved.
