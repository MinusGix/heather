---
title: Classes and functions of lib/std that exist twice
status: open
labels: [library,cleanup,names]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24: "If you notice things like that where there's a weird design, formatting, missing things, and whatnot, then raise them please." This was after `lib/std` turned out to have two hierarchies of orders
([[one-order-hierarchy]]). These are the others of that kind. The counts are of `lib/std`, from the text without comments.

| What | How often there | Proposed |
|---|---|---|
| **Rings.** `Algebra::Ring`, `Algebra::CommRing` and nine more in `algebra/classes.hthr`, over `=` and without operators | No other file of `lib/` uses them. The tactic in `crates/elab-v2-arena/src/tactics/algebra.rs` reads them, and its tests | Delete the file, the tactic and its tests. `ring` works for `<K: CommRing>` from `algebra/ring/classes.hthr` |
| **Turning and joining equations.** `chain` and `flip`, `path_trans`, `int_chain` and `int_flip`, `same_trans`, `rel_comp_eq`, all beside `trans` and `sym` | 1,859 uses in 111 files. `chain` and `flip` are declared in `core/loop.hthr`, and `chain` again in `crypto/sha2.hthr` | `h.symm` and `h.trans(g)` ([[special-forms-as-declarations]]) |
| **Adding up a list.** `xs.sum(f)`, `sum_map(xs, f)`, `foldr(xs, add, 0)`, `mconcat(op, m, xs)`, `MonoidRel::fold(rel, op, m, xs)` | 138, 63, 89, 4 and 49 | `xs.sum(f)` where there is a `+`, and one fold for other operations: `xs.sum(op)`, as in [the segment tree](../docs/library/seg-tree-after.hthr) |
| **Adding up over a range.** `∑ i < n, f(i)` and `rangeFold(op, u, n, f)` | 126 and 72. The second one only in two files of `algebra` | `∑`, once the theorems about `rangeFold` are said about it |
| **One operation with its laws.** `Monoid<A>(op)` over `=`, `MonoidRel<A>(rel, op)` over any relation | 10 in one file, and 31 in five | One class over the `≈` of the type, `Monoid<A: Setoid>(op)` |
| **Testing `x = y`.** `DecEq<A>` with `eq_dec` and `eq_bit`, `Decide<x = y>`, `DecidableRel<A>(r)` | 11, 116 and 29. `eq_bit` is used 380 times | `Decide<x = y>`, which `if h: x = y` finds. `DecEq` stays for a type where every two values can be tested |

Also seen: 247 of 620 files have no comment at the top.

## The order

The rings first, since only old code is deleted. The equations come with [[one-spelling-pass]], because the same lines change there. Each other row is a task of its own.

## Done when

Each row has one way left, or a reason next to the second one.
