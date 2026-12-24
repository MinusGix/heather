---
title: filter takes any condition that an if takes
status: open
labels: [design,traits,compiler,stdlib,delam]
area: heather-in-heather
created: 2026-08-07
updated: 2026-12-24
---

`if` takes a condition that is a proposition, and so does `filter`, but only one comparison:

```
fn below(xs: List<u64>, b: u64) → List<u64> { filter(xs, λ a => a < b) }                      // fine
fn between(xs: List<u64>, b, c: u64) → List<u64> { filter(xs, λ a => a < b ∧ b < c) }         // refused
```

The second says "expected: Bool, found: Type". An `if` accepts the same condition. Writing `&&` works, and then the condition has to be translated
in every proof.

The theorem that one wants about `filter` isn't there either: `a` is in `filter(xs, p)` exactly when it is in `xs` and `p(a)` holds. `lib/std/data/list/list.hthr`
has the way from left to right (`filter_member`), and `Bool` in it.

## What is settled (Minus, 2026-08-16)

- In a statement, a relation is a proposition and not a `Bool`. `a < b` has one meaning in programs and proofs.
- Whether it can be tested is separate evidence (`Decide`), which an `if` finds by itself.
- `Bool` is for data, and for when Booleans are the subject.

On 24 December 2026 Minus said it again about finite sets: "ideally we would rarely have to think of the distinction for these obviously decidable props". So it is `a ∈ s` or `s.Has(a)`, and not `s.has(a) = true`
([[finite-set-notation]]). `lib/std` has `= true` 1,970 times in 197 files. [[bool-as-proposition]] sorts them, and
proposes that a test without a proposition can be written as it is in a statement: `h: g.edge(a, b)`.

## What should happen

`filter`, `any`, `count`, `find` and the like accept every condition that `if` accepts, and their theorems speak about the condition: `Mem(a, filter(xs, p)) ↔ Mem(a, xs) ∧ p(a)`.

[[decidable-relations-and-comparison]] owns the classes behind it.

## Done when

`between` checks, and the theorem is in the library and used by `simp` or `ground`.

The text before the move to K1: `git show legacy-final-2026-12:issues/class-ops-prop-vs-bool.md`.
