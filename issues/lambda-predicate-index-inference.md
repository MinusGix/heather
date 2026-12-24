---
title: Infer an anonymous predicate index from a subtype representation argument
status: closed
labels: [elaboration,inference,subtypes]
area: language
created: 2026-09-05
updated: 2026-12-24
---

The packaged subtype showcase checks with the named predicate
`Positive(n: Nat) → Type { 0 < n }` as its `SubtypeRepr` index.
Replacing the result index of `positive_repr` by `λ n => 0 < n` makes
`lift_binary(positive_repr(), add, positive_add_closed, x, y)` fail to infer
its implicit argument `P`. The representation module itself still checks.

Reproducer: `docs/showcase/lift_positive.hthr`, replacing
`SubtypeRepr<Nat, PositiveNat>(Positive)` by
`SubtypeRepr<Nat, PositiveNat>(λ n => 0 < n)`.

Infer the already supplied predicate from the representation argument rather
than guessing a predicate from the carrier or arithmetic goal. Preserve scope
under lambda binders and relevant evidence, and retain refusal of inconsistent
indices. The named predicate is the current checked workaround.

Related: [[relational-index-inference-from-goals]],
[[subtype-transfer-and-evidence]].

## Log

- 2026-12-24: Closed: done. A predicate given as a function is found from the expected type. Program checked 2026-12-24: a value built at a type indexed by `|n| 0 < n`, with the predicate left out at the constructor
- 2026-12-24: Closed: done. A predicate given as a function is found from an argument. Program checked 2026-12-24: `fn lift({P: Nat → Sort}, x: Sub(P))` called as `lift(x)` with `x: Sub(|n| 0 < n)`
