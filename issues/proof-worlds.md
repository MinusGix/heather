---
title: "within: a block that works inside a double negation, a truncation or \"from some point on\""
status: open
labels: [frontend, syntax, elaboration, stdlib, proofs, design, lost-in-cutover]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-23
updated: 2026-12-24
---

A block that works inside a double negation, a truncation, or "for all large enough `n`" and hands out an ordinary proof at its end. The previous toolchain had it as `within`. Today the word is an unknown name:

```heather
within Dne { let h <- Dne::em(P); match h { Inl(p) => a(p), Inr(np) => b(np) } }
// error: unknown name `within`
```

The old library used it in 26 files (the audit of 2026-12-24 counts 51 with other spellings), mostly as `within Squash`.

The library behind it is here (`lib/std/core/world.hthr`): `Dne` with `Dne::em` and `Stable`, `Trunc` with `SquashOut`, and `Eventually` with `Directed`. Without the block one writes `Dne::bind(m, λ x => …)`, `Eventually::both(a, b, d)` and the exit by hand, as `lib/std/analysis/continuous.hthr` does.

## What `within` did

- `within W { … }` ran `let x <- e;` in `W`, wrapped the last expression, and left the world if the goal allowed it (a decidable or stable proposition).
- `within W for n { … }` did the same pointwise. For `Eventually<Nat>`, two facts that hold from different points on were used together at one `n`, and the block found the common point.

The design is `docs/language/proof-worlds-design.md`, the old lowering `git show legacy-final-2026-12:crates/syntax/src/within.rs`, and its tests `git show legacy-final-2026-12:lib/_tests/std/core/world_tests.hthr`.

## Uses that were waiting for it

- **Analysis:** `Eventually` over two indices at once (Cauchy sequences, double limits), over positive rationals going down (ε and δ), and over products of orders. A world for "up to every error": from `lhs <= rhs + 2^-m` for all `m` to `lhs <= rhs`, so that a proof can split its error budget over its steps.
- **Machine proofs:** a sequence of instructions whose conditions change at each step. That needs a bind with three indices, `M(P, Q, A) → (A → M(Q, R, B)) → M(P, R, B)`, and a rule that carries along the registers and memory that a step doesn't touch.
- **Room and budgets:** "there is enough stack from some size on" is `Eventually` over `<=`, and an allocation budget adds up along a sequence.
- **Agreement of infinite runs** is [[proof-worlds-paco-bisim]].

## Done when

The example checks, one proof in `lib/std/analysis` uses the block for `Eventually`, and a goal that can't leave the world gets a message that says so.

The text before the move to K1: `git show legacy-final-2026-12:issues/proof-worlds.md`.
