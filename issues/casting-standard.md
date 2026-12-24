---
title: "↑n: the step to a larger number type"
status: closed
labels: [design, elaboration, numerals, tactics, lost-in-cutover]
area: language
created: 2026-10-30
updated: 2026-12-24
milestone: [none]
---

Numbers of different kinds don't mix without a word, and that is right: `n + i` with `n: Nat` and `i: Int` is an error.
But the word is missing. `↑n` was an explicit step to the larger type, with the type found from the place:

```heather
import std::core; import std::num; import std::algebra;
fn f(n: Nat, i: Int) → Int { i + ↑n }
```

```
error: unknown name `↑`
```

Today one writes `OfNat(n)` for an `Int`, `K.of_nat(n)` in a class, and other names for the rest. The class
`Cast` is still in `lib/std/algebra/morphism.hthr`, without instances.

## Decided by Minus, 2026-10-30

The design is `docs/language/casting-design.md`.

- The step is always written, as `↑`. Its target is inferred. Nothing is converted silently.
- Only maps that lose nothing: `Nat → Int → Rat → CReal`, `Int → Dyadic → Rat`, a word to a wider word.
- The shortest path of such steps is taken. Two shortest paths are an error that names both.
- `OfNat(n)` is what `Nat → Int` means. A map between two classes is a value that one passes, so there are no
  classes such as "ordered field with a map from `Int`".
- The arithmetic tactics see through these maps ([[cast-carrier-reader]]).

New since then: in a class, `↑n` with `n: Nat` is `K.of_nat(n)`, the function that numerals use
([class-notation-design.md](../docs/language/class-notation-design.md)).

## From the audit of 2026-12-24

- Eight files of the old library used `↑`, and three `cast<B>(e)`, for a target that nothing else says. The second isn't needed: write `(↑e: B)`.
- The search for the shortest path is `git show legacy-final-2026-12:crates/elab/src/dispatch/cast.rs`.

## Done when

- `i + ↑n` and `(↑n: Rat)` check, and so does `↑n` in a theorem about every `K: Ring`.
- `(↑a: Mod(n)) ^ k = ↑(a ^ k)` checks, with `Mod::of_nat` behind it.
- Goals print `↑n`.
- `i + n` says that `n` is a `Nat` and suggests `↑n`.

The text before the move to K1: `git show legacy-final-2026-12:issues/casting-standard.md`.

## Log

- 2026-12-24: A second use, from the [design for matrices](../docs/library/matrices-design.md): `↑A` from `Matrix<K, m + n, 2>` to `Matrix<K, n + m, 2>`, where `omega` proves the sizes equal. The value is `Matrix { entry: A.entry }`, so an entry of `↑A` computes to the entry of `A`, which it doesn't after `rw(add_comm(n, m)); A`. Question 235 asks Minus.
- 2026-12-24: Minus finds `Mod::of_nat` ugly in `lib/std/number/rsa.hthr`. Question 411 in the surface plan: may `↑a` go to `Mod(n)` too? It loses something, but in a semiring `↑n` is `K.of_nat(n)` already.
- 2026-12-24: Minus agreed to question 411: `↑a` works for `Mod(n)`, as for every semiring. It is the one step that loses something, and in a class `↑n` meant `K.of_nat(n)` already.
- 2026-12-24: Built, as [section 18 of the design](../docs/language/casting-design.md) says: `crates/elab-v2-arena/src/cast.rs`, with tests in `crates/k1-cli/tests/casts.hthr` and `casts.rs`. `lib/std/number` uses it for `Mod(n)`. The class `Cast` is gone. Goals print it, and with it the operators of every type that has an instance, so `Mod::mul(x, y)` is shown as `x * y`.
- Left for the [spelling pass](../docs/library/spelling-pass.md): `K.of_nat(n)`, `OfNat(n)` and `ofInt(i)` in the rest of `lib/`. Tactics that look through the steps: [[cast-carrier-reader]].
