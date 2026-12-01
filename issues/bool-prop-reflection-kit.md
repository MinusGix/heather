---
title: Prop/Bool reflection kit and derived decidable equality (`generate decidable_eq`)
status: closed
labels: [stdlib,tactics,metaprogramming,decidability,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-30
updated: 2026-12-01
---

Executable checkers and compilers compute in `Bool` (`same`, `&&`, `||`, `!`,
`all_bit`, `any_bit`, `member`), while soundness proofs live in `Type` (`=`,
`∧`, `∨`, `¬`, `∀`, `∃`, `Mem`). Every new AST or state type (`Step`, `Mode`,
`VEnt`, `Role`, `Shape` in `lib/lang/ownership/`, plus IR/x86 types) currently
hand-writes the same boilerplate: `T::same`, `same_self`, `same_sound`,
`nat_same_ne`, `list_all_bit_mem`, `list_any_bit_false_mem`,
`Bool::and_true_parts`, etc.

## Wanted

Two composable pieces:

1. **Standard `Reflect(P, b)` view/kit** in `lib/std/`:
   - `Reflect(P, b)` (like Rocq/SSReflect's `reflect`) with core combinators
     bridging `&&`/`∧`, `||`/`∨`, `!`/`¬`, `all_bit`/`∀ Mem`, `any_bit`/`∃ Mem`,
     `member`/`Mem`, and `same`/`=`.
   - Registered so tactics (`[[invert-monadic-bool-pipelines]]`, `by sets()`,
     `simp_only`) can bridge `Bool` checks and propositions automatically.
2. **Derived decidable equality via `generate`** (`lib/std/tactic/derive.hthr`):
   - `generate decidable_eq(T);` emits `T::same`, `T::same_self`,
     `T::same_sound`, `T::eq_dec` (and `Decide<a = b>` / `Reflect(a = b, a.same(b))`)
     for any non-function inductive or record whose field types have decidable
     equality.

## What it assumes from elsewhere

- **[[derive-record-injectivity-congruence]]** and `lib/std/tactic/derive.hthr`
  own the `generate` mechanism for records and inductives.
- **[[derive-decide-instances]]** owns deriving `Decide` for proposition
  definitions; this issue covers `Bool`-level equality + `Reflect` bridging.
- Related: [[bool-from-decidable-prop]], [[class-ops-prop-vs-bool]].
- Follow-ups: [[reflects-tactic-registration]] (tactics consulting the kit),
  [[decidable-eq-parameterized-and-text-fields]] (parameterized types, `String`/`Char` fields).

## Done when

`generate decidable_eq(T);` works on multi-constructor enums and records (with
nested decidable fields) and `Reflect` bridges `&&`/`||`/`!`/`all_bit`/`any_bit`/`member`
in `lib/_tests/std/tactic/`.

## Log

- 2026-12-01: Landed (2026-12-01). The `Reflects` core (and/or/not/imp) already lived in lib/std/core/bool.hthr; added `reflects_eq_of_same`, `Nat/Int/Bool::same_reflects` (with a new `Bool::same`), and `List::all_bit_reflects`/`any_bit_reflects`/`member`/`member_reflects` in lib/std/data/list.hthr. `generate decidable_eq(T);` (lib/std/tactic/derive.hthr) emits `same`, `same_self`, `same_sound`, `same_reflects`, `ne_of_same`, `eq_dec`, `DecEq<T>` and `Decide<a = b>`; a group of built `Decl`s cannot recurse or cite itself, so it is written as source through a new `AsSource` member form (design §29 of docs/metaprogramming/host-elaboration-interface-design.md). Probes: lib/_tests/std/tactic/decidable_eq_tests.hthr (recursive `Tm`, enum `Mode`, record `Cell` with nested derived/Nat/Int/Bool fields, refusals, Reflects bridging of &&/||/!/all_bit/any_bit/member) and the `AsSource` section of derive_tests.hthr. Adopted for `BVExpr` (bv_normalize), replacing ~125 hand-written lines. Deferred: tactic registration ([[reflects-tactic-registration]]) and parameterized types / String-Char fields ([[decidable-eq-parameterized-and-text-fields]]). `scripts/test --pr`: 3359 passed, 0 failed.
