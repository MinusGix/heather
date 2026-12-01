---
title: decidable_eq: parameterized types and String/Char fields
status: closed
labels: [stdlib,metaprogramming,decidability]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-01
updated: 2026-12-01
---

`generate decidable_eq(T);` ([[bool-prop-reflection-kit]], lib/std/tactic/derive.hthr)
covers parameterless inductives and records whose fields have a `same` with
laws in scope (`Nat`, `Int`, `Bool`, other derived types). Two gaps:

- **Parameterized types** (`Option<A>`, `List<A>`, `Pair<A, B>`, a user's
  `Tree<A>`): `Ctors` answers only parameterless types (design §19 of
  docs/metaprogramming/host-elaboration-interface-design.md), and the
  generated `same` would need the element's equality as a parameter (an
  `A: DecEq`-style bound, or explicit `same`/`same_reflects` arguments).
- **`String` and `Char` fields**: neither has a Boolean `same` with
  `same_self`/`same_sound` (only `string_eq_dec`/`char_eq_dec` and `Decide`
  instances), so the generator refuses them. A `Char::same` by code and a
  `String::same` by `List` recursion would admit them.

## Done when

`generate decidable_eq(Tree<A>)` (or a spelling of it) works for a
parameterized tree at an element with decidable equality, and a record with a
`String` field derives, with probes in `lib/_tests/std/tactic/decidable_eq_tests.hthr`.

## Log

- 2026-12-01: Landed (2026-12-01). A field compares by its type's own `same` where one with laws is in scope, else through its `DecEq` instance (`dec_same`/`dec_same_self`/`dec_same_sound` in lib/std/tactic/derive.hthr). `Char` and `String` fields derive (`string.hthr` gains the missing `DecEq<String>`). A parameterised type is written as its type former, `generate decidable_eq(λ (A: Type) => Tree<A>);` (a bare `Tree` does not elaborate as a term); its members take `<A0: DecEq, …>` and the instances are `instance<A: DecEq> DecEq<Tree<A>>` / `Decide<a = b>` as `list`'s are. Probes in lib/_tests/std/tactic/decidable_eq_tests.hthr: `Entry { key: String, tag: Char, n: Nat }`, a recursive `Tree<A>` (closed `same` by `refl`, `≠` by `decide`, generic `same_sound`/`ne_of_same`, at a derived element type and inside `List`), a two-parameter `Tagged<A, B>` with a `List<A>` field, and refusals (no `same` and no `DecEq`; an applied `Box<Nat>`). Design §30.
