---
title: decidable_eq: parameterized types and String/Char fields
status: open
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
