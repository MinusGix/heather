---
title: Register Reflects lemmas so tactics bridge Bool guards and propositions automatically
status: open
labels: [stdlib,tactics,decidability,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-01
updated: 2026-12-01
---

`Reflects(P, b)` now has combinators for every Boolean connective and list
test (`reflects_and`/`or`/`not`/`imp`, `T::same_reflects`,
`List::all_bit_reflects`, `any_bit_reflects`, `member_reflects`;
[[bool-prop-reflection-kit]]), but each bridge is still assembled by hand at
the use site. No tactic consults them: `simp_only` does not rewrite
`xs.all_bit(p) = True` to `∀ a, Mem(a, xs) → …`, `by sets()` does not read a
`member` guard as `Mem`, and the planned `invert` ([[invert-monadic-bool-pipelines]])
has no table of reflections to invert a guard through.

## Wanted

- A registry of reflection lemmas (a designation, or `register def` of the
  lemma names under a `Reflection` type) keyed by the Boolean head
  (`Bool::and`, `List::all_bit`, `T::same`, …).
- A tactic (`reflect`, or a `simp_only` mode) that turns a guard `g = True`
  / `g.IsTrue()` into the proposition its registered reflections assemble,
  and back, so `cases`/`invert` and `sets` can use it.
- `generate decidable_eq(T);` registers `T::same_reflects` there.

## Done when

A probe in `lib/_tests/std/tactic/` rewrites a hypothesis
`xs.all_bit(λ a => a.same(k)) && b.same(c) = True` into
`(∀ a, Mem(a, xs) → a = k) ∧ b = c` with one tactic call and no named lemma.
