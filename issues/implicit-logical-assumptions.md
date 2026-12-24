---
title: Work under an assumption without passing it by hand
status: open
labels: [frontend, syntax, elaboration, traits, logic, proofs, design, ergonomics, tooling, lost-in-cutover]
area: language
milestone: [none]
created: 2026-08-24
updated: 2026-12-24
---

Some mathematics is only true with an extra assumption, such as "every statement is true or false". One wants to write a
whole chapter under it, without an axiom, and see in each theorem that it needs it. Two pieces of
that work today:

```heather
import std::core;
section(em: (P: Sort) → P ∨ ¬P) {
theorem dne(P: Sort, h: ¬¬P): P { match em(P) { Inl(p) => p, Inr(n) => false_elim(h(n)) } }
}
```

`dne` then takes `em` as its first argument. The old way was `assuming hp: P { … }`, which K1 doesn't have.

## What is missing

- **Passing it on.** Each use outside, or in another section, writes the argument. It should be found from
  the scope, as an instance is. `section({ em: … })` is refused, because the statement of `dne` doesn't mention `em`.
- **A named bundle** of assumptions, such as `Classical` with excluded middle and choice. A struct or a class without
  a type would do. The words `profile` and `assuming` aren't needed.
- **Giving it once.** `using my_proof { … }` for a block where the assumption is known.

## Rules that were agreed

- A theorem asks for the least it needs: first the exact statement, then a class such as "equality on `A` can be
  decided", and only then all of `Classical`.
- An axiom is never found by the search because it was imported. Somebody names it.
- Whether a theorem has the assumption depends on where it is written, not on what its proof uses. A lint may say
  that it isn't needed.
- Excluded middle as an assumption doesn't compute, so it is no `Decide` instance.

An `axiom` is for the border to the outside world, such as "the processor does what the model says". `check --deny-axioms`
refuses it, and [[axioms-behind-a-theorem]] should list it. The earlier design is
`docs/language/implicit-logical-assumptions-design.md`.

## Done when

Two sections in two files share `Classical`, a theorem of one is used in the other without naming the assumption, and its
printed statement shows it.

The text before the move to K1: `git show legacy-final-2026-12:issues/implicit-logical-assumptions.md`.
