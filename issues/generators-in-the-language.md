---
title: Let a library write generators of declarations
status: open
labels: [metaprogramming, elaboration, design, lost-in-cutover, ask-minus]
area: heather-in-heather
milestone: [tac-host-interface]
created: 2026-07-26
updated: 2026-12-24
---

Someone writes a type with six cases and wants the theorems that follow from its shape: the cases differ, equal values have equal fields, equality can be
tested, there is a list of all values. In the previous toolchain a *library* could provide that:

```
generate injections(Token);
```

`generate g(args);` ran an ordinary Heather function that returned declarations, and they were checked before any of them was published. The library had
`injections`, `disjointness`, `congruences`, `ext`, `decidable`, `decidable_eq`, `iterators` and `laid`, and a program could add its own.

Today `generate` knows two names, `decidable_eq` and `ext`, and both are written in Rust (`crates/k1-derive`). Any other gives "unknown generator", marked at the first
line of the file instead of at the `generate`.

## What should happen

- `generate g(args);` finds `g` like any other name. It is a Heather function, and nobody has to change the checker to add one.
- **What it gets:** the constructors of a type with the names and types of their fields, also for a type with parameters.
- **What it returns:** declarations. They may refer to each other and may be recursive. In the old version,
  returning them as source text turned out to be the easiest way to have both.
- **All or nothing:** everything is checked, then published together. Helpers stay private. Names that are made up can't meet the user's.
- An error points to the `generate` and shows the declaration that was refused.
- A generator may register instances, also for a type that has a name, such as `Copy<Header>`. The old one refused those.
- A `let` in a generator is evaluated once. In the old version it was once for each use, and fixing that by hand took one from 8 seconds to 1.
- Later: a word in front of a declaration (`laid struct P { … }`) that runs a generator on it.

## The question for Minus

K1 has no quoted code, which the old generators were built from. How should they be written? *Recommended:* as functions that return `Tac` of a list of declarations. `Tac` is there
already, `register tactic` accepts a function in it, and the kernel checks what comes out, so nothing new has to be trusted. The two built-in ones then move
to the library.

Neighbours: [[generate-in-sections]], [[generator-ctors-open-types]], [[generate-group-internal-references]], [[derive-fintype-for-enums]],
[[decidable-equality-for-own-types]].

## Done when

`injections` and `disjointness` are generators in `lib`, written in Heather, a test defines a new one in its own file, and a wrong one publishes nothing.

## Worth reusing

`git show legacy-final-2026-12:lib/std/tactic/derive.hthr`, and §19 to §30 of `docs/metaprogramming/host-elaboration-interface-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/generators-in-the-language.md`.

## From merged issues

- [[scoped-declaration-generators]]: - A generator may call another one, and gets the declarations that the first returned. It doesn't depend on the order in which words are written before a declaration.
  - It may also get written syntax, with its place in the file, and not only checked terms. A small language on top of Heather needs that.
- [[generated-instance-at-named-carrier]]: The refusal was "is not a type or a type former in scope, so … attaches to nothing" for an instance `Copy<Header>` made by a generator. An instance for a bare type variable should stay refused.
- [[generator-let-recomputed-per-use]]: A `let` used eight times ran its computation eight times, and one used inside a function ran it at each call. The table for a grammar with 35 states took 8 seconds that way.
- [[code-variable-analysis-api]]: A metaprogram must not be able to ask which variable it was given. Otherwise analysing code and then putting a value in for the variable gives another result than the other order. The way out: first replace the variables of interest by marked constants, which is a substitution, and analyse the closed result.
