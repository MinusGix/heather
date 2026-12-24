---
title: Let Heather programs build and inspect Heather code
status: open
labels: [metaprogramming, design, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

The old language could take programs apart and build them: `code { f($x) }` was a piece of program as a value, `$x` put another into it, `match code e { … }` looked inside, and a `meta fn` ran while checking. The type `Code(g |- Nat)` said that the piece has type `Nat` in the scope `g`. With these the library had its derivations (`decidable_eq`, `ext`, layouts), a reader for its compiler, and tactics that write a goal down with holes (`quote_pat`).

None of it is there today. `code { 3 }` says

    unknown name `code`

and `meta fn` is accepted with the word ignored: it is an ordinary function.

The quotes themselves were given up on purpose. The [cut list](../docs/kernel/k1-language-cut-list.md) settled with Minus on December 20 says of them: replace them with ordinary typed constructors of terms. Scopes inside quoted code, a second level of types and elaborating twice were the hardest part of the old checker. What is missing is the replacement: a Heather program can hand a term to the checker only as a tactic without parameters (`register tactic`, a closed `Tac<Expr>`), and the terms it can build are few: names, application, functions and equations.

## What someone wants to do

1. Write a generator in Heather: from an inductive type, make a function and a theorem ([[generators-in-the-language]]).
2. Write a tactic in Heather that looks at the goal and builds a proof ([[host-elaboration-interface]]).
3. Take the text of a function and prove something about it: the new compiler does this with `by read`, in Rust.

## Proposal

No second level of types. A term is a value of an ordinary inductive type `Term`, and a quote is only notation for such a value: `` `f($x) ``. Whoever builds a term hands it to the checker, which checks it like a written one. What is lost against the old form: the type of the piece isn't known while it is being built.

What the old one taught, if quotes come back in any form:

- A `let` inside a quote raises the question of what a splice under it may mention. The old one refused it.
- A block in a `meta fn` was elaborated by a second copy of the statement code, and the two drifted apart. One copy.
- A type mismatch in generated code was found only by the kernel, with no place. Generated code needs places from the start.
- Taking code apart has to see through `Squash` like through anything else.

Until then, `meta fn` should be refused by name ([[partial-fn-means-fn]]).

## Done when

A Heather program takes an inductive type as data and builds its `decidable_eq` as a `Term`, and the checker accepts the result with places for its errors.

## From merged issues

- [[match-code-recursive-motive-level-mismatch]]: A test for any form that takes code apart: a function from code to a type with recursion, whose arms build values of that type. The old one failed there.
