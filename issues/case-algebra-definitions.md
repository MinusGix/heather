---
title: Write the cases of a function as separate declarations or as a value
status: open
labels: [frontend,syntax,elaboration,metaprogramming,design]
area: language
created: 2026-07-31
updated: 2026-12-24
---

An idea, not planned. A function on a big inductive type is one long `match`: an evaluator with fifty instructions, or a printer. Two things would be nice:

1. **Cases as separate declarations.** Each constructor's case has its own name, doc comment and tests, and a change to one instruction touches one declaration.
2. **The cases as a value.** A record with one field per constructor, and one function that applies it:

```heather
inductive Op { Add, Sub, Mul }
record OpCases(D: Sort) { add: D, sub: D, mul: D }
fn Op::by_cases<D>(a: OpCases(D), o: Op) → D { match o { Add => a.add, Sub => a.sub, Mul => a.mul } }
```

The second can be written by hand today, and that checks. Ownership, cost and meaning of a language are then three values of the same record, and a theorem can go over all of them. Writing the record for a type with recursion is mechanical: a recursive field becomes a `D`. So this is mostly a wish for a generator, `generate cases(Op);` ([[generators-in-the-language]]).

Limits to keep: a type's cases are complete when it is declared. Cases that other files can add would make the meaning of a program depend on its imports.

## Done when

`generate cases(T)` makes the record and the function for a type with recursion, and one evaluator of the library or the compiler uses it, or this is closed because the plain `match` is better.

The text before the move to K1: `git show legacy-final-2026-12:issues/case-algebra-definitions.md`.
