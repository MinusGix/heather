---
title: Compare values of your own type with == after generate decidable_eq
status: closed
labels: [elaboration, library, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A program that has its own type wants to compare two of its values:

```
inductive Color { Red, Green }
generate decidable_eq(Color);

fn same(a, b: Color) → Bool { a == b }
```

The second line is accepted and doesn't help the third: "this proposition has no `Decide` instance, so it can't be tested: a == b". In the previous toolchain
`generate decidable_eq(T);` made the instances, a function `T::same`, and its laws.

It also works for fewer types than before. These are refused with "derivation failed (UnsupportedField)", without the name of the field:

```
struct Point { x: u64, y: u64 }              // a word
inductive Shape { Line(ends: List<Nat>) }    // a list
```

`Nat`, `Bool`, the type itself and a type parameter work as fields.

And a file that has a `generate` in it is refused by `heather check --deny-axioms` with "forbidden axioms: decidable_eq". It isn't an axiom:
the name is counted because the source doesn't have its body.

## What should happen

- `generate decidable_eq(T);` makes the instance that `==`, `if a = b` and `decide` find.
- A field may have any type that has such an instance: words, characters, strings, lists, options, other types with a derived one.
- A type with parameters gets an instance that asks for one of each parameter.
- If a field can't be compared, the message names the field and its type.

[[decidable-relations-and-comparison]] owns which class this is an instance of, and [[generators-in-the-language]] how generators are written.

## Done when

`same` above checks for `Color`, `Point` and `Shape`, and runs.

## Worth reusing

`git show legacy-final-2026-12:lib/std/tactic/derive.hthr` (`decidable_eq`) and `git show legacy-final-2026-12:lib/_tests/std/tactic/decidable_eq_tests.hthr`.

## Log

- 2026-12-24: Done: the generator makes an instance of `DecEq` that takes the instances of the field types and of the parameters. Its test is an ordinary function, so
  `heather run` and `by read` compile it for `Color` and `Point`. A type inside of another one takes too many steps to prove: [[compiler-steps-for-types-in-types]].
  Still refused: [[generated-equality-with-a-proof-field]], [[generated-equality-for-many-constructors]]. Tests: `crates/k1-cli/tests/equality.hthr` and `equality.rs`.
