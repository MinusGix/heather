---
title: Generate equality for a type with more than 64 constructors
status: open
labels: [elaboration,metaprogramming]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`generate decidable_eq(T);` refuses a type with more than 64 constructors. The proof has a case for each pair of them, so 64 already make 4,096. A list of
the instructions of a processor or of the tokens of a language is longer.

**One way:** number the constructors first. `tag(x) == tag(y)` is one comparison of two numbers. If it is false, `x = y` is, because `tag` would have to be the same. If it is true, only
the pairs on the diagonal are left. The hard part is to go from `tag(x) = tag(y)` to the same constructor without all pairs again: compare `y` with a fixed constructor in each arm of `x`, with one arm for
all others.

The compiled code gets better too: today it looks at `x` and then at `y`, and compares nothing that a processor can compare at once.

`examples/tactics-sketch/shapes.hthr` has the theorem that all constructors differ, once for every type. If generators become descriptions of the type
([Tactics written in Heather](../docs/metaprogramming/tactics-in-heather-design.md)), this comes with it.

The generator is `test` and `judge` in `crates/k1-derive/src/lib.rs`.

## Done when

A type with 300 constructors gets its instance in less than a second.
