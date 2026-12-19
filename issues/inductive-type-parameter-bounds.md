---
title: A type parameter of an inductive or record cannot carry a class bound
status: open
labels: [frontend,parser,inductives,classes]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A type parameter of an inductive or a record cannot carry a class bound:

```
inductive Agent<P: DecEq> { Processor(p: P), Device }
```

```
error[parse/syntax]: parse error: expected `>` to close the type parameters, found Colon
```

A function's can (`fn f<P: DecEq>(…)`), so the same words work in one
declaration and not the other.

## Why it matters

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) indexes its memory
system by the type of processor names, with decidable equality on it
(`structure Memory (π : Type) [DecidableEq π]`,
`inductive Memory.Internal [DecidableEq π] …`): the store buffers are a
function from an agent, updated at one agent by comparing names.

## Until then

The instance is the declaration's first value parameter
(`inductive Memory_Internal<P>(deq: DecEq<P>, …)`), which instance
resolution finds inside the declaration, and a use passes
`DecEq::of()`, a helper in `lib/x86/base/prelude.hthr` that rebuilds the
dictionary from the instance in scope. Marker:
`// workaround: [[inductive-type-parameter-bounds]]`. There is also no
way to name a bound instance as a value, which is why `DecEq::of` rebuilds
it field by field.
