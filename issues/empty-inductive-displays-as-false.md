---
title: An empty inductive declared under another name displays as False
status: closed
labels: [diagnostics,elab,tutorial]
area: language
created: 2026-12-11
updated: 2026-12-24
---

An inductive type with no constructors becomes the kernel's built-in empty
type, so goals and messages print it as `False` whatever it was declared
as. Found writing the propositions tutorial world (`web/worlds/propositions.hthr`).
It declared

```
inductive Never {}
fn Neg(P: Type) → Type { P → Never }
```

and the page showed the goal of `theorem not_not<P>(p: P): Neg(Neg(P))`,
under `λ k => ?goal`, as `Neg(P) -> False`. A learner who has only seen
`Never` cannot tell where `False` came from. The world now declares
`inductive False {}`, as `lib/std/core/logic.hthr` does, which hides the
mismatch rather than fixing it.

The cause is probably `Type::Empty` displayed through
`GlobalKey::Builtin("False")` (`crates/elab/src/host.rs`; `False` is in
`registered.rs`'s `BUILTIN_NAMES`). Every empty inductive is the same
kernel type.

## Options

- Display the empty type under the name it was declared with in the
  module that shows it, when exactly one such declaration is in scope.
- Or refuse a second empty inductive under another name, pointing at
  `False`, so the identification is visible where it happens.

## Log

- 2026-12-24: Closed: done. A type of one's own without constructors is printed by its own name. Tried on 2026-12-24 with the current checker: with `inductive Never {}`, the goal says `Never`. crates/elab-v2-arena/src/print.rs
