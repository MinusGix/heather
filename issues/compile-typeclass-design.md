---
title: Publish a function together with its machine code
status: open
labels: [compiler, typeclass, design, lost-in-cutover]
area: heather-in-heather
created: 2026-07-22
updated: 2026-12-24
milestone: [nc-way-down, nc-numbers]
---

A library wants to publish a function together with its code, so that others can call that code and not compile it again. Another wants one
source and several versions of the code.

```
fn mix(a, b: u64) → u64 { (a * b) ⊕ (a + b) }
fn mix::native → Native(mix) { by read }
register native mix::native;

fn twice(a, b: u64) → u64 { let c := mix(a, b); mix(c, a) }
fn twice::native → Native(twice) { by read }        // finds mix::native
```

This works today for the compiler's own language: a caller finds the registered `Native(mix)` and its theorem. It doesn't go further. There is no value that
has the machine code with its theorem. A generic function has no code at all. The previous toolchain published `f::runtime` for each `runtime fn`, found by the class
`Compile(f)`, and accepted one written by hand in the same place.

## What should happen

- **A published value**, `Compiled(f)` in `docs/native/compiler-design.md` §5. What it contains is open question 5 there. Bytes
  are enough to call it, and the code before the way down is needed to place it inside a caller. *Recommended: both.*
- **Code written by hand** has the same type, with its own proof, and callers don't see a difference.
- **A generic function** has code once its type is known: `max_of` at `u64` and at `u8` are two pieces of code from one source.
- **Specializing.** A function with one argument filled in, such as a parser for a fixed grammar or a power with a fixed exponent, can be asked for as a function
  of its own. The same request twice gives the same code.
- **Several versions** for one function: for a newer processor, or for size.

## Settled (Minus, from 2026-08-13 to 2026-11-04)

- No function is compiled only because it could be. One asks for it.
- The target is a description (word size, features of the processor) and an argument, not something global. One can compile for two targets at once.
- One entry for each function. A second one that is found by accident is refused.

## Done when

`twice` calls the published `mix` of another file without compiling it, a hand-written `mix` can take its place without a change in `twice`, and a generic
function is published at two types.

The text before the move to K1: `git show legacy-final-2026-12:issues/compile-typeclass-design.md`.
