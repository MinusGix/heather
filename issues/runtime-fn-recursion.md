---
title: Compile recursion, with a bound on the stack that one can see
status: closed
labels: [native, runtime, recursion, design, lost-in-cutover]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-11
updated: 2026-12-24
---

A parser for nested brackets, a walk through a tree and quicksort call themselves, and not as the last step.
The reader accepts such functions (`lib/native/examples/recursion.hthr`). The machine
stage refuses a real call, to itself or to another routine, so none of them runs.

## What should happen

[The compiler's design](../docs/native/compiler-design.md#recursion) names four ways, best first:

1. The call is the last step: a loop. This works.
2. Something small remains, such as `+ 1`: a loop that carries the partial result.
3. The depth has a bound: real calls. **The bound becomes a condition of the theorem**, such as
   "the stack has 16 bytes for each element".
4. No bound: real calls with a test for room, and running out is an outcome that the theorem names.

The measure that shows that the function ends (`decreases len(xs)`) usually bounds the depth. The
compiler should take it from there, and let the user prove a better one: quicksort that
calls itself on the smaller half first has depth `log2(n)`, and its measure only says `n`.

The old toolchain did the third. Each such function had a theorem `f::depth`, the bound could be
given by hand, a closed program worked out its own, and `compile-x86 --stack 1048576` checked
the room once at the start. C called the result.

## Done when

A function that checks nested brackets compiles, its theorem has the condition on the
stack, and an input that is too deep for the given room gives the answer "no room" and not a crash.

## What it assumes from elsewhere

- **[[x86-calls-stack-frames]]** owns calls and frames in machine code.

The old design is `docs/native/runtime-fn-recursion-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/runtime-fn-recursion.md`.

## Log

- 2026-12-24: Closed: merged into [[bytes-level-out-of-room]]. Both ask for recursion with a stack bound that one can see
