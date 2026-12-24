---
title: Prove a program that writes machine code and then runs it
status: open
labels: [native,x86,jit,horizon]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-24
milestone: [none]
---

A program that writes machine code and then runs it, such as a compiler for regular expressions given
at run time, could have a theorem: the bytes that it writes are the code that runs. Nothing like it
is planned soon. `docs/native/compiler-design.md` §15 leaves expressions that are only known at run
time for later.

`lib/x86` has what is needed on the processor's side. It fetches instructions from memory, and it
says what happens when a program changes its own code: the old bytes may still run until it jumps or
serializes (`staleCode` and `staleOwnCode` in `lib/x86/Config/Choice.hthr`).

What is missing:

- The view of one thread (`lib/x86/Thread`) treats code as memory that doesn't change. It needs a
  step from "written" to "may be run".
- `mmap` and `mprotect`, so that a page is first written and then executed, never both
  ([[linux-syscall-trace-model]]).
- The compiler's own theorem, used at run time: `compile` returns bytes and the fact that they are
  right.

A first program: write the bytes of a function that adds a constant to its argument, make the page
executable, call it, and prove the result.

The text before the move to K1: `git show legacy-final-2026-12:issues/jit-against-isa-model.md`.
