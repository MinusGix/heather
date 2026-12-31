---
title: Call a C function from Heather, with what one believes of it as a named assumption
status: open
labels: [compiler,abi,design]
area: heather-in-heather
created: 2026-09-07
updated: 2026-12-30
milestone: [nc-programs]
---

A Heather program may want something that already exists in C: a database, a graphics library, `libc`'s
own functions. It needs a way to say "this function comes from outside, takes these arguments, and
this is what I believe about it". There is no such declaration, and compiled code can't call anything.

A sketch, with invented words:

```heather
extern "C" fn getpid → u32;                             // no body
theorem pid_positive: 0 < getpid()  assumed "Linux";     // a belief with a name
```

## What should happen

- The declaration has the C types of arguments and results, and the compiler follows the System V rules
  at such a call. A type that doesn't fit is refused with its name.
- **Linking proves nothing.** What one believes of the function is an assumption with a name, and
  every theorem that uses it shows it ([[axioms-behind-a-theorem]]).
- What the function may read and write is said in terms of what is lent to it, as for
  [things](../docs/language/outside-world-design.md) and
  [handles, state tokens, and resource linearity](../docs/language/handles-and-tokens-design.md). A function that gives another answer each time takes
  something with `&mut` and isn't a mathematical function.
- Heather's own functions keep a convention of their own among themselves. C's rules are for the edge.
- Functions with any number of arguments, callbacks and thread-local data come later.

The other direction, C calling Heather, is [[named-abi-contracts]] and object files.

## Done when

A program calls a small C function that is linked in. Its theorem names what it assumes of that
function, and a call with a wrong type is refused.

## What it assumes from elsewhere

- **[[x86-calls-stack-frames]]** owns calls in machine code.
- **[[foreign-binary-contracts]]** could prove such an assumption from the C function's machine code.

The text before the move to K1: `git show legacy-final-2026-12:issues/runtime-extern-c-abi.md`.
