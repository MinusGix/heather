---
title: Prove that no copy of a secret is left in memory or registers
status: open
labels: [native, x86, security]
area: heather-in-heather
created: 2026-10-30
updated: 2026-12-24
milestone: [none]
---

A program that used a password should be able to promise that nothing in memory or in a register still
depends on it. Setting a buffer to zero in the source isn't enough: the compiler may have kept a copy
in a register or on the stack, or removed the write. Minus wants this kept in view for secure code,
not soon (2026-10-30, after Frank Denis's posts on it).

`docs/surveys/zeroization-survey.md` has the design. The idea is simple enough to prove for every
program: at a chosen point, everything outside a small set of values that the program names is zero or
as it was before the program started. The compiler doesn't have to know what is secret. The source
only has to show that the values it keeps are public, with the labels of [[native-constant-time]].

What this asks of the new compiler:

- A routine's stack frame and the registers it used can be cleared before it returns.
  `lib/native/machine/frame.hthr` knows exactly which bytes those are.
- The theorem about a compiled function has a version that says what is left in the frame and in the
  scratch registers.
- Later passes and memory that is freed have to respect it.

Order: the statement, clearing at the end of a function, then points inside a program.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-secret-erasure.md`.
