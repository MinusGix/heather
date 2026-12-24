---
title: Floating-point code assumes the normal rounding mode, once and by name
status: open
labels: [native,x86,floating-point,semantics]
area: heather-in-heather
milestone: [none]
created: 2026-12-11
updated: 2026-12-24
---

Floating-point code depends on a control register, MXCSR: the rounding mode, whether tiny numbers
become zero, and whether an error stops the program. When the compiler gets floating point, its
theorems should assume the normal setting once, in one named place, and not in each lemma. Minus
agreed on 2026-12-11.

The assumption: when a compiled function starts, rounding is to nearest, all exceptions are masked,
and denormal numbers are treated as the standard says (`0x1F80` in the bits that matter). The ABI
gives a new process this value and asks functions to keep it. The six flags that record what happened
are not part of it.

Why assume it: in the other modes machines differ. With "treat tiny numbers as zero" on, QEMU 8.2.2
and an Intel Xeon gave different results on 5,715 more cases than without. A theorem for all modes
would be false under QEMU.

## What should happen

- A predicate on the state of `lib/x86`, which has the register (`lib/x86/State/Mxcsr.hthr`), and for
  each instruction that the compiler uses a lemma: under it, the result is the library's operation,
  rounded to nearest.
- No instruction that the compiler writes changes those bits.
- The start of a process gives it ([[linux-syscall-trace-model]]), and calls to C keep it
  ([[named-abi-contracts]]). C code built with `-ffast-math` breaks this rule.
- Later, for interval arithmetic, a function whose contract names another rounding mode.

`docs/native/system-contract-design.md` §7 has the measurements.

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-mxcsr-entry-assumption.md`.
