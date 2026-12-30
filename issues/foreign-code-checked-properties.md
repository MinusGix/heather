---
title: Check some properties of outside machine code automatically
status: closed
labels: [k1,native,x86]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-30
---

A C function that Heather calls is an axiom ([[c-functions-are-axioms]]). Some of what is assumed could be checked by a program that reads its machine code, without a proof written by hand. Minus, 2026-12-24, wants this later.

**Which properties**, from easy to hard. [[foreign-binary-contracts]] has the same ladder and a survey.

1. It keeps the registers that it has to keep, and returns to its caller.
2. It writes only to its own stack and to the buffers that it was lent.
3. It returns at all.
4. It gives what a Heather function gives.

The first two are what most functions satisfy for simple reasons, and what hurts most when they are false. The model of the processor is there: [`lib/x86/Thread`](../lib/x86/Thread) proves what given bytes do, and doesn't care which compiler made them.

**How.** A program that nobody has to trust suggests what holds at each place in the code, and the kernel checks it, as with registers in the compiler. What it can't show stays an axiom, and is listed.

**Done when** the first two are proved for one function of a C library as `gcc -O2` compiles it, without a proof written for that function.

## Log

- 2026-12-30: [frame.py](../examples/c/frame.py) and [the machine theorem](../examples/c/frame/machine.hthr)
  check ordinary x86-64 ELF and COFF files without a proof written for
  the function. At GCC 14.2 -O2, libuv 1.52.1 has 43 successes including
  five setters. For example, uv_timer_set_repeat returns, preserves
  the saved registers and writes its second argument to exactly eight
  lent bytes. The result depends on the code placement and permissions
  stated in the theorem. See the [results and controls](../docs/surveys/c-frames.md).
  A missing proof leaves the import obligation in place.
