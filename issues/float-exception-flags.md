---
title: State the exception flags of the float operations
status: open
labels: [floating-point,mathematics,semantics]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-24
---

IEEE 754 operations return a value and raise status flags. The float
library's operations return the value. The x86 model computes
both (`Ieee::round` in `lib/x86/Arith/Ieee.hthr` returns a `FloatResult`, the bits
and the list of exceptions raised, and the instruction adds them to MXCSR). This issue is about whether and how the library
says what the flags are.

## The flags, and what is underdefined about each

- **Invalid.** `∞ − ∞`, `0 · ∞`, `0 / 0`, `∞ / ∞`, the square root of a
  negative number, any signalling NaN operand, an ordered compare of a NaN,
  a conversion to an integer that does not fit. One real choice: for
  `fma(0, ∞, quiet NaN)` IEEE leaves the flag to the implementation. x86
  does not raise it (measured, and QEMU agrees); A64 does.
- **Divide by zero.** A finite nonzero value over zero. No choices.
- **Overflow.** The rounded result with an unbounded exponent would exceed
  the largest finite value. Always with inexact. No choices.
- **Underflow.** The one with real variation. "Tiny" may be detected before
  rounding (A64) or after (x86, RISC-V): a result that rounds up to the
  least normal value is tiny on one and not on the other (the largest
  binary32 subnormal times `1 + 2^-23` is such a row in the vectors: no
  underflow on x86). With the exception
  masked the flag is raised only when the result is also inexact. With it
  unmasked x86 raises it on a tiny exact result as well.
- **Inexact.** The result is not the exact value. No choices, but it is the
  flag every optimisation disturbs: folding `x + 0.5` at compile time, or
  contracting `a * b + c` to an FMA, changes whether it is set.
- **Denormal operand.** Not IEEE: x86 sets it when an operand is subnormal.
  `qemu-x86_64` 8.2.2 never sets it (39,064 rows of
  `scripts/float-conformance/run env`). Every other flag agreed between
  QEMU and an Intel Xeon on all 238,256 rows.

## Who reads flags

- libm, to produce the flags C requires (`feraiseexcept` after a table
  lookup) and to detect an exact result cheaply.
- Interval arithmetic and "was this conversion exact" checks: test inexact
  after an operation instead of computing the error.
- Languages that turn flags into errors: Fortran with trapping enabled,
  numerical code run under `feenableexcept` to find where a NaN first
  appears.
- Decimal and financial code, through inexact.
- Almost nothing else. C compilers assume by default that nobody does
  (`#pragma STDC FENV_ACCESS OFF`), and fold and reorder accordingly.

## Proposal

1. **A relational flag specification beside `RoundsTo`.**
   `Flags { invalid, zero_divide, overflow, underflow, inexact }` and, for
   each operation, a function from the exact real result and the rounded
   value to the flags, with tininess-before or -after a parameter of the
   target. Most of it follows from facts the library already proves:
   inexact is that `x` differs from `fval(F, r)`, overflow is `Exceeds(F, x)`.
2. **No second family of operations.** (Minus is unsure about one, and it
   is not needed.) Two things replace it. The flags of a rounding are a
   function of the exact value and the rounded result, so the specification
   is one function, `raised(F, tininess, x, r)`, and "the flags of
   `fadd(F, a, b, m)`" is that function at the exact sum and the result,
   joined with the operation's invalid and divide-by-zero conditions on its
   operands' classes. And for computing them, the one rounding function
   (`round_at`, `lib/std/float/round/at.hthr`) already knows whether it dropped a
   nonzero bit and whether the result was tiny: it returns those beside the
   value, the operations of today are its first projection, and a caller
   that wants the status takes the pair from the same call.
3. **The bridge extends.** [[float-ops-agree-with-sse-model]] proves the
   value half against the model; the flag half is the model's
   `Ieee::round` against the flag function at
   tininess-after-rounding.
4. **The compiler's default contract ignores flags**, the same choice as
   `FENV_ACCESS OFF`: MXCSR's status bits are not part of what a compiled
   function promises, so the compiler may fold and contract. A function that
   wants its flags asks for them, and then the optimiser is restricted for
   it. [[x86-mxcsr-entry-assumption]] states the other half: nothing
   compiled unmasks an exception, so a flag is never a trap.
5. **Vectors.** `scripts/float-conformance/env_vectors.c` already prints the
   flags the processor raised for every row; the flag function is checked
   against them the way the values are checked today.

## Order

After [[floating-point-formalization]] and
[[float-ieee-interchange-encoding]]. Nothing is blocked on it: until a
Heather program reads a flag, the default contract (item 4) is all that is
needed, and it can be stated without the rest.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-exception-flags.md`.

## Log

- 2026-12-11: Minus: sounds good, unsure about a separate family of flag-returning operations. Item 2 is rewritten without one: the flags are a function of the exact value and the rounded result, and the rounding function of [[float-ops-evaluate-at-binary64]] returns inexact and tiny beside the value for whoever wants them computed.
