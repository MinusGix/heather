---
title: NaN payloads: modelled where the hardware is, promised nowhere above
status: open
labels: [floating-point,semantics,native,design]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-24
---

The float library has one NaN. A processor has many: a sign, a quiet bit and
a payload, and a rule for which one an operation returns. The rule is
different on every architecture, and it is the one part of float arithmetic
where a widely used emulator is measurably wrong.

## What processors do

- **x86-64 SSE.** A NaN operand comes back with its quiet bit set; with two
  NaN operands, the first (the destination). An invalid operation with no
  NaN operand gives the default NaN, sign bit set (`0xFFC00000`). FMA has
  its own operand order.
- **A64.** A signalling NaN operand wins over a quiet one, then the first
  operand. The default NaN has the sign bit clear (`0x7FC00000`), and with
  FPCR.DN set every NaN result is the default.
- **RISC-V.** Always the canonical NaN; payloads are never propagated.
- **WebAssembly.** Specified as nondeterministic: any arithmetic NaN is
  allowed when an operand is non-canonical.
- **x87** differs from SSE on the same chip (the larger significand wins).

Measured (`scripts/float-conformance/run env`): on 480 rows of two different
NaN operands, `qemu-x86_64` 8.2.2 returns the larger significand where an
Intel Xeon returns the first operand. So the x86 rule is not even stable
across the environments an x86-64 binary runs in.

## Who depends on it

- **NaN boxing.** JavaScriptCore, SpiderMonkey and LuaJIT store pointers and
  integers in NaN payloads. They do not depend on propagation: they
  canonicalise every NaN that arithmetic or foreign memory could have
  produced before boxing, because they cannot depend on it.
- **Deterministic replay and consensus.** Lockstep game simulation, `rr`,
  WebAssembly runtimes that promise determinism, and blockchains that run
  floats either forbid floats, canonicalise NaNs after every operation, or
  accept the divergence. The sign of the default NaN (x86 negative, ARM
  positive) is the usual first bug of a port.
- **R.** `NA_real_` is a NaN with payload 1954, and whether `NA + NaN` is
  `NA` or `NaN` depends on the platform and the operand order. R documents
  this as unspecified.
- **Bit-exact comparison of results.** Hashing or `memcmp` of float buffers,
  golden files, and the differential test harnesses in this repository
  ([[float-conformance-vectors]] matches a NaN result with `is_nan` for this
  reason).
- **Compiler optimisations.** LLVM treats NaN payloads and signs as
  nondeterministic so that it may reorder operands of commutative
  operations and fold; a compiler proved to preserve payloads could not
  commute `a + b`.

Nothing in that list wants more than: NaN in, NaN out; a canonical NaN when
asked; the sign and payload otherwise unconstrained.

## Proposal

1. **Model it where the hardware is modelled.** The x86 model
   already has the SSE rule (`Ieee::operate` in `lib/x86/Arith/Ieee.hthr` quiets and
   returns the first NaN operand), and it is compared with recorded runs of real
   processors. An A64 model would have its own.
2. **Promise none of it above.** The library's `Float` keeps one NaN. The
   relation between library values and bit patterns
   ([[float-ieee-interchange-encoding]]) relates the NaN to every NaN
   pattern. Compiler correctness for float code is stated up to that
   relation, so a compiler may commute operands and the theorem holds under
   QEMU as well as on a processor.
3. **Offer payloads as an opt-in type**, when something needs them: a
   `Float` with a payload carried through `of_bits` and `to_bits`, and no
   propagation theorems beyond "some NaN". A NaN-boxing value representation
   ([[datarepr-guarded-images]]) would use `of_bits` and `to_bits` directly
   and prove that it canonicalises.
4. **Signalling NaNs** only matter with the invalid flag
   ([[float-exception-flags]]) or unmasked exceptions
   ([[x86-mxcsr-entry-assumption]]); a compiler that never materialises one
   and never reads the flag needs nothing about them.

## Open

- Whether "result is a NaN whenever the library's is" should also promise a
  *quiet* NaN. Processors all give one; it costs nothing to state and lets a
  later operation's invalid flag be reasoned about.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-nan-payloads.md`.

## Log

- 2026-12-11: Minus: agreed. Direction for later: support for modelling the payload may be added, with the default abstracting over it, which is how details of this kind should generally work (modelled where they are real, hidden unless asked for). Not important now.
