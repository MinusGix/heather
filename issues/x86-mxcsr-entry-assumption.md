---
title: MXCSR at its default as a named assumption of compiled float code
status: open
labels: [native,x86,floating-point,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-11
---

Compiled float code will run with MXCSR as the process started with it, and
the theorems about it should say so in one named place instead of carrying
MXCSR through every float lemma.

## The assumption

At entry to any compiled function MXCSR is `0x1F80` in every bit that
affects a result:

- rounding control: to nearest, ties to even;
- all six exceptions masked, so no float instruction traps;
- DAZ and FTZ clear, so subnormals are IEEE subnormals.

The System V x86-64 ABI gives a new process this value and makes the control
bits callee-saved, so the assumption holds at `_start` and across every call
to conforming code. The six status bits are not part of it: a compiled
function may set them and promises nothing about them
([[float-exception-flags]]).

## Why assume and not model

- Every float lemma otherwise takes an MXCSR and a hypothesis about it.
- The non-default modes are where environments disagree. With DAZ and FTZ
  clear, `qemu-x86_64` 8.2.2 and an Intel Xeon agree on every result of
  `scripts/float-conformance/run env` that is not a choice between two NaNs.
  With them set, QEMU differs on 5,715 more rows (MIN and MAX of a denormal,
  both binary16 conversions). A theorem that covered those modes would be
  false under QEMU.
- The generated model does model all of it (`sq_fp_rounding`, DAZ and FTZ in
  `sq_ss_lane`), so the assumption is a hypothesis on the model's state, not
  a hole in it.

## Scope

1. **The predicate.** `DefaultFloatControl(state)`: the control bits of the
   generated machine's MXCSR are the default. A lemma per float instruction
   the compiler emits: under it, the instruction's lane is the library
   operation at `NearestEven` ([[float-model-rounding-rounds-to]]).
2. **Preservation.** No emitted instruction writes MXCSR's control bits:
   the compiler does not emit `LDMXCSR`, `FXRSTOR`, `XRSTOR`. A decision
   procedure over the emitted bytes, or a property of the instruction table.
3. **Entry.** The Linux process-entry theorem
   (`lib/std/os/linux/linux_x86_64_entry.hthr`,
   [[isa-model-platform-assumption]] item 6) states it of the initial state.
   It is an assumption about the kernel, of the same kind as the initial
   stack.
4. **Foreign code.** A call out of Heather-compiled code
   ([[runtime-extern-c-abi]]) assumes the callee preserves the control bits,
   which is what the ABI requires and what `-ffast-math` start-up objects
   famously violate by setting DAZ and FTZ process-wide.
5. **Directed rounding later.** Interval arithmetic wants the other modes.
   AVX-512 has per-instruction rounding with no MXCSR write; before that, a
   scoped mode change is a function whose contract names the mode. Not
   needed for the first float code.
6. **A64.** The same statement about FPCR: round to nearest, default-NaN and
   flush-to-zero clear, no trapped exceptions.

## Done when

Items 1 to 3, for the first SSE instruction the compiler emits.

## Log

- 2026-12-11: Minus: agreed. The measurement and the stance are written up in `docs/native/system-contract-design.md` §7, which also says where the contract gains a line for it.
