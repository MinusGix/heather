---
title: A WebAssembly backend: compile Heather functions to wasm with the same correctness story as x86-64
status: open
labels: [wasm,native,backend,design]
area: heather-in-heather
created: 2026-12-09
updated: 2026-12-09
---

Direction note, not yet a work item. [[wasm-build]] runs the *compiler* in a
browser; this issue is about compiling Heather *programs* to WebAssembly.

## Why WebAssembly is a good second target

- **A formal semantics exists.** The WebAssembly specification is written
  as a formal small-step semantics, and it has been mechanised (WasmCert in
  Coq and Isabelle). A Heather model of it would be the analogue of the
  x86-64 machine model the native compiler proves against, but transcribed
  from a precise source rather than reverse-engineered from a manual.
- **Structured control flow.** Wasm has blocks, loops and `br` to an
  enclosing label, no arbitrary jumps. FunctionIR lowers through structured
  regions already (`StructuredRegion` in `lib/native/function_ir/`), so the
  region lowering maps onto wasm's control more directly than onto x86's
  jumps, and register allocation disappears (wasm has locals and an operand
  stack).
- **Isolation for free.** Out-of-bounds memory access traps instead of being
  undefined, which changes what a certificate must prove about memory: the
  question becomes "never traps" instead of "never touches what it was not
  lent".
- **The playground can run code.** With the checker in the page, a compiled
  `runtime fn` could be instantiated and called next to its proof, the way
  `heather eval` runs code natively.

## Where it would plug in

`docs/compilation-vision.md` §2.4: code levels are `Source` ▸ FunctionIR ▸
machine, tied by theorems proved once, with one compiler of functions
(`docs/native/native-one-compiler-design.md`). A wasm backend is a second
machine level under FunctionIR: a wasm model (instructions, the operand
stack, locals, linear memory, traps), a lowering from FunctionIR regions,
and its correctness theorem against FunctionIR's meaning, proved once.
The facts interface (InBounds and friends) carries over; the calling
contract is wasm's typed function signatures instead of System V.

## Questions to settle before starting

- Which subset of the wasm semantics to model first: integer instructions,
  locals, structured control, one linear memory, no tables, no floats.
- Whether effects (`Source`) lower to WASI imports, and how imports are
  modelled: the analogue of the Linux syscall model for x86.
- Binary emission: a certified encoder of the module format, or emitting
  the text format and trusting an assembler for the first round (the x86
  side's history with its assembler is the precedent).

## What it assumes from elsewhere

- **[[wasm-build]]** owns running the checker in a browser. Assumed here:
  nothing; the two are independent, and meet only in the playground.
