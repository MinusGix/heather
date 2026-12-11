---
title: Formalize a small JIT compiler against the x86-64 model
status: open
labels: [native,x86,jit,horizon]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-10
---

Minus (2026-12-10): with a model of x86-64 that covers what real code
generators emit, formalizing a JIT compiler (V8's, LuaJIT's) becomes much
more sane.

Why the model changes this. A JIT's correctness statement is about bytes
it writes at run time and then jumps to. That needs three things the
hand-written model was not built for and the generated one has: a decoder
for whatever the JIT emits and not only what Heather's compiler emits;
memory with permissions, so "these bytes were written, then made
executable, then fetched" is a statement in the model (the generated step
checks fetch, load and store permissions and faults otherwise); and the
vector and floating-point instructions a JIT uses for numbers.

## What a first result could be

Not V8. A small trace or template JIT for a toy bytecode, written in
Heather or lifted from a small C one, with the theorem that running the
emitted code from the generated step refines the interpreter. The
interesting parts are the ones every JIT has: code buffers, patching a
jump after the fact, guards that exit to the interpreter.

## Open, and probably where the work is

- Self-modifying code. The generated model fetches from memory each step,
  so it describes patching; whether it describes the processor's
  requirements around it (serialising after a write to code) is not
  checked.
- The interpreter and JIT share a heap; this meets the memory model
  milestone (`hih-memory`).
- Whether lifting an existing JIT's emitter ([[foreign-binary-contracts]])
  is more realistic than writing one.

Horizon work; filed so the idea has a home.
