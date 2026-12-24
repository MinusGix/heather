---
title: Compile Heather programs to WebAssembly
status: open
labels: [wasm,native,backend,design]
area: heather-in-heather
created: 2026-12-09
updated: 2026-12-24
milestone: [none]
---

Someone with a Heather program wants to run it in a browser. `lib/native` makes x86-64 code, which
doesn't help there. This is a direction and not planned work. [[wasm-build]] is something else: it
runs the checker in a browser.

Why WebAssembly fits well:

- **It has an exact definition.** The standard contains a formal semantics, which has been checked
  in Coq and Isabelle (WasmCert).
- **It has blocks and loops and no free jumps**, like the compiler's own language (`Native::Code`).
  It has locals and no registers, so no register allocation is needed.
- **An access outside memory stops the program**, so the theorem is "never stops" and not "never
  touches".
- **The playground could run compiled code** beside its proof.

To decide before starting:

- which part comes first: probably integers, locals, blocks, one memory, no tables and no floats
- how input and output work: WASI, as Linux's system calls do for x86
- whether Heather writes the binary format itself, with a proof, or the text format

The text before the move to K1: `git show legacy-final-2026-12:issues/wasm-codegen-backend.md`.
