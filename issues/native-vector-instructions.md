---
title: Vector instructions in compiled Heather: byte scanning, table probes, AES
status: open
labels: [native,compiler,x86,arm64,simd]
area: heather-in-heather
created: 2026-12-10
updated: 2026-12-10
---

The generated x86-64 model has SSE and AVX (`PCMPEQB`, `PMOVMSKB`, the
packed moves and logic, FMA, gathers), AES and `PCLMULQDQ`; the A64 model
has ASIMD with AES, SHA and PMULL behind its feature record.
[[verified-lowering-instruction-coverage]] records vector instructions as
not scheduled; this issue is where they get scheduled, now that their
semantics no longer has to be written by hand.

## Candidates, by how directly the library wants them

1. **Byte scanning**: the lexer's scanner and `memchr`-shaped loops,
   sixteen bytes at a time with compare and move-mask.
2. **`SwissTable` group probes**, which are the same compare and
   move-mask over control bytes.
3. **AES rounds** for the crypto milestone, on both ISAs.

## What it needs

- Vector registers in the compiler's machine state and calling convention
  (which are callee-saved, alignment of loads).
- A value-level meaning for each instruction used, proved against the
  generated model, so program proofs talk about sixteen bytes and not
  about a 128-bit word.
- A feature guard: code using an extension is correct on processors that
  have it. A64's model takes the feature record explicitly.

## Not here

- SHA extensions on x86-64 and AVX-512 are not in the generated model.
- Timing. The model says nothing about it, so constant-time claims for
  vector code stay with [[native-constant-time]]. Minus (2026-12-10):
  wanted eventually, not yet.
