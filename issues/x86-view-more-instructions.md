---
title: Instructions that the one-thread view of the processor doesn't cover
status: open
labels: [native,proofs]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-24
milestone: [nc-way-down]
---

`Act` (`lib/x86/Thread/Act.hthr`) says what an instruction does to one thread. An instruction that it doesn't cover needs
`Need::never`, so nothing can be proved about code that has it.

[The list of what is covered](../docs/native/x86-instructions.md#what-is-covered) has grown by the bit instructions, MULX, ADCX and
ADOX, double shifts, vectors of 128 and 256 bits, SHA, AES, PCLMULQDQ, floating point, and MOVS and STOS with REP.

## Still missing

With registers and memory only, so [a recipe](../docs/native/x86-instructions.md#adding-one) each:

- RCL, RCR, LEAVE, POP to memory, LAHF
- JRCXZ and the LOOP jumps
- LDMXCSR and STMXCSR, once a program may change how it rounds
- HADD, DPPS and their relatives, estimates (RCPPS), F16C
- PCMPESTRI and its relatives, masked moves, gathers

Needing something new in the view:

- FS and GS: the two bases, which the operating system sets. Thread-local variables need them
- 32-bit addresses
- AVX-512: ZMM registers, XMM16 to XMM31 and the masks
- x87 and MMX: the register stack
- non-temporal stores: they are a different event in memory
- LODS, CMPS and SCAS, which load into a register or stop at a comparison
- MOVS and STOS downwards, and MOVS between ranges that overlap. The proof lets the stores of a batch happen in any order

For later work on several threads: locked forms, and XCHG and XADD with memory.

No plan: the APX forms.

## Workaround

None is needed in proofs. The compiler has to choose among the instructions that are covered.

## Done when

Each of these is covered, or an issue of its own says why it waits.
