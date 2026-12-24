---
title: The one-thread view covers only part of the integer instructions
status: open
labels: [native,proofs]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-24
milestone: [nc-way-down]
---

`Act` (`lib/x86/Thread/Act.hthr`) says what an instruction does to one thread. These forms need
`Need::never` there, so nothing can be proved about code that has them:

- BSWAP, MOVBE, XCHG
- BT, BTS, BTR and BTC
- ANDN, BEXTR, BZHI, BLSR and its relatives, PDEP, PEXT
- CRC32, which one of the compiler's test programs may want
- MULX, ADCX, ADOX, SHLD, SHRD, RCL, RCR
- LEAVE, pop to memory, the short LOOP and JRCXZ jumps
- locked forms, FS and GS, 32-bit addresses, string instructions, vectors, and the APX forms

To add one that only uses registers and memory:

1. its case in `Act`, from the model's own arithmetic
2. the same case in `Eager`, and in `Mirrors` below it
3. its case in the matching file of `lib/x86/Thread/Insn/`, which proves that the model does this
4. what it can change, in `Touches`

String instructions, locked forms and vectors need more. A string instruction can be interrupted halfway, a
locked access is a different event in memory, and `View` keeps the vector registers as one value that isn't touched.
