---
title: Compare compiled code on other processors and under emulators
status: open
labels: [native,x86,testing,semantics]
area: heather-in-heather
milestone: [none]
created: 2026-12-11
updated: 2026-12-24
---

The model in `lib/x86` agrees with the processors that it was compared with
(`docs/native/rattle-x86-port.md`). People run programs elsewhere too: on AMD chips and old Intel
ones, under QEMU, under Rosetta on a Mac, on gVisor and WSL1. A theorem about compiled code is of no
use there if that environment computes something else.

Comparing environments with each other finds this without any model. Where two differ, one of these
must hold: the model leaves it open, the compiler never uses it, or the theorem names the assumption.

## Measured so far

An Intel Xeon against `qemu-x86_64` 8.2.2 on 238,256 floating-point cases (2026-12-11):

| MXCSR | Differ | What |
|---|---|---|
| default | 480 results | two different NaNs: the processor returns the first, QEMU the larger |
| default | 39,064 flags | the flag for denormal operands, which QEMU never sets |
| DAZ and FTZ set | 5,715 more results | MIN and MAX of a denormal, and 16-bit conversions |

Three compiled tools of the old toolchain (`wc -l`, `echo`, `cat`) gave the same output on both.

## The most likely problems

- **At the start and in system calls:** what registers hold at the start, RCX and R11 after
  `SYSCALL`, pages of 16 or 64 KiB, short reads.
- **Flags that the manual leaves open**, after shifts, multiplication, division and bit scans.
- **`LZCNT` and `TZCNT`** are `BSR` and `BSF` on older chips, with other results and no fault. The
  compiler either uses only what every 64-bit chip has, or its theorem names the features.
- **Division:** an ARM host has no trap for it, so an emulator must make one.
- **`RCPSS` and `RSQRTSS`** differ between Intel and AMD on purpose.
- **Threads:** QEMU on ARM doesn't keep x86's memory order.

## What to do

1. Run `scripts/rattle-import/hardware.py` on more machines: an AMD chip
   ([[x86-hardware-check-without-avx512]]), an old one, QEMU, and Rosetta if someone has a Mac.
2. Run whole compiled programs there, once there are some.
3. Keep one table of the differences and what was decided about each, in
   `docs/native/system-contract-design.md` §7.

## Done when

The table covers the instructions that the compiler uses, for Intel, AMD, QEMU and Rosetta.

The text before the move to K1: `git show legacy-final-2026-12:issues/execution-environment-differences.md`.
