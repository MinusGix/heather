---
title: The kernel compares a long computation with itself part by part, without sharing
status: open
labels: [kernel,conversion,performance]
area: kernel
created: 2026-12-22
updated: 2026-12-22
---

`Refl(a, x)` against `x' == y` makes the kernel compare `x` with `x'` and with `y`. When `x` is a long
computation that hasn't been run, such as 64 instructions of an x86 program run on an unknown state,
the time grows exponentially with its length:

| Instructions | Kernel time |
| --- | --- |
| 32 | 25 ms |
| 64 | 12.8 s |
| 128 | stopped at the size limit |

The elaborator now gives `Refl` the shorter side (`Arena::shorter`), and the same proofs take about 5 ms and
7 ms at 64 and 128. That avoids the case and doesn't fix it. A proof with a long computation on both sides,
or one written by hand with the long side in `Refl`, still meets it.

The same thing happened once more after that change. Each write to a register was a `match` on the size of
the operand that mentioned the old value in some branches, so 48 additions to one register reached the size
limit. `Eager::writeGpr` now takes the size apart first, and mentions the old value only for the sizes that
keep some of it. A chain of 8-bit or 16-bit writes to one register still mentions it, and hasn't been measured.

To see it, let `Refl()` build `Refl(a, x)` in `crates/elab-v2-arena/src/lib.rs`, as before that change, and check a
`Program::run` over 64 instructions that aren't jumps (`lib/x86/Thread/Program.hthr`).

A small copy didn't show it: 24 nested `f(x, x)`, computed by two functions that are written the same and
compared, take no time.
