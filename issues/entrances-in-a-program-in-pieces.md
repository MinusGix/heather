---
title: A program in pieces can't call a routine on a part of the memory from Linux
status: closed
labels: [native,memory]
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
area: heather-in-heather
---

**Done on 2026-12-24.** A program with memory from Linux calls routines through their second entrance ([how](../docs/native/compiler-design.md#more-memory-while-the-program-runs)). `heather build` makes a program in pieces, one proof for each routine, and refused such a call.

Now `Contents` has a list of entrances beside its list of system calls, and `doors_fit` tests what `compile_with` tests of them. The generator finds them in the code of the routines. `heather build lib/native/examples/primes/on_linux.hthr` makes the primes on this memory, 43 routines, with the theorem about the whole file. The test is `a_program_gets_its_memory_from_linux`.
