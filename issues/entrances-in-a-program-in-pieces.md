---
title: A program in pieces can't call a routine on a part of the memory from Linux
status: open
labels: [native,memory]
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
area: heather-in-heather
---

A program with memory from Linux calls routines through their second entrance ([how](../docs/native/compiler-design.md#more-memory-while-the-program-runs)). The compiler can do that if it makes the program in one go. `heather build` makes it in pieces, one proof for each routine, and there such a call is refused (`no_entrances` in `lib/native/object/placed.hthr`).

So the primes on this memory are a file that runs, and what it does is proved, but there is no theorem that these bytes are that program ([linux_file.hthr](../lib/native/examples/primes/linux_file.hthr)). In one go it takes 394 million steps, and one proof may take 100 million.

## What to do
- `Contents` gets a list of entrances beside its list of system calls. Their code comes after that of the system calls. It is 19 bytes each, so where the first routine starts is known before there is any code.
- For each entrance the file tests what `compile_with` tests (`entrance_ok`): the routine is there, it takes the buffer first, and what its callers are told fits.
- `made` tests of each routine that the entrances that it calls are in the list.
- The generator in `crates/k1-cli/src/build/native.rs` writes the list.

Done when `linux_program` has its theorem in pieces, and the example in `linux_file.hthr` says so.
