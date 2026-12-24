---
title: SHA-256 as proved machine code that is fast enough to use
status: open
labels: [cryptography, native, x86, compiler, lost-in-cutover]
area: heather-in-heather
milestone: [crypto-hash]
created: 2026-11-10
updated: 2026-12-24
---

Someone who wants to hash a file with proved code can't do it today. Only the specification is there
(`lib/std/crypto/sha2.hthr`), and the checker can evaluate it.

The previous toolchain compiled a whole streaming SHA-256 (init, update, finish) and proved that the
32 bytes it leaves are `Sha2::digest` of the message, for any number of parts. It was linked into
Rust and compared with the `sha2` crate at every length up to three blocks. All of it is gone except
the specification and the theorems about reading a message in parts
(`lib/std/crypto/sha2_stream.hthr`). SHA-256 is now one of the programs that decide whether the new
compiler is good enough (`docs/native/compiler-design.md` §16).

## What it needs from the compiler

- tables of constants, for the 64 round constants
- calls, or everything inlined ([[x86-calls-stack-frames]])
- rotates and byte swaps as single instructions ([[x86-narrow-and-rotate-forms]])
- a small array that is changed in place, for the state and the schedule

## Speed

The old code was correct and slow. At first it did 6.5 MB/s with 215,898 instructions for a block of 64
bytes. The last record (2026-12-06, a Xeon at 2.3 GHz) is 30 MB/s with 49,497 instructions, next to 278 for a plain
version in Rust and 1,861 with the processor's SHA instructions. What the old notes named as slow:

- words read and written a byte at a time, with a check for each byte
- the eight working variables moved through memory in each round
- registers saved around small calls
- constants loaded as 64-bit immediates

`lib/x86` has the SHA instructions, so a version that uses them can be proved too
([[native-vector-instructions]]).

## Done when

SHA-256 and SHA-512 compile, a theorem says that they compute `Sha2::digest`, the published vectors
pass on the compiled code, and its speed is measured next to a scalar C version.

## Worth reusing

`git show legacy-final-2026-12:lib/native/crypto/sha256_stream_agreement.hthr` (`Sha256::digest_spec`,
`linked_digest`) and `sha256_agreement.hthr` beside it, for the invariants of each loop.

The text before the move to K1: `git show legacy-final-2026-12:issues/sha2-compress-native.md`.

## From merged issues

- [[linked-sha256-speed]]: Counted on 133,615 instructions a block: 15,424 cleared the upper bits of a byte that was already clean, 15,264 formed the address of a byte, and 10,534 were loads and stores of the stack frame. A tool that counts instructions exactly (callgrind) was a better guide than time on a shared machine.
- [[sha256-linked-into-cache]]: The first user is heather's own cache (crates/k1-modules/src/storage.rs): two inputs with the same hash there mean a wrongly accepted proof. Switching to the proved code changes what has to be trusted, so it is off until Minus turns it on. The build script and other processors keep the Rust version, which is also the comparison: every key must stay the same.
