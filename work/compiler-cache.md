---
title: Use Heather’s SHA-256 for the compiler cache
reviewed: 2026-12-23
milestone: crypto-hash
needs: [native-way-down]
---
## Done when
You can rebuild Heather and keep using your existing cache. Heather computes the same keys as Rust, even when it reads a file in pieces.

## Evidence
The specification of SHA-256, and hashing in pieces, are in `lib/std/crypto`, with proofs that the pieces give the same words. The compiled version belonged to the old compiler and is gone. The cache uses `crates/elab-v2-arena/src/sha.rs`, in Rust.

## Remaining
Compile it again, with a table of constants and calls, which the new compiler refuses today. Make sure Heather can still build from scratch before its own hash function is available. The old compiled version was far slower than the one in Rust, so speed decides whether this is worth it.

## Resume
Write `compress` with words in the style of `lib/native/examples/crc32.hthr`, prove it equal to the one in `lib/std/crypto/sha2.hthr`, and see what `by read` refuses. That is also one of the six programs that judge the new compiler.

## Handoff
See [[sha256-linked-into-cache]] and [[linked-sha256-speed]]. The old native version and its proofs are `git show legacy-final-2026-12:lib/native/crypto`. Who calls the hash: `crates/k1-modules/src/lib.rs`.
