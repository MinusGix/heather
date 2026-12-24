---
title: Use Heather’s SHA-256 for the compiler cache
reviewed: 2026-12-17
milestone: [crypto-hash, nh-library]
needs: [shared-lowering]
---
## Done when
You can rebuild Heather and keep using your existing cache. Heather computes the same keys as Rust, even when it reads a file in pieces.

## Evidence
Heather’s SHA-256 runs as native code and has a proof for hashing a stream of bytes. The cache still uses the Rust version.

## Remaining
Measure the cost on a real build with the current compiler. Make sure Heather can still build from scratch before its own hash function is available.

## Resume
Trace `crates/cache/src/sha256.rs` into the cache and build script. Compare keys across chunk boundaries and warm and cold builds. Check whether calls or hashing dominate.

## Handoff
See [[sha256-linked-into-cache]], [[linked-sha256-speed]], `lib/native/crypto/sha256_stream_agreement.hthr` and `docs/archive/native-benchmarking.md`. Remeasure after the backend migration.
