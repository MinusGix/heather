---
title: Call the same generic ring buffer from Rust with two element types
reviewed: 2026-12-23
milestone: nh-ownership
---
## Done when
You write `push` once in Heather and call it from Rust on both signed and unsigned 64-bit integers.

## Evidence
The Rust test starts halfway through a four-slot buffer. Pushing 11, 22, 33 and 44 wraps around to give `[33, 44, 11, 22]`. A fifth push fails and leaves the buffer alone. The signed version also wraps around, even with the smallest possible 64-bit integer.

## Remaining
Adding another type still takes a separate proof that the Rust call matches the Heather function.

## Handoff
This was done in the previous toolchain and went away with it on 2026-12-21. The files are in the tag `legacy-final-2026-12`: `poly_ring_push_u64_and_i64_execute` in `crates/linked/tests/poly_linkage.rs`, and `lib/native/data/poly_containers_native.hthr`. In the new compiler, one generic routine at several types is part F of the [design](../docs/native/compiler-design.md).
