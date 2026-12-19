---
title: Return a borrowed slice to Rust without copying
reviewed: 2026-12-17
milestone: [nh-library, nh-ownership]
---
## Done when
A Rust caller can ask Heather for a piece of a buffer and use it as a normal slice. Rust won’t let the caller free the buffer while that slice is in use.

## Evidence
The generated Rust wrappers can lend Heather a slice or a record. They can return numbers. A returned slice also needs a lifetime tying it to the right input.

## Remaining
Keep track of the original buffer and the bounds of the result. Check what happens when two buffers were passed in and when the result is empty.

## Resume
Start with a read-only subrange in `examples/owned-native/borrowed.hthr`. Trace its origin through `crates/cli/src/linked.rs` and try using the result after dropping the owner in a Rust compile-fail test.

## Handoff
See §7 of `docs/native/owned-native-cli.md` and [[owned-fn-source-pin]]. Refuse a safe wrapper when provenance, bounds or lifetime are ambiguous. Keep ownership transfer separate.
