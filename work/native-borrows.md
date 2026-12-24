---
title: Return a borrowed slice to Rust without copying
reviewed: 2026-12-23
milestone: [nc-ownership, nc-way-down]
---
## Done when
A Rust caller can ask Heather for a piece of a buffer and use it as a normal slice. Rust won’t let the caller free the buffer while that slice is in use.

## Evidence
The old compiler could lend a Rust slice or a record to Heather and return numbers. It never returned a slice. The new one proves machine code for routines that read and write lent buffers, and doesn't write an object file or a Rust wrapper yet.

## Remaining
Object files, then a wrapper for Rust. After that this question: keep track of the original buffer and the bounds of the result, and check what happens when two buffers were passed in and when the result is empty.

## Resume
Nothing can be linked yet, so start with the statement. Write a routine that returns where a line ends in a lent buffer, as an offset and a length, and prove both within bounds. See what `by read` says about it in a file beside `lib/native/examples/lending.hthr`.

## Handoff
See [[native-library-exports-design]], §12 and §13 of the [design](../docs/native/compiler-design.md) and [native-way-down](native-way-down.md). §7 of `docs/native/owned-native-cli.md` has the rules of the old wrappers. Refuse a safe wrapper when origin, bounds or lifetime are ambiguous. Keep ownership transfer separate.
