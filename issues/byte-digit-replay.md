---
title: Replay the ASCII digit test under the standard reference budget
status: closed
labels: [library,kernel,performance]
created: 2026-12-30
updated: 2026-12-30
---

A JavaScript property key needs the decimal digits of an integer. Replaying
the complete dependency tree stopped at `BitVec::is_digit_iff` and lost
`digit::is` and `decimal::is_digits` with it.

## Reproduce

On clean master `8f47c229e31014e7cb79ef444e9b673fa21b0dc3`, check
`lib/std/data/bitvec/byte.hthr` with `--wire-out` and replay the file
using the reference kernel at default fuel. Global 2468 of 2469 consumes
the 100 million steps. The arena accepts the same file.

## Resolution

In `1fd3a9704`, prove the range test for arbitrary natural bounds and use
`byte_range_value` once for the two literals. This preserves the statement
and costs 46,288 reference steps. Both Rust kernels and the Lean checker
accept the entire file and the JavaScript index formatting proofs.
