---
title: Catch a binary search bug and run a verified checksum
reviewed: 2026-12-17
---
## Done when
You can break binary search by changing one line, see the numbers that make it fail and prove the fix. Then you can compile a checksum to native code, run it on your own input and see exactly what Heather proved about it.

## Evidence
The examples already prove why one midpoint formula overflows and the other works. Heather can also compile CRC-32 and check that the fast table lookup agrees with the simple bit-by-bit calculation.

## Remaining
Turn those two examples into short demos people can try themselves. Show the expected output, give them something interesting to change and make sure both demos still work with the release.

## Resume
Try changing the midpoint in `examples/binary-search/search.hthr`. Check whether the diagnostic shows a counterexample or the reader needs the explicit witness. Run `examples/owned-native/crc.hthr` on 123456789, then a different input, and compare with zlib.

## Handoff
These are proposed examples for v0.1. See `crates/cli/tests/readme.rs`, `crates/cli/tests/native_dropin.rs` and [[readme-and-presentation-upkeep]]. Exercise commands and outputs from the release instructions as well as checking snippets. Distinguish the algorithm theorem from the generated machine-code certificate.
