---
title: Catch a binary search bug and run a verified checksum
reviewed: 2026-12-23
---
## Done when
You can break binary search by changing one line, see the numbers that make it fail and prove the fix. Then you can compile a checksum to native code, run it on your own input and see exactly what Heather proved about it.

## Evidence
- The midpoint bug can be shown today. `by bv_decide` refuses `lo <= ((lo + hi) >> 1)` for 64-bit words and answers with `lo = hi = 9223372036854775808`. It proves the version that doesn't overflow.
- CRC-32 with its table is in `lib/native/examples/crc32.hthr`. The kernel computes the known answer for `123456789`.
- Neither runs as machine code yet. The new compiler accepts binary search, and refuses CRC-32 because of its table of constants.

## Remaining
Turn those two into short demos people can try themselves. Show the expected output, give them something interesting to change and make sure both still work with the release. The proof that the table agrees with the bit-by-bit calculation was in the old library.

## Resume
Write the midpoint example as a file in `examples/first-steps`, next to `omega_broken.hthr`: the false claim, its answer, the repair. For the checksum, prove that one table entry is eight steps of `crc_step`, for all 256 entries. Running it waits for tables in [native-way-down](native-way-down.md).

## Handoff
These are proposed examples for v0.1. `crates/k1-cli/tests/front_door.rs` checks `examples/first-steps` and the README, so put them where it looks. The old versions, which need the tag, are `examples/binary-search` and `examples/owned-native/crc.hthr`. See [[readme-and-presentation-upkeep]]. Keep the theorem about the algorithm apart from the one about the machine code.
