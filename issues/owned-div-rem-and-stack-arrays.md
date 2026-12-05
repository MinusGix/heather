---
title: owned fn / bytes_level: word div/rem and small stack-allocated fixed arrays
status: open
labels: [ownership,native,bytes-level,x86]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-05
---

Two low-level primitives still missing from `owned fn` / `bytes_level` that
force awkward workarounds in real programs:

1. **Unsigned and signed word division & remainder (`div` / `rem`):**
   Today `wc_c` (`examples/owned-native/filters.hthr`) formats decimal digits
   by repeated subtraction because division isn't in `owned`'s / `bytes_level`'s
   primitive ops, and hash tables (`h % cap`) can only use power-of-two masks.
   Bring `DIV`/`IDIV` (with non-zero / no-overflow guards) into `bytes_level`
   and `owned.hthr` alongside [[x86-idiv-signed-division]] and
   [[function-ir-divide-rows-remaining]].
2. **Small fixed stack-allocated arrays (`[u64; N]` / `[u8; N]`):**
   Allow a routine to allocate a small fixed-size scratch buffer (e.g. 21-byte
   decimal formatting buffer, SHA-256 64-word schedule, small lookup table)
   directly in its stack frame without requiring the caller to pass a
   pre-allocated buffer or needing heap `Fresh` allocation.

## Related
- [[owned-ergonomics-and-magick]]
- [[x86-idiv-signed-division]]
- [[function-ir-divide-rows-remaining]]
- [[rt-fixed-arrays-and-tables]]
- [[owned-io-fresh-buffers]]
- [[native-owned-cold-images-oom]] (its native test can OOM with cold images)

## Log

- 2026-12-05: Part 1 (unsigned) landed. `/` and `%` on words reflect to `Prim::PUDiv` / `PURem` (body.hthr, owned.hthr `op_of_name`), meaning Heather's total `BitVec::udiv`/`urem` (by zero: all ones / the dividend). Placement (`divide_nodes`, placement.hthr) guards the divide branch-free: e = ((ones ^ b) & (b - 1)) >> 63 is 1 iff b = 0, the machine divides by b | e (never zero), and the result is patched with the mask 0 - e (quotient | mask; remainder | (a & mask)). The stage lemmas (`udiv_nodes_run`/`urem_nodes_run`, placement_leaves.hthr) rest on `bv_decide` facts in lib/std/bitvec/bitvec_zero_mask.hthr; narrow (u8/u16/u32) division divides zero-extended at 64 bits and settles (`BitVec::resize_udiv`/`resize_urem`, lib/std/bitvec/bitvec_div_resize.hthr). The untrusted planner now saves values a row's fixed register writes clobber (`instr_row_writes`, bytes_level_plan.hthr), needed for DIV's RAX/RDX. Customers: examples/owned-native/arith.hthr (`gcd`, `digit_sum`, `decimal_len`, `buckets` with `key % cap` for any cap, `div32`), each compiled, kernel-checked with no axiom and run in crates/cli/tests/native_owned.rs; probes in lib/_tests/lang/ownership/owned_div_tests.hthr. Left here: signed division (owned has no signed words; [[x86-idiv-signed-division]]) and part 2, stack arrays. The `wc_c` rewrite waits on [[owned-word-width-casts]].
- 2026-12-05: `wc_c` now spells its digits with `% 10`, `/ 10` and `.as_u8()` ([[owned-word-width-casts]]). Still open here: signed division and part 2, stack arrays.
