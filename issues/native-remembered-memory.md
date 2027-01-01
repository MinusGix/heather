---
title: Rechecking remembered calls in the native library exceeds the memory limit
status: open
labels: [k1,testing,performance,memory]
area: kernel
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## Wave A regression

Run `RUST_TEST_THREADS=1 scripts/test --release -p heather-k1-modules --test remembered -- what_is_remembered_holds_in_native --exact --nocapture --test-threads=1`. Each suite already has a mutex and uses several workers inside the fast kernel. This host runs four workers.

At `881705b8dac1`, all three tests in the binary passed with a reported 2.7 GiB peak. In the full run with the Wave A changes through `fedc95fe3` the binary aborted at 8.3 GiB trying to allocate 687,865,872 bytes. Running just native in release mode with the kernel at `bc033af81` and the change to compare Nat recursions in `88c05513b` reproduced it. The process reached 9,165 MiB resident and requested a 1 GiB allocation with about 12,006 MiB of virtual memory already in use. The cap is 12 GiB. There was no cgroup OOM kill.

The test discovers 1,351 files including imports and builds what is missing. The single-threaded pass over signatures and definitions finished below 2 GiB resident. The large growth came during the four-worker replay of theorem bodies in `Doubting::finish`. The ordinary library check passed. The test checks both types and results and requires zero unfinished comparisons. Keep those checks and the cap.

## One proof

The 1,351 files gave 46,687 declarations and 60,775 slots. Rechecking them in reverse slot order on one worker showed the growth in [Native::Spread::halves_lanes](../lib/native/machine/lanes/shorter.hthr). During a VM comparison the total number of value, thunk, environment and key entries passed 50 million. The number of delayed open calls stayed at 2,666.

To isolate it, keep the theorem and its dependencies, using the statements of opaque imports as assumptions. Remap constant slots in dependency order. This gave 37,238 bytes of K1 wire with 213 declarations, 327 slots and 21 assumptions. For a comparison on the same input, check the prefix and enable `Arena::doubts` on the final theorem. On master `1ab363b1e600165c73351bb27f336e1a42542938` this took 0.09 CPU seconds and 8 MiB including the prefix. It compared 28 types, 122 calls, 45 computed results and 8 VM results, with no unfinished comparisons.

### 🔴 ALSO FAILING ON MASTER

On that same master commit the small kernel reached its limit on the last theorem (1 of 327 entries) with both `heather replay --allow-axioms --fuel 5000000` and `--fuel 100000000`. The fast-kernel memory regression is specific to Wave A.
