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
