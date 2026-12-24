---
title: native_linked: four cold SHA-256 certificates at once exceed a 15 GiB box
status: closed
labels: [native,testing,performance]
area: heather-in-heather
created: 2026-12-02
updated: 2026-12-24
---

`crates/cli/tests/native_linked.rs` (`linked_exports_are_what_the_compiler_emits`) failed in a plain `scripts/test` on a 15 GiB box with nothing else running (2026-12-02). One `compile-x86` child, `Sha256::finish`, was killed by the cgroup OOM killer, so the failure carries an empty stderr. The same target passes when run alone.

Measured one at a time, each with a fresh `--cache-dir`:

- `Sha256::finish` peaks at about 6 GiB RSS, cold (`lib/native/crypto/sha256_stream.hthr`). The binary built at the session's base (034b8c47b) and the one with this session's kernel changes measured the same, within 1%, so this is not a regression of those changes.
- About 3.5 GiB, warm.

What adds up:

- The test runs four compilers at a time (the `for _ in 0..4` scope), and its comment sizes that on the library gate's width.
- The SHA-256 rows are several times the scanner's.
- `library.rs` runs in parallel, with three `heather check` processes close to their 300 s CPU rail.
- Several cold SHA certificates together, plus the library gate, pass the box's memory.

Options:

- size the worker count by the rows' measured peak, or by available memory, rather than a constant 4;
- give the SHA-256 rows a width of their own;
- lower the certificate's peak (see [[native-certificate-whole-program-evaluations]]).

Done when a plain `scripts/test` on a 15 GiB box passes `native_linked` without a rerun.

## Log

- 2026-12-24: Closed: this can't come up any more. The four large compiler processes are gone; running tests are now counted by memory. docs/native/compiler-design.md §12 (bytes proved inside lib/native, no separate compiler process); scripts/run-test-binaries starts a program only if its last peak fits
