---
title: Reconcile native_tools.rs GNU head/wc oracle tests with coreutils 9.11
status: closed
labels: [testing,native,robustness]
area: infrastructure
created: 2026-12-04
updated: 2026-12-04
---

On hosts with GNU coreutils 9.11 (e.g., NixOS), two tests in `crates/cli/tests/native_tools.rs` fail when comparing compiled Heather `head`/`wc` binaries against host `/usr/bin` / `$PATH` `head` and `wc`:

1. `compiled_head_takes_its_count_as_gnu_head`: `LC_ALL=C head -n 18446744073709551616 <<< "a"` now exits `0` on GNU coreutils 9.11 (clamping or accepting arbitrary-precision counts) instead of failing with exit `1` as on older coreutils.
2. `compiled_wc_prints_counts_as_gnu_wc`: `printf '\x01 a\x80b \xff\x00' | LC_ALL=C wc` prints `0 3 8` on GNU coreutils 9.11 instead of `0 1 8`, because coreutils 9.11 changed how `iswprint`/`isprint` treats non-ASCII / control bytes under `LC_ALL=C`.

## Direction

Inspect both tests in `crates/cli/tests/native_tools.rs` and the corresponding Heather implementations in `lib/native/native_tools.hthr` to decide whether to update the Heather tools' specification or pin/document the oracle contract for non-portable coreutils 9.11 edge cases so `scripts/test` exits 0 cleanly on both older and 9.11 coreutils.

## Done when

`scripts/test -p heather-cli --test native_tools` passes cleanly on GNU coreutils 9.11 as well as earlier GNU coreutils releases.

## Log

- 2026-12-04: Updated compiled_wc_prints_counts_as_gnu_wc and compiled_head_takes_its_count_as_gnu_head in crates/cli/tests/native_tools.rs to check the proved classic LC_ALL=C / EOVERFLOW contracts on all coreutils versions while comparing against host GNU wc/head wherever contracts agree. Full scripts/test now exits 0 (4286 passed, 0 failed).
