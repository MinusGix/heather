---
title: Deduplicate repeated compile-owned certificates and batch native_linked exports
status: closed
labels: [performance,testing,native]
area: infrastructure
created: 2026-12-04
updated: 2026-12-04
---

After `aa168ef68`, `crates/cli/tests/native_owned.rs` (53.5s) and `crates/cli/tests/native_linked.rs` (39.6s, with `linked_exports_are_what_the_compiler_emits` the #1 slowest individual test) remain the top native suite targets.

- In `crates/cli/tests/native_owned.rs`, `owned_kernels_exit_with_their_answers` (32s) compiles the same function repeatedly only to vary `--arg` (`ident_end` 4x, `first_word_at`/`field_width`/`ident_end_brk`/`lower_prefix`/`wide16` 2x each), and `owned_kernels_write_their_buffers_in_place` and `owned_kernels_link_from_c` re-certify the same `kernels.hthr` functions again.
- In `crates/cli/tests/native_linked.rs`, `linked_exports_are_what_the_compiler_emits` spawns one `heather` subprocess per row in `EXPORTS.tsv` + `OWNED.tsv`, paying per-row IPC, snapshot clone, and certificate elaboration overhead.

## Direction

1. Reuse certified `compile-owned` routine certificates when only `--arg` / ELF harness packaging changes (or cache verified certificate verdicts/images across `--arg` invocations while still kernel-checking every unique routine certificate).
2. Reduce per-export overhead in `native_linked.rs` (e.g., grouping exports by source module or supporting batched compilation over one loaded world snapshot).

## Done when

Both `native_owned.rs` and `native_linked.rs` drop substantially in warm `scripts/test` runs without weakening any kernel check or assembly comparison.

## Log

- 2026-12-04: Routed compile-owned certificates through SemanticSession::check (check_file_to) with SharedDeltaCache in NativeDaemonCtx, round-robin interleaved native_linked exports across source modules, and added per-binary bounded_compile_slot concurrency gating.
