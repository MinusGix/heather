---
title: Link sort_u64 for the native data-structure bench: compile-owned cost and open precondition
status: closed
labels: [ownership,native,linking,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-24
---

`sort_u64` (examples/owned-native/nested.hthr, in-place insertion sort) is
the next algorithm the native data-structure bench
(`crates/linked/benches/native/data_structures.rs`, `scripts/bench-native
--data-structures`) wants linked: its workloads (random, sorted, reversed,
duplicates at 256 and 4096 elements) are already registered there with
Rust insertion-sort and `slice::sort_unstable` rows, and linking it is one
line of `crates/linked/generated/OWNED.tsv` plus one `Impl` row. Two things
keep it from being a clean link today:

1. **Compile cost.** `heather compile-owned examples/owned-native/nested.hthr
   sort_u64 --symbol sort_u64 --asm … --cache` took 6.5 minutes wall
   (7m14s user) on the cloud box, over the `--limits dev` 120 CPU-second
   rail (killed there). Every OWNED.tsv row is recompiled by
   `crates/cli/tests/native_linked.rs` and `scripts/linked` (cached by
   input hash there, not in the gate), so this row would add minutes to the
   native gate. `uf_find` / `uf_union` are far cheaper.
2. **Open precondition.** The `.s` states `precondition: open: no
   sort_u64_pres_total (SpecTotal) states spec_pres in closed form`, so
   `heather_cli::linked::owned_rs` would emit an `unsafe fn` wrapper and the
   bench would need an `unsafe` block under the crate's
   `unsafe_code = "deny"`. `lib/_tests/lang/ownership/owned_union_find_pres_tests.hthr`
   is the worked closed-form proof (≈500 lines) for the union-find pair.

## What is wanted

- Find where the 6.5 minutes go (`--timings`), and bring `sort_u64` under
  the dev rail.
- A `sort_u64_pres_total` (or the generic closed-form lemma
  [[owned-linked-closed-form-precondition]] asks for), so its wrapper is safe.
- Then link it and add the `linked` row in `data_structures.rs` (the
  comment at the sort structure names the line).

## Related
- [[owned-linked-exports]]
- [[owned-linked-closed-form-precondition]]
- [[owned-nested-loop-mut-buffer]]

## Log

- 2026-12-24: Closed: merged into [[native-reader-one-loop-for-all-values]]. The sort can't be compiled until its loop is read once
