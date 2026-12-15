---
title: Split slot map emission and indexed heap header proofs to restore owned export regeneration
status: closed
labels: [native,ownership,certificate]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-15
updated: 2026-12-15
---

Rebuilding all owned entries after the merge at `e88963952` exposed two
kernel fuel failures, each for both the `i64` and `u64` instances of
`lib/native/data/poly_soa_containers_native.hthr`.

- `poly_slotmap_insert_*` stopped at `_k0_t88` when converting
  `emit_framed_instrs_append_of` to the leaf's `emit_by` result.
- `poly_iheap_insert_*` stopped at `_rhc_0_41` computing
  `bytes_level_replay::conjecture_header` for a loop.

The original assembly used frames for these entries. The failures occurred
before any direct System V proof. Both unsigned examples also failed with
assembly output disabled. Check all four from a release build.

```sh
for f in poly_slotmap_insert_u64 poly_slotmap_insert_i64 poly_iheap_insert_u64 poly_iheap_insert_i64
do
  target/release/heather compile-owned --limits dev,cpu=1500 --kernel-workers 1 \
    --cache-dir target/native-images lib/native/data/poly_soa_containers_native.hthr "$f"
done
```

## Log

### 2026-12-15

`emit_by_plain_leaf_of` checks leaf selection separately from the composed
chunk proof. The replay probe supplies the base and step candidates and the
intermediate survivors. The kernel checks discovery and each round,
reconstructs `conjecture_header` via `conjecture_header_of_rounds`, then
checks `header_use` as before. The owned probe cache format is now v6.
See [[compile-owned-certificate-fuel]] for the earlier staged lowering.

The shift regression needs all three passes. Changing the first survivor
in a generated heap certificate caused rejection at `_rhc_0_41_one`.
All four insertions and both solvers passed during a full `scripts/linked`
run at the original kernel fuel limit. The regenerated assembly passed
all 152 tests in `heather-linked`.
