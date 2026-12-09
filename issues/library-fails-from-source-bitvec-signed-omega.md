---
title: The library does not check from source at master: omega is stuck in BitVec::toInt_ofInt_of_fits (bitvec_signed.hthr)
status: open
labels: [library,elab,regression]
created: 2026-12-08
updated: 2026-12-08
area: tactics
---

At `origin/master` 2d528e6 (2026-12-08) the library does not check from
source:

```
$ target/debug/heather check --limits dev,cpu=900 lib/std/bitvec/bitvec_signed.hthr
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model
       [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2,
        bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …]
  --> lib/std/bitvec/bitvec_signed.hthr:386:13
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor …
  --> lib/std/bitvec/bitvec_signed.hthr:406:30
lib/std/bitvec/bitvec_signed.hthr: 2 errors
```

The second error follows from the first (`toInt_ofInt_of_fits` is the
declaration whose `omega` fails). Everything importing the module fails with
it, `lib/std/data/sparse_set.hthr` among them.

## How it was seen

`scripts/test --fast` on the kernel-review branch (33e430d, two commits on top
of 2d528e6, neither touching `lib/` or the elaborator): 4304 passed, 16
failed —

- `crates/cli/tests/library.rs`: `every_library_module_checks`;
- `crates/cli/tests/native_dropin.rs`: 2 tests;
- `crates/cli/tests/native_owned.rs`: 9 tests;
- `crates/core-kernel/tests/c0_sweep.rs`: 2, `k0_5_sweep.rs`: 1;
- one more not identified (the run's output was filtered).

The kernel change on that branch invalidates every cached semantic image, so
the lane elaborated the library afresh instead of replaying it. That is
probably why this was not seen when the last elaborator commits landed: a
`--fast` / `--pr` run replays stale images for unchanged modules.

**It is not the branch's kernel change.** With `crates/kernel/src/conv.rs`
and `conv/dom/values.rs` restored to 2d528e6 and `heather` rebuilt, the
command above fails with the same two errors.

## The modules

`scripts/test -p heather-cli --test library` on the branch
(`every_library_module_checks`), every error an `omega` that got stuck:

- `lib/std/bitvec/bitvec_signed.hthr`: 2 errors
- `lib/std/num/rat.hthr`: 11 errors
- `lib/std/machine/vector_path.hthr`: 8 errors
- `lib/_tests/std/itree/partial_fn_tests.hthr`: 2
- `lib/_tests/std/data/view_prototype_tests.hthr`: 3
- `lib/_tests/std/data/core_structures_tests.hthr`: 1
- `lib/_tests/std/data/collection_api_tests.hthr`: 1
- `lib/_tests/std/core/when_ergonomics_tests.hthr`: 2

The first three were each checked again with the kernel sources at 2d528e6
and fail the same way with the same counts; the `_tests` modules were not
separated from their imports.

The earlier `--fast` run also printed two `the kernel rejected …:
NotConvertible` lines (`sparse_mem_of_has#aux3` in
`lib/std/data/sparse_set.hthr`, `Body::turn_agrees` in
`lib/native/bytes_level/`) and missing `SparseSet` instances. They did not
recur in the library run above, so they were most likely modules checked
past a failed import; a plain `scripts/test` on master is the check that
will say.
