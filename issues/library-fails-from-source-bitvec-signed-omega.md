---
title: The library does not check from source at master: omega is stuck in BitVec::toInt_ofInt_of_fits (bitvec_signed.hthr)
status: closed
labels: [library,elab,regression]
created: 2026-12-08
updated: 2026-12-24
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

## Log

- 2026-12-11: Still true at `origin/master` bdb1511, with a different set of modules. Checked from source with a fresh cache directory at untouched master: `lib/std/data/bitset.hthr` has 10 errors (three `by auto_induct_with(…)`: "a handle is used outside the binder it lives under", the rest knock-on) and `examples/owned-native/dropin.hthr` has 6 (`by grind_using(…)`: "the tactic's result is not a term", the rest knock-on). A `scripts/test --pr` on a branch that edits `lib/std/num/nat.hthr`, which makes every module elaborate afresh, fails `library.rs` on `sound_vd`, `sparse_set`, `swiss_table`, `bitset`, `slot_map`, `rt_tests`, `indexing_tests` and `seq_frame_put_tests` (`cs_grind` and `auto_induct` over their request budget, `simp_only` not meeting, and what follows from those), fails `native_dropin`, `native_sort`, `native_lift_obj` and `native_owned` on the same errors in the example files, and runs into the lane's 30-minute ceiling with four native test binaries unfinished. `bitvec_signed.hthr` and `rat.hthr` from the original report check now. Three smaller failures of the gate were fixed on `claude/clever-curie-07xhns`: a stuck `omega` in `p3109_codes.hthr`, `lib/_tests/squash_ergonomics_tests.hthr` outside any folder, and `spec_auto.hthr` unformatted.

- 2026-12-11: At `origin/master` ba68c75 (merged into `claude/beautiful-fermat-myqv7g`, which changes nothing under `lib/` or `examples/`), a `scripts/test --pr` that elaborates every module afresh fails `library.rs` on `bitset` (10 errors), `sparse_set` (16), `swiss_table` (27), `slot_map` (39) and `indexing_tests` (9), and `native_dropin`, `native_sort` and `native_lift_obj` on `examples/owned-native/dropin.hthr` (6), with the errors of the entry above (`auto_induct_with`'s handle outside its binder, `grind_using`'s result not a term, `auto_induct` over its request budget, and what follows). `sound_vd`, `rt_tests` and `seq_frame_put_tests` no longer fail. The same run found `conv::dom::values::tests::term_identity_fast_path_is_scope_sensitive` failing on ba68c75's new scope assertion; fixed on that branch.
- 2026-12-12: The CutSat migration and direct proofs for control-byte writes, nonempty probe initialization, key preservation and removal counts pass the Swiss table check with --deny-axioms. Sparse set and ownership indexing checks also pass. Other modules in this issue were outside this sweep.
- 2026-12-12: At ebdbbac1a the signed round trip passed from source, but adding --review made the kernel reject BitVec::toInt_ofInt_of_fits#aux1 at fits.right with and without --cache. Passing the two projections directly to the match clears the failure. To reproduce the remaining review-mode discrepancy, reintroduce let lo = fits.left and let hi = fits.right before the match and apply it to lo and hi.
- 2026-12-12: Reproduced the BitSet binder failures and SlotMap request overruns at 27e145bc7. BitSet now fixes the bit position during induction. SlotMap transports the sum_map_update_nth law across an occupancy equivalence. Both modules and the collection, core structures and view tests pass with axioms denied. An unrestricted induction scope problem remains. In auto_induct_tests.hthr, remove fixed := [acc] from neg_false_sum_acc to reproduce the two-binder Expr error, or remove fixed := [bit] from the word proofs. The cell-count and implicit vector tests need their local step equations to close within the usual search budget.
- 2026-12-12: 2026-12-12: A `scripts/test --pr` on `claude/awesome-rubin-09xh6u` (f1960e8 plus new, unimported regex modules) fails `library.rs` on `lib/_tests/native/runtime/rt_tests.hthr` (`by reflects_as(…)`: "rt: the reflection differs", and `NotConvertible` at `leaf_misreflects`, `safe_pred_plain_if`, `push_line_misreflects`) and `lib/_tests/lang/ownership/owned_union_find_tests.hthr` (`by cs_grind(…)`: "push_inv: Or split did not close every branch", then unbound `ends_into`/`link_case`/`link_merged`); both reproduce with `heather check --cache` on the module alone. `native_dropin` (2) and `native_lift_obj` (5) fail on `by grind_using(…)`: "the tactic's result is not a term" (`memchr8_absent`, `run_spec`) and a `bv_decide` past 10000 requests.
- 2026-12-24: Closed: done. That module and its proof were replaced; signed words are proved by bv_decide, and the full test run checks lib from source. lib/std/tactic/bv/signed.hthr; crates/k1-cli/tests
- 2026-12-24: Closed: done. The theorem that failed is proved in lib today, and the test of the whole library checks it from source. lib/std/data/bitvec/sint.hthr (toInt_ofInt_of_fits); crates/k1-cli/tests/library.rs
