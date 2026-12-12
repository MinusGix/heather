---
title: The library does not check from source at master: omega is stuck in BitVec::toInt_ofInt_of_fits (bitvec_signed.hthr)
status: open
labels: [library,elab,regression]
created: 2026-12-08
updated: 2026-12-12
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
- 2026-12-11: At `origin/master` 8242d54, a plain `scripts/test` on a fresh cloud box with `HEATHER_NO_SEED=1` (the seed was refreshed at 8242d54 itself, so a seeded `--fast` / `--pr` replays the library and reads green) and `HEATHER_SUITE_TIMEOUT_SECS=0`: `== suite: INCOMPLETE (4511 passed before death, 7 failed) ==`. Nothing died: `library.rs` overflowed the runner's 1 MiB output cap, so its result line was lost (`result-lines=0`). Failing: `library.rs` `every_library_module_checks`, `native_dropin` (2), `native_lift_obj` (4), `native_sort` (1). `native_owned` passes. Each module checked alone against the run's image store, roots first (the rest of each count follows from them):
    - `bitset.hthr:200,205,210`: `by auto_induct_with(…)`: a handle is used outside the binder it lives under (`crates/elab/src/host.rs`, `lift`); 10 errors. `lib/_tests/std/tactic` fails only through it.
    - `slot_map.hthr:85,91`: `by auto_induct(…)` over its 10000-request budget; 39 errors.
    - `swiss_table.hthr:355`: `by cs_grind(…)` over its request budget, then a `simp_only` that does not meet; 27 errors.
    - `sparse_set.hthr:296`: the kernel rejects `sparse_mem_of_has#aux3` (`NotConvertible`); 16 errors.
    - `indexing_tests.hthr:218,228,234`: an `owned fn`'s second write after the bound test, `xs[i] := 1; xs[i] := 2`, finds no instance for `toNat(i) < len(xs)`: the write's length equation (`List::len_eq_put_at`, added by `length_links` in `crates/elab/src/omega_cert.rs`) no longer reaches the bound; 9 errors.
    - `examples/owned-native/dropin.hthr:118`: `by grind_using(…)`: the tactic's result is not a term (`at(s, toNat(i)) = ?17` where `= c` is needed); 6 errors, and all of `native_dropin` and `native_lift_obj`.
    - `examples/sort/sort.hthr:128`: `simp_only(List::insert_at, fill, List::sift, read, discharge := bv_omega)` does not meet: `bv_omega` discharges none of `List::sift`'s side conditions (`zero_extend(56, …) <= zero_extend(56, b)`, `j = 0`); 4 errors. This, not `dropin.hthr`, is `native_sort`'s failure (the entry above has it wrong). The file is unchanged since 12-06.
    - `lib/_tests/native/runtime/rt_tests.hthr`: `reflects_as` read `unequal` and `wc_step` with more sharing than their pins (a bound `Ult` reused as `Var(0)`; `s.words` hoisted out of the branch), from ca7c1bb's let-sharing, which did not update the pins. Fixed on `claude/modest-albattani-vjzx6p`; the `refl` meaning theorems still check.
    None of 1b7585e (`auto_induct` v2), 2ecc0f3 (the `bitset` / `slot_map` proofs moved onto it), e40c042 / c3cd90a (`cs_grind` / `grind` onto hgrind + CutSat), e2ed5d5 (CutSat Stage 1) or ca7c1bb has been under a green sentinel (last green 6ccb4ee, 2026-12-07), so the `auto_induct` proofs may never have checked from source. Not bisected.
- 2026-12-11: Bisected the `auto_induct` failures (`bitset.hthr:200,205,210`, `slot_map.hthr:85,91`) from 2ecc0f3, which wrote those proofs and checks them from source, to 8242d54: both flip at **c3cd90a** (retire `grind.hthr` onto the hgrind facade), whose parent 73edf42 checks both. Each step built `heather` and checked the two modules into a cache directory of the step's own.
    - Not the commit's `host.rs` half (the `gate_oracle` / `withheld_policy` enforcement): c3cd90a with `host.rs` at 73edf42 fails the same. Its library half: c3cd90a's compiler with `hgrind_split`, `hgrind_ematch`, `hgrind_arith` and `hgrind_core` at 73edf42 checks both modules (`hgrind_core` alone reverted does not; the others cannot be reverted alone, their new names cross).
    - `bitset`'s refusal is an `Assume` (`assume_request` → `reify_ty` → `lift`) of a type handle from scope 34 under a local of the sibling scope 33: neither encloses the other. All three come from one site, `_hg_sq1` in `hg_is_irrel_arg` (`hgrind_split.hthr`), which assumes two locals of an argument's type under the fixed `r.under` (`hg_assume`) to test proof irrelevance. An argument read in a branch's scope makes that a host `Protocol` fault, which ends the run, so the function's `Refused(_) => pure(False)` fallback never sees it. `hg_is_irrel_arg` and its callers (`hg_all_irrel_snaps`, `hg_classify_squash_args`) are unchanged by c3cd90a: what is new is that branch-scoped terms reach squash congruence, most likely through the commit's record-field unpacking (`infer_branch_fields`, `unpack_and_locals_step`), match-wrapper unfolding or loop rounds. Either `hg_is_irrel_arg` assumes at the argument's own scope, or the host answers a sibling-scope handle with a refusal (`Ill`) rather than a `Protocol` fault.
    - `slot_map`'s request-budget overruns flip at the same commit; their mechanism was not traced.
- 2026-12-12: Fixed the `bitset` handle fault on `claude/modest-albattani-vjzx6p` (801f00f): `Assume(Hd(t), _, None)` now assumes in `t`'s own scope, and `hg_is_irrel_arg` passes `None`; `assume_in_branch` (`lib/_tests/std/tactic/tactic_tests.hthr`) fails on the parent compiler with the fault. `word_at_union_bit` and `word_at_inter_bit` check; `word_at_minus_bit` (bitset.hthr:210, 4 errors left) and `slot_map.hthr:85,91` exceed `auto_induct`'s 10000-request budget. That budget was already tight before c3cd90a: at 73edf42 the three `bitset` proofs take 7930, 8322 and 8986 requests and the two `slot_map` ones 7873 and 7550 (`HEATHER_TACTIC_PROFILE=1`); c3cd90a's hgrind adds about 10% (`bitset`) and over 27% (`slot_map`). A plain `scripts/test` on the fix fails what the 8242d54 entry lists, less `rt_tests`.
