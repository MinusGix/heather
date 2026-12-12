---
title: Master red 2026-12-09 — 45 targets; omega stuck in bitvec_signed and rat, one kernel unit test
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

Nightly sentinel on master `1c638e402` (Merge remote-tracking branch 'origin/master').

Suite line: `== suite: 4246 passed, 190 failed, 5 ignored ==` (fresh box, exact images; the last green run,
`6ccb4eecf`, read `== suite: 4400 passed, 0 failed, 5 ignored ==`).

`scripts/sentinel run` did not finish: the suite completed, the bisect over the
45 failing targets was still running when the session's two-hour background
limit stopped it. No `target/sentinel/report.md` was written, so there is no
sentinel exit code, no growth table and no relocation audit for this run. What
follows is read from `target/sentinel/suite.log` and the bisect logs the run
left behind.

## Failing targets

45 targets, by the error their first failing test quotes:

**`omega` got stuck in `bitvec_signed` (386:13)** — 38 targets:


- `crates/core-kernel/tests/k0_5_sweep.rs`
- `crates/elab/tests/function_ir_cert.rs`
- `crates/elab/tests/function_ir_compile.rs`
- `crates/elab/tests/function_ir_eval.rs`
- `crates/elab/tests/function_ir_lower_calls.rs`
- `crates/core-kernel/tests/c0_sweep.rs`
- `crates/elab/tests/function_ir_lower_structured.rs`
- `crates/elab/tests/function_ir_lower_loops.rs`
- `crates/elab/tests/function_ir_lower.rs`
- `crates/elab/tests/function_ir.rs`
- `crates/core-kernel/tests/library_sweep.rs`
- `crates/elab/tests/linux_spec.rs`
- `crates/elab/tests/linux_wp_call.rs`
- `crates/elab/tests/linux_determinism.rs`
- `crates/elab/tests/linux_wp_count.rs`
- `crates/elab/tests/linux_wp.rs`
- `crates/elab/tests/native_foundation.rs`
- `crates/elab/tests/native_cat_spec.rs`
- `crates/elab/tests/native_source.rs`
- `crates/elab/tests/x86_64_stack_runs.rs`
- `crates/elab/tests/x86_64_byte_memory.rs`
- `crates/cli/tests/readme.rs`
- `crates/cli/tests/native_binary_search.rs`
- `crates/cli/tests/native_branches.rs`
- `crates/cli/tests/native_dropin.rs`
- `crates/cli/tests/native_own_rule.rs`
- `crates/cli/tests/native_cat.rs`
- `crates/cli/tests/native_lift_obj.rs`
- `crates/cli/tests/native_linked.rs`
- `crates/cli/tests/native_sort.rs`
- `crates/cli/tests/native_recursion.rs`
- `crates/cli/tests/native_utf8.rs`
- `crates/cli/tests/native.rs`
- `crates/cli/tests/native_owned.rs`
- `crates/cli/tests/showcase.rs`
- `heather-cli (crates/cli/src/main.rs)`
- `crates/cli/tests/native_program.rs`
- `crates/cli/tests/native_tools.rs`

**`omega` got stuck in `rat` (439:44)** — 6 targets:

- `crates/elab/tests/lib_std_creal.rs`
- `crates/elab/tests/lib_std_ordered_field.rs`
- `crates/elab/tests/lib_std_float.rs`
- `crates/elab/tests/lib_std_semiring.rs`
- `crates/elab/tests/lib_std_rat.rs`
- `crates/cli/tests/library.rs`

**Other** — 1 target(s):

- `heather-kernel (crates/kernel/src/lib.rs)`

`crates/cli/tests/showcase.rs` quotes both `omega` errors (its
`cli_check_linux_spec_client` the `bitvec_signed` one, its `creal`,
`ordered_field`, `rat` and `semiring` clients the `rat` one).

## Bisect (incomplete)

First-parent merges since the last green run (`6ccb4eecf`); none of the
subjects carries a PR number:

```
93a605478 elab, cli, cache: direct kernel emission for omega/bv_omega, linter --fix, and heather probe
3336f267f lib: polish swiss_table proofs and strengthen blackboard/cs_grind tactics
8803b8e8d elab, cli, tactics: fix cs_grind/host O(N^2) blowups, JRewrite chains, and probe v1
5c90005c8 elab, tactics, swiss_table: O(N) str_cons, defined-prop rewrite_motive, and single-pass rl_rewrites
2d528e6dd elab, tactics, std/data: And-premise negation, seq_frame unfolding, and 10-module review/probe sweep
bc191f9d0 docs/surveys: add Lean 4 kernel implementations & Lean-in-Heather survey
95aadfec8 docs, examples: rewrite README, add botanical logo, PRINCIPLES, and trust guide
1c638e402 Merge remote-tracking branch 'origin/master'
```

The bisect was stopped before it named a first failing merge for any target.
Each probe overwrites the log of its commit, so only the last probe of each
commit survives:

- `bisect-93a605478dd3.log`: `crates/cli/tests/showcase.rs` at `93a605478`,
  the first merge after the green run: `== suite: 29 passed, 5 failed, 0 ignored ==`,
  the same five tests, quoting the same two `omega` errors as at head. For this
  target `93a605478` is therefore the first failing merge.
- `bisect-5c90005c8187.log`: `crates/core-kernel/tests/c0_sweep.rs` at
  `5c90005c8`: `== suite: 0 passed, 2 failed, 0 ignored ==`, both quoting the
  `bitvec_signed` `omega` error. Earlier merges were not probed for it in a
  surviving log.
- `bisect-3336f267f767.log`: a probe still compiling when the run was stopped; no result.

No first failing merge is established for the other 43 targets, including the
kernel unit test.

## One cause or several

At least two: 44 of the 45 targets quote an `omega` got stuck error while
checking a library module (`bitvec_signed` at 386:13 or `rat` at 439:44, the
later errors in those modules following from the unproved lemma), while
`heather-kernel (crates/kernel/src/lib.rs)` fails a Rust unit test with a
different panic (`a term read in a scope shorter than the one it is a term at`,
`crates/kernel/src/conv/dom/values.rs:759`); whether the two `omega` errors
share a cause is not something the logs say.

## Failures

From `target/sentinel/suite.log`: each target's `[done … FAIL` line, its failed
tests, and the output of its first failing test up to the backtrace. Lines are
cut at 240 characters; linter warning blocks printed ahead of the error are
left out where marked.

### `crates/core-kernel/tests/k0_5_sweep.rs`

```
[done  6/328] crates/core-kernel/tests/k0_5_sweep.rs: FAIL (exit=101, 1 failed) (30.01s, 28.2 CPU-s)
test k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly ... FAILED <29.973s>
---- k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly stdout ----
thread 'k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly' (10711) panicked at crates/core-kernel/tests/k0_5_sweep.rs:40:35:
bitvec_signed: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
```

### `crates/elab/tests/function_ir_cert.rs`

```
[done  45/328] crates/elab/tests/function_ir_cert.rs: FAIL (exit=101, 1 failed) (1.78s, 1.4 CPU-s)
test function_ir_cert::function_ir_certificate_generator_suite ... FAILED <1.749s>
---- function_ir_cert::function_ir_certificate_generator_suite stdout ----
thread 'function_ir_cert::function_ir_certificate_generator_suite' (11476) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir_compile.rs`

```
[done  46/328] crates/elab/tests/function_ir_compile.rs: FAIL (exit=101, 3 failed) (6.99s, 6.5 CPU-s)
test function_ir_compile::a_rotation_needs_its_staging_move ... FAILED <4.636s>
test function_ir_compile::a_wrong_source_is_refused ... FAILED <5.826s>
test function_ir_compile::compiled_programs_check ... FAILED <2.322s>
---- function_ir_compile::a_rotation_needs_its_staging_move stdout ----
thread 'function_ir_compile::a_rotation_needs_its_staging_move' (11504) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir_eval.rs`

```
[done  47/328] crates/elab/tests/function_ir_eval.rs: FAIL (exit=101, 3 failed) (3.69s, 3.5 CPU-s)
test function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples ... FAILED <1.319s>
test function_ir_eval::a_wrong_result_is_refused ... FAILED <2.712s>
test function_ir_eval::the_theorem_does_not_instantiate_at_the_wrong_arity ... FAILED <2.346s>
---- function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples stdout ----
thread 'function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples' (11583) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir_lower_calls.rs`

```
[done  49/328] crates/elab/tests/function_ir_lower_calls.rs: FAIL (exit=101, 1 failed) (1.35s, 1.3 CPU-s)
test function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples ... FAILED <1.330s>
---- function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples stdout ----
thread 'function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples' (11644) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/core-kernel/tests/c0_sweep.rs`

```
[done  50/328] crates/core-kernel/tests/c0_sweep.rs: FAIL (exit=101, 2 failed) (66.43s, 66.2 CPU-s)
test k0_verifies_c0_ir_structured_compiler_strictly ... FAILED <65.891s>
test k0_verifies_rung1_c0_and_k05_dag_strictly ... FAILED <66.361s>
---- k0_verifies_c0_ir_structured_compiler_strictly stdout ----
thread 'k0_verifies_c0_ir_structured_compiler_strictly' (10675) panicked at crates/core-kernel/tests/c0_sweep.rs:45:35:
bitvec_signed: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
```

### `crates/elab/tests/function_ir_lower_structured.rs`

```
[done  51/328] crates/elab/tests/function_ir_lower_structured.rs: FAIL (exit=101, 1 failed) (1.41s, 1.4 CPU-s)
test function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples ... FAILED <1.383s>
---- function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples stdout ----
thread 'function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples' (11711) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir_lower_loops.rs`

```
[done  52/328] crates/elab/tests/function_ir_lower_loops.rs: FAIL (exit=101, 3 failed) (4.33s, 3.6 CPU-s)
test function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early ... FAILED <1.440s>
test function_ir_lower_loops::a_back_edge_to_the_wrong_label_is_refused ... FAILED <2.803s>
test function_ir_lower_loops::verified_loop_lowering_checks_and_lowers_the_examples ... FAILED <2.855s>
---- function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early stdout ----
thread 'function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early' (11663) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir_lower.rs`

```
[done  53/328] crates/elab/tests/function_ir_lower.rs: FAIL (exit=101, 1 failed) (1.06s, 0.9 CPU-s)
test function_ir_lower::verified_lowering_checks_and_lowers_the_examples ... FAILED <1.040s>
---- function_ir_lower::verified_lowering_checks_and_lowers_the_examples stdout ----
thread 'function_ir_lower::verified_lowering_checks_and_lowers_the_examples' (11742) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/function_ir.rs`

```
[done  55/328] crates/elab/tests/function_ir.rs: FAIL (exit=101, 1 failed) (1.12s, 0.6 CPU-s)
test function_ir::function_ir_suite ... FAILED <1.104s>
---- function_ir::function_ir_suite stdout ----
thread 'function_ir::function_ir_suite' (11759) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/core-kernel/tests/library_sweep.rs`

```
[done  92/328] crates/core-kernel/tests/library_sweep.rs: FAIL (exit=101, 1 failed) (83.25s, 80.9 CPU-s)
test k0_checks_x86_64_asm_runs_pruned ... FAILED <36.492s>
---- k0_checks_x86_64_asm_runs_pruned stdout ----
thread 'k0_checks_x86_64_asm_runs_pruned' (11345) panicked at crates/core-kernel/tests/library_sweep.rs:28:35:
bitvec_signed: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
```

### `crates/elab/tests/lib_std_creal.rs`

```
[done  103/328] crates/elab/tests/lib_std_creal.rs: FAIL (exit=101, 3 failed) (14.02s, 10.7 CPU-s)
test lib_std_creal::laws_are_not_termwise ... FAILED <4.902s>
test lib_std_creal::lemmas_are_cited_at_their_own_statements ... FAILED <9.632s>
test lib_std_creal::the_inverse_needs_a_gap ... FAILED <9.075s>
---- lib_std_creal::laws_are_not_termwise stdout ----
thread 'lib_std_creal::laws_are_not_termwise' (12539) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
rat did not check:
439:44: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [d = 1, a = 0, NegSucc(k) = 0, NegSucc(k) = -1]; atoms [d, a, NegSucc(k), NegSucc(k)]; residual [NegSucc(k) <= -1]; locals [a: Int, d: Nat, d_pos:…
457:5: `Rat::recip_parts_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
872:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
880:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
890:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2529:56: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2545:64: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2585:42: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2604:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2625:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2729:55: `name_of(Rat::recip_le_recip)`: `Rat::recip_le_recip` names no global here
```

### `crates/elab/tests/lib_std_ordered_field.rs`

```
[done  104/328] crates/elab/tests/lib_std_ordered_field.rs: FAIL (exit=101, 4 failed) (28.56s, 13.6 CPU-s)
test lib_std_ordered_field::each_layer_is_refused_one_layer_down ... FAILED <6.144s>
test lib_std_ordered_field::a_wrong_law_is_refused ... FAILED <13.339s>
test lib_std_ordered_field::nothing_in_the_interface_decides ... FAILED <14.780s>
test lib_std_ordered_field::the_inverse_wants_its_own_argument_apart ... FAILED <15.176s>
---- lib_std_ordered_field::each_layer_is_refused_one_layer_down stdout ----
thread 'lib_std_ordered_field::each_layer_is_refused_one_layer_down' (12714) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
rat did not check:
439:44: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [d = 1, a = 0, NegSucc(k) = 0, NegSucc(k) = -1]; atoms [d, a, NegSucc(k), NegSucc(k)]; residual [NegSucc(k) <= -1]; locals [a: Int, d: Nat, d_pos:…
457:5: `Rat::recip_parts_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
872:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
880:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
890:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2529:56: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2545:64: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2585:42: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2604:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2625:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2729:55: `name_of(Rat::recip_le_recip)`: `Rat::recip_le_recip` names no global here
```

### `crates/elab/tests/lib_std_float.rs`

```
[done  107/328] crates/elab/tests/lib_std_float.rs: FAIL (exit=101, 8 failed) (54.06s, 26.0 CPU-s)
test lib_std_float::a_product_of_too_many_roundings_is_refused ... FAILED <5.728s>
test lib_std_float::an_inexact_decimal_literal_draws_a_warning ... FAILED <10.153s>
test lib_std_float::an_unrepresentable_hex_float_is_refused ... FAILED <11.002s>
test lib_std_float::arithmetic_lemmas_are_cited_at_their_own_statements ... FAILED <14.205s>
test lib_std_float::division_at_a_format_without_nan_needs_its_evidence ... FAILED <15.023s>
test lib_std_float::error_bounds_are_cited_at_their_own_statements ... FAILED <15.383s>
(… 2 more FAILED tests listed inline)
---- lib_std_float::a_product_of_too_many_roundings_is_refused stdout ----
thread 'lib_std_float::a_product_of_too_many_roundings_is_refused' (12576) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
rat did not check:
439:44: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [d = 1, a = 0, NegSucc(k) = 0, NegSucc(k) = -1]; atoms [d, a, NegSucc(k), NegSucc(k)]; residual [NegSucc(k) <= -1]; locals [a: Int, d: Nat, d_pos:…
457:5: `Rat::recip_parts_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
872:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
880:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
890:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2529:56: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2545:64: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2585:42: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2604:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2625:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2729:55: `name_of(Rat::recip_le_recip)`: `Rat::recip_le_recip` names no global here
```

### `crates/elab/tests/lib_std_semiring.rs`

```
[done  111/328] crates/elab/tests/lib_std_semiring.rs: FAIL (exit=101, 3 failed) (20.63s, 9.0 CPU-s)
test lib_std_semiring::each_layer_is_refused_one_layer_down ... FAILED <6.276s>
test lib_std_semiring::at_rat_a_law_holds_modulo_same ... FAILED <13.277s>
test lib_std_semiring::nat_has_no_ring_and_laws_are_checked ... FAILED <14.305s>
---- lib_std_semiring::each_layer_is_refused_one_layer_down stdout ----
thread 'lib_std_semiring::each_layer_is_refused_one_layer_down' (13559) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
rat did not check:
439:44: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [d = 1, a = 0, NegSucc(k) = 0, NegSucc(k) = -1]; atoms [d, a, NegSucc(k), NegSucc(k)]; residual [NegSucc(k) <= -1]; locals [a: Int, d: Nat, d_pos:…
457:5: `Rat::recip_parts_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
872:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
880:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
890:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2529:56: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2545:64: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2585:42: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2604:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2625:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2729:55: `name_of(Rat::recip_le_recip)`: `Rat::recip_le_recip` names no global here
```

### `crates/elab/tests/linux_spec.rs`

```
[done  112/328] crates/elab/tests/linux_spec.rs: FAIL (exit=101, 7 failed) (9.14s, 7.2 CPU-s)
test linux_spec::a_read_is_answered_up_to_its_size ... FAILED <1.677s>
test linux_spec::a_read_of_nothing_implements_nothing ... FAILED <2.964s>
test linux_spec::a_silent_loop_implements_a_spec_that_leaves ... FAILED <2.300s>
test linux_spec::sim_at_a_cut_and_a_return ... FAILED <2.148s>
test linux_spec::the_kit_is_there ... FAILED <2.168s>
test linux_spec::the_spec_and_its_client_check ... FAILED <2.563s>
(… 1 more FAILED tests listed inline)
---- linux_spec::a_read_is_answered_up_to_its_size stdout ----
thread 'linux_spec::a_read_is_answered_up_to_its_size' (14303) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/lib_std_rat.rs`

```
[done  113/328] crates/elab/tests/lib_std_rat.rs: FAIL (exit=101, 9 failed) (56.67s, 30.3 CPU-s)
test lib_std_rat::a_power_needs_its_side_condition ... FAILED <7.089s>
test lib_std_rat::a_denominator_carries_its_positivity ... FAILED <14.672s>
test lib_std_rat::an_inverse_needs_apartness ... FAILED <14.902s>
test lib_std_rat::calc_chains_prove_no_more_than_their_steps ... FAILED <15.274s>
test lib_std_rat::cancellation_is_only_by_a_positive ... FAILED <15.143s>
test lib_std_rat::lemmas_are_cited_at_their_own_statements ... FAILED <14.320s>
(… 2 more FAILED tests listed inline)
---- lib_std_rat::a_power_needs_its_side_condition stdout ----
thread 'lib_std_rat::a_power_needs_its_side_condition' (12862) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
rat did not check:
439:44: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [d = 1, a = 0, NegSucc(k) = 0, NegSucc(k) = -1]; atoms [d, a, NegSucc(k), NegSucc(k)]; residual [NegSucc(k) <= -1]; locals [a: Int, d: Nat, d_pos:…
457:5: `Rat::recip_parts_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
872:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
880:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
890:32: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2529:56: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2545:64: `Rat::recip_nonneg` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2585:42: `Rat::recip_nonneg` is a built-in form rather than a declaration, so it                                  has no parameter names: write its arguments positionally
2604:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2625:11: `Rat::inv_pow2_mul_lt` is qualified by `Rat`, which is neither an imported module nor a type or function in scope here with a member by that name
2729:55: `name_of(Rat::recip_le_recip)`: `Rat::recip_le_recip` names no global here
```

### `crates/elab/tests/linux_wp_call.rs`

```
[done  114/328] crates/elab/tests/linux_wp_call.rs: FAIL (exit=101, 3 failed) (3.95s, 2.7 CPU-s)
test linux_wp_call::a_reload_from_the_wrong_slot_is_refused ... FAILED <1.225s>
test linux_wp_call::an_exit_with_the_wrong_status_is_refused ... FAILED <2.488s>
test linux_wp_call::the_call_spills_reloads_and_returns ... FAILED <2.702s>
---- linux_wp_call::a_reload_from_the_wrong_slot_is_refused stdout ----
thread 'linux_wp_call::a_reload_from_the_wrong_slot_is_refused' (14791) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/linux_determinism.rs`

```
[done  115/328] crates/elab/tests/linux_determinism.rs: FAIL (exit=101, 13 failed) (15.74s, 13.7 CPU-s)
test linux_determinism::refuses_add_read_as_sub ... FAILED <1.053s>
test linux_determinism::claimed_runs_are_every_run ... FAILED <2.190s>
test linux_determinism::refuses_answers_by_kind ... FAILED <2.322s>
test linux_determinism::refuses_byte_store_read_as_word ... FAILED <2.419s>
test linux_determinism::refuses_call_read_as_jump ... FAILED <2.289s>
test linux_determinism::refuses_immediate_dropped ... FAILED <2.089s>
(… 2 more FAILED tests listed inline)
---- linux_determinism::refuses_add_read_as_sub stdout ----
thread 'linux_determinism::refuses_add_read_as_sub' (14182) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/linux_wp_count.rs`

```
[done  117/328] crates/elab/tests/linux_wp_count.rs: FAIL (exit=101, 3 failed) (3.90s, 3.2 CPU-s)
test linux_wp_count::an_exit_with_the_wrong_status_is_refused ... FAILED <1.236s>
test linux_wp_count::a_loop_over_the_wrong_slot_is_refused ... FAILED <2.545s>
test linux_wp_count::the_pure_loop_counts_down_and_exits ... FAILED <2.625s>
---- linux_wp_count::an_exit_with_the_wrong_status_is_refused stdout ----
thread 'linux_wp_count::an_exit_with_the_wrong_status_is_refused' (14870) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/linux_wp.rs`

```
[done  127/328] crates/elab/tests/linux_wp.rs: FAIL (exit=101, 1 failed) (1.50s, 1.2 CPU-s)
test linux_wp::the_io_loop_reads_to_the_end_and_exits ... FAILED <1.472s>
---- linux_wp::the_io_loop_reads_to_the_end_and_exits stdout ----
thread 'linux_wp::the_io_loop_reads_to_the_end_and_exits' (15089) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/native_foundation.rs`

```
[done  138/328] crates/elab/tests/native_foundation.rs: FAIL (exit=101, 1 failed) (1.53s, 1.1 CPU-s)
test native_foundation::the_kept_foundation_checks ... FAILED <1.501s>
---- native_foundation::the_kept_foundation_checks stdout ----
thread 'native_foundation::the_kept_foundation_checks' (15586) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/native_cat_spec.rs`

```
[done  144/328] crates/elab/tests/native_cat_spec.rs: FAIL (exit=101, 3 failed) (4.02s, 3.3 CPU-s)
test native_cat_spec::cat_at_an_open_and_a_literal_capacity ... FAILED <1.308s>
test native_cat_spec::a_cat_ignoring_a_failed_write_has_no_proof ... FAILED <2.624s>
test native_cat_spec::cat_implements_tr_and_the_kit_is_there ... FAILED <2.670s>
---- native_cat_spec::cat_at_an_open_and_a_literal_capacity stdout ----
thread 'native_cat_spec::cat_at_an_open_and_a_literal_capacity' (15574) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/native_source.rs`

```
[done  155/328] crates/elab/tests/native_source.rs: FAIL (exit=101, 3 failed) (4.31s, 3.2 CPU-s)
test native_source::a_cat_ignoring_a_failed_write_is_refused ... FAILED <1.587s>
test native_source::a_run_sending_the_wrong_bytes_is_refused ... FAILED <2.949s>
test native_source::native_source_checks_and_cat_runs ... FAILED <2.699s>
---- native_source::a_cat_ignoring_a_failed_write_is_refused stdout ----
thread 'native_source::a_cat_ignoring_a_failed_write_is_refused' (15675) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/x86_64_stack_runs.rs`

```
[done  224/328] crates/elab/tests/x86_64_stack_runs.rs: FAIL (exit=101, 1 failed) (1.49s, 1.2 CPU-s)
test x86_64_stack_runs::the_stack_runs_compose_a_call ... FAILED <1.468s>
---- x86_64_stack_runs::the_stack_runs_compose_a_call stdout ----
thread 'x86_64_stack_runs::the_stack_runs_compose_a_call' (17664) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/elab/tests/x86_64_byte_memory.rs`

```
[done  228/328] crates/elab/tests/x86_64_byte_memory.rs: FAIL (exit=101, 2 failed) (2.98s, 2.7 CPU-s)
test x86_64_byte_memory::the_machine_runs_on_the_byte_model ... FAILED <1.540s>
test x86_64_byte_memory::what_the_model_refuses_the_machine_does_not_get ... FAILED <2.924s>
---- x86_64_byte_memory::the_machine_runs_on_the_byte_model stdout ----
thread 'x86_64_byte_memory::the_machine_runs_on_the_byte_model' (17633) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
bitvec_signed did not check:
386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `heather-kernel (crates/kernel/src/lib.rs)`

```
[done  289/328] heather-kernel (crates/kernel/src/lib.rs): FAIL (exit=101, 1 failed) (0.48s, 0.6 CPU-s)
test conv::dom::values::tests::term_identity_fast_path_is_scope_sensitive ... FAILED <0.079s>
---- conv::dom::values::tests::term_identity_fast_path_is_scope_sensitive stdout ----
thread 'conv::dom::values::tests::term_identity_fast_path_is_scope_sensitive' (20166) panicked at crates/kernel-lib/../kernel/src/conv/dom/values.rs:759:5:
a term read in a scope shorter than the one it is a term at
```

### `crates/cli/tests/library.rs`

(linter warning blocks omitted)

```
[done  304/328] crates/cli/tests/library.rs: FAIL (exit=101, 1 failed) (261.27s, 319.9 CPU-s)
test every_library_module_checks ... FAILED <261.248s>
---- every_library_module_checks stdout ----
build: bitvec_signed (failed):
build: rat (failed):
build: vector_path (failed):
build: partial_fn_tests (failed):
build: 416 modules built ahead, 4 failed
gate folder	lib/std/core	0.0	1.3
gate folder	lib/std/relation	0.0	1.3
gate folder	lib/std/itree	1.3	1.4
gate folder	lib/_tests/std/relation	0.0	1.6
gate folder	lib/_tests/kernel_model	1.3	1.7
gate folder	lib/kernel_model	1.4	1.7
gate folder	lib/std/parser	1.6	1.7
gate folder	lib/std/crypto	1.7	1.8
gate folder	lib/_tests/std/crypto	1.7	1.9
gate folder	lib/std/text	1.8	2.0
gate folder	lib/_tests/std/text	1.7	2.1
gate folder	lib/_tests/std/itree	0.0	2.1
gate folder	lib/_tests/std/locale	1.9	4.5
gate folder	lib/std/locale	2.0	7.0
gate folder	lib/std/algebra	2.1	9.8
gate folder	lib/_tests/std/algebra	2.1	11.8
gate folder	lib/_tests/std/bitvec	9.8	12.2
gate folder	lib/std/bitvec	11.8	12.5
gate folder	lib/_tests/std/analysis	4.5	13.6
gate folder	lib/std/analysis	7.0	15.7
gate folder	lib/_tests/std/machine	12.2	19.0
gate folder	lib/std/machine	12.5	20.7
```

### `crates/cli/tests/readme.rs`

(linter warning blocks omitted)

```
[done  305/328] crates/cli/tests/readme.rs: FAIL (exit=101, 1 failed) (1.09s, 0.2 CPU-s)
test readme_examples_check ... FAILED <1.062s>
---- readme_examples_check stdout ----
thread 'readme_examples_check' (26394) panicked at crates/cli/tests/readme.rs:138:9:
examples/readme/lines.hthr did not check:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
/home/user/heather/lib/std/bitvec/bitvec_signed.hthr: 2 errors
```

### `crates/cli/tests/native_binary_search.rs`

```
[done  306/328] crates/cli/tests/native_binary_search.rs: FAIL (exit=101, 1 failed) (1.28s, 0.2 CPU-s)
test binary_search_agrees_with_partition_point ... FAILED <1.262s>
---- binary_search_agrees_with_partition_point stdout ----
thread 'binary_search_agrees_with_partition_point' (26426) panicked at crates/cli/tests/native_binary_search.rs:51:5:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_branches.rs`

```
[done  308/328] crates/cli/tests/native_branches.rs: FAIL (exit=101, 1 failed) (2.69s, 0.2 CPU-s)
test source_nested_conditionals_execute ... FAILED <2.662s>
---- source_nested_conditionals_execute stdout ----
thread '<unnamed>' (26462) panicked at crates/cli/tests/native_branches.rs:23:17:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_dropin.rs`

```
[done  310/328] crates/cli/tests/native_dropin.rs: FAIL (exit=101, 3 failed) (16.00s, 0.3 CPU-s)
test crc32_with_a_stack_table_links_behind_zlibs_signature ... FAILED <3.136s>
test dropin_objects_link_into_c_behind_libc_signatures ... FAILED <4.448s>
test dropin_spec_has_no_axioms ... FAILED <12.851s>
---- crc32_with_a_stack_table_links_behind_zlibs_signature stdout ----
thread 'crc32_with_a_stack_table_links_behind_zlibs_signature' (26583) panicked at crates/cli/tests/native_dropin.rs:42:5:
crc32: error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

### `crates/cli/tests/native_own_rule.rs`

```
[done  311/328] crates/cli/tests/native_own_rule.rs: FAIL (exit=101, 3 failed) (18.61s, 0.3 CPU-s)
test a_programs_own_rule_is_applied ... FAILED <9.554s>
test a_programs_own_learner_is_asked ... FAILED <9.982s>
test the_standard_rule_set_is_applied ... FAILED <9.036s>
---- a_programs_own_rule_is_applied stdout ----
thread 'a_programs_own_rule_is_applied' (27195) panicked at crates/cli/tests/native_own_rule.rs:26:5:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_cat.rs`

```
[done  312/328] crates/cli/tests/native_cat.rs: FAIL (exit=101, 11 failed) (43.41s, 0.3 CPU-s)
test a_program_can_carry_its_own_stack ... FAILED <2.717s>
test a_function_lending_a_view_runs ... FAILED <3.148s>
test a_short_stack_ends_a_touched_program_before_any_output ... FAILED <3.025s>
test compiled_cat_runs_as_cat ... FAILED <4.700s>
test every_written_program_gets_its_theorem ... FAILED <4.683s>
test larger_program_runs_as_cat ... FAILED <6.532s>
(… 2 more FAILED tests listed inline)
---- a_program_can_carry_its_own_stack stdout ----
thread 'a_program_can_carry_its_own_stack' (26528) panicked at crates/cli/tests/native_cat.rs:375:5:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

### `crates/cli/tests/native_lift_obj.rs`

```
[done  313/328] crates/cli/tests/native_lift_obj.rs: FAIL (exit=101, 10 failed) (60.16s, 1.2 CPU-s)
test audit_obj_separates_lifted_from_proved_and_names_the_gray ... FAILED <31.646s>
test lift_obj_gcc_byte_scans_check ... FAILED <6.059s>
test lift_obj_gcc_leaf_checks_with_its_contract ... FAILED <1.447s>
test lift_obj_gcc_leaf_forms_check ... FAILED <5.999s>
test lift_obj_mode1_loop_meets_the_owned_fn ... FAILED <1.773s>
test lift_obj_mode1_meets_the_owned_fn ... FAILED <2.142s>
(… 2 more FAILED tests listed inline)
---- audit_obj_separates_lifted_from_proved_and_names_the_gray stdout ----
thread 'audit_obj_separates_lifted_from_proved_and_names_the_gray' (26590) panicked at crates/cli/tests/native_lift_obj.rs:632:9:
  sum_bytes       35  REFUSED BY KERNEL       the kernel refused lift-obj's module: error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitV…
```

### `crates/cli/tests/native_linked.rs`

```
[done  314/328] crates/cli/tests/native_linked.rs: FAIL (exit=101, 2 failed) (48.77s, 0.4 CPU-s)
test what_the_contract_does_not_take_is_refused ... FAILED <8.278s>
test linked_exports_are_what_the_compiler_emits ... FAILED <48.759s>
---- what_the_contract_does_not_take_is_refused stdout ----
thread '<unnamed>' (27001) panicked at crates/cli/tests/native_linked.rs:214:21:
count_newlines --entry native_tool_spans::raise_word: error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitV…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_sort.rs`

```
[done  315/328] crates/cli/tests/native_sort.rs: FAIL (exit=101, 1 failed) (5.53s, 0.3 CPU-s)
test sort_agrees_with_slice_sort ... FAILED <5.514s>
---- sort_agrees_with_slice_sort stdout ----
thread 'sort_agrees_with_slice_sort' (29347) panicked at crates/cli/tests/native_sort.rs:51:5:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_recursion.rs`

```
[done  316/328] crates/cli/tests/native_recursion.rs: FAIL (exit=101, 6 failed) (15.72s, 0.3 CPU-s)
test generated_program_exits_with_its_value_within_the_levels ... FAILED <4.675s>
test generated_program_past_its_stack_budget_is_refused ... FAILED <4.935s>
test generated_program_runs_within_its_stack_budget ... FAILED <5.284s>
test generated_program_stops_one_level_short ... FAILED <5.502s>
test recursive_sum_exits_with_its_value_within_the_levels ... FAILED <5.191s>
test recursive_sum_stops_one_level_short ... FAILED <5.265s>
---- generated_program_exits_with_its_value_within_the_levels stdout ----
thread 'generated_program_exits_with_its_value_within_the_levels' (29339) panicked at crates/cli/tests/native_recursion.rs:22:5:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

### `crates/cli/tests/native_utf8.rs`

```
[done  317/328] crates/cli/tests/native_utf8.rs: FAIL (exit=101, 2 failed) (5.73s, 0.3 CPU-s)
test utf8_program_exits_as_rust_decides ... FAILED <5.399s>
test utf8_validator_agrees_with_rust ... FAILED <5.723s>
---- utf8_program_exits_as_rust_decides stdout ----
thread 'utf8_program_exits_as_rust_decides' (29859) panicked at crates/cli/tests/native_utf8.rs:155:5:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

### `crates/cli/tests/native.rs`

```
[done  318/328] crates/cli/tests/native.rs: FAIL (exit=101, 2 failed) (5.35s, 1.1 CPU-s)
test source_to_native_binary ... FAILED <1.021s>
test a_program_that_rests_on_an_axiom_is_not_certified ... FAILED <5.339s>
---- source_to_native_binary stdout ----
thread 'source_to_native_binary' (30049) panicked at crates/cli/tests/native.rs:19:5:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_owned.rs`

```
[done  320/328] crates/cli/tests/native_owned.rs: FAIL (exit=101, 14 failed) (61.09s, 0.4 CPU-s)
test owned_bit_counts_compile_certify_and_run ... FAILED <8.518s>
test owned_div_rem_compile_certify_and_run ... FAILED <9.089s>
test owned_erased_proof_params_compile_certify_and_run ... FAILED <6.922s>
test owned_filters_read_stdin_and_write_stdout ... FAILED <13.941s>
test owned_fresh_buffer_allocates_from_the_arena ... FAILED <8.305s>
test owned_kernels_exit_with_their_answers ... FAILED <6.576s>
(… 2 more FAILED tests listed inline)
---- owned_bit_counts_compile_certify_and_run stdout ----
thread 'owned_bit_counts_compile_certify_and_run' (28081) panicked at crates/cli/tests/native_owned.rs:52:5:
first_zero_byte ["--report", "--run", "--arg", "0x6c6c65006f6c6c65"]:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

### `crates/cli/tests/showcase.rs`

(linter warning blocks omitted)

```
[done  322/328] crates/cli/tests/showcase.rs: FAIL (exit=101, 5 failed) (11.43s, 0.4 CPU-s)
test cli_check_linux_spec_client ... FAILED <0.712s>
test cli_showcase_creal_client ... FAILED <2.409s>
test cli_showcase_ordered_field_client ... FAILED <2.713s>
test cli_showcase_rat_client ... FAILED <4.513s>
test cli_showcase_semiring_client ... FAILED <2.795s>
---- cli_check_linux_spec_client stdout ----
thread 'cli_check_linux_spec_client' (30396) panicked at crates/cli/tests/showcase.rs:73:5:
docs/showcase/linux_spec_client.hthr did not check:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
/home/user/heather/lib/std/bitvec/bitvec_signed.hthr: 2 errors
```

### `heather-cli (crates/cli/src/main.rs)`

```
[done  325/328] heather-cli (crates/cli/src/main.rs): FAIL (exit=101, 1 failed) (1.15s, 0.9 CPU-s)
test native::tests::the_bundled_library_checks ... FAILED <1.110s>
---- native::tests::the_bundled_library_checks stdout ----
thread 'native::tests::the_bundled_library_checks' (30947) panicked at crates/cli/src/native.rs:1862:82:
bitvec_signed: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1)…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_program.rs`

```
[done  326/328] crates/cli/tests/native_program.rs: FAIL (exit=101, 21 failed) (65.43s, 0.5 CPU-s)
test a_record_of_two_packed_narrow_fields_is_refused_at_c ... FAILED <6.920s>
test a_record_of_three_words_is_returned_through_memory ... FAILED <7.603s>
test a_record_of_two_words_is_returned_in_rax_and_rdx ... FAILED <7.857s>
test a_record_with_a_byte_field_crosses_as_a_c_structure ... FAILED <7.991s>
test a_record_with_an_enum_field_crosses_as_a_c_structure ... FAILED <4.906s>
test a_recursion_is_compiled_within_a_stack_budget ... FAILED <4.551s>
(… 2 more FAILED tests listed inline)
---- a_record_of_two_packed_narrow_fields_is_refused_at_c stdout ----
thread 'a_record_of_two_packed_narrow_fields_is_refused_at_c' (28435) panicked at crates/cli/tests/native_program.rs:814:5:
error: 386:13: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1,…
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
406:30: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
```

### `crates/cli/tests/native_tools.rs`

```
[done  327/328] crates/cli/tests/native_tools.rs: FAIL (exit=101, 22 failed) (42.48s, 2.0 CPU-s)
test a_tool_calls_a_runtime_fn ... FAILED <0.941s>
test a_procedure_and_a_function_compile_into_one_file ... FAILED <5.072s>
test compiled_ascii_check_reads_its_whole_input_then_answers ... FAILED <5.203s>
test compiled_cat_files_runs_as_gnu_cat ... FAILED <5.238s>
test compiled_decimals_round_trip_the_widest_words ... FAILED <5.209s>
test compiled_echo_runs_as_gnu_echo ... FAILED <5.746s>
(… 2 more FAILED tests listed inline)
---- a_tool_calls_a_runtime_fn stdout ----
thread 'a_tool_calls_a_runtime_fn' (29529) panicked at crates/cli/tests/native_tools.rs:48:5:
error: `omega` got stuck: Omega's real shadow found no contradiction; CutSat's integer model [nat::Nat::pow(2, k) = 2, z = -2, NegSucc(m) = -2, bitvec::BitVec::toInt(bitvec::BitVec::ofInt(NegSucc(m), n := nat::Nat::add(k, 1))) = -1, m = 0, …
  generated Omega certificate: omega::nat_divmod_elim(nat::Nat::sub(nat::Nat::pow(2, nat::Nat::add(k, 1)), nat::Nat::add(m, 1)), nat::Nat::pow(2, nat::Nat::add(k, 1)), __omega_dm0_case __omega_dm0_mod __omega_dm0_div __omega_dm0_link ⊢ omeg…
possible counterexample: -OfNat(2 ^ k) = 0, NegSucc(m) = 0, OfNat(2 ^ k) = 1, toInt(ofInt(NegSucc(m))) = 1 (an integer model reading `-OfNat(2 ^ k)`, `NegSucc(m)`, `OfNat(2 ^ k)`, `toInt(ofInt(NegSucc(m)))` as unknown; not confirmed by eval…
  (found by CutSat over the hypotheses and the negated goal)
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:386:13
    |
386 |             omega
    |             ^^^^^
error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/bitvec/bitvec_signed.hthr:406:30
    |
406 |     BitVec::toInt_inj(k + 1, BitVec::toInt_ofInt_of_fits(k, x.toInt(), bounds))
    |                              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```
