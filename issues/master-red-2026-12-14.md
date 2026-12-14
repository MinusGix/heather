---
title: Master red 2026-12-14 (order-independence stages; 32 targets)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-14
updated: 2026-12-14
---

Nightly sentinel at 3eaceec42 (`Merge branch 'data-structures/next' into master`).

Suite line: `== suite: INCOMPLETE (4583 passed before death, 93 failed) ==`
(runner wall time: compile 0s + tests 1297s = 1349s total; fresh box).
The last green run on record (`claude/sentinel-images` manifest) is 6ccb4eecf4a3
(2026-12-08, `== suite: 4400 passed, 0 failed, 5 ignored ==`).

**`scripts/sentinel run` crashed after the suite** and wrote no
`target/sentinel/report.md` and ran no bisect:

```
  File "/home/user/heather/scripts/sentinel", line 151, in target_cpu
    return {r[2]: float(r[3]) for r in rows if r[0] == newest}
ValueError: could not convert string to float: ''
```

The row it tripped on in `target/test-target-timings-full.tsv` is the
INCOMPLETE target, which has an empty CPU column:
`2026-12-14T09:07:59.972Z	175.677	crates/cli/tests/library.rs		1239.2`.
So the suite line and failing targets below come from `target/sentinel/suite.log`,
and the blame comes from a manual bisect (see below).

## Failing targets

- `crates/cli/tests/check.rs`
- `crates/cli/tests/library.rs` (INCOMPLETE)
- `crates/cli/tests/native.rs`
- `crates/cli/tests/native_binary_search.rs`
- `crates/cli/tests/native_dropin.rs`
- `crates/cli/tests/native_lift_obj.rs`
- `crates/cli/tests/native_linked.rs`
- `crates/cli/tests/native_owned.rs`
- `crates/cli/tests/native_program.rs`
- `crates/cli/tests/native_tools.rs`
- `crates/cli/tests/readme.rs`
- `crates/cli/tests/showcase.rs`
- `crates/elab/tests/constructor_values.rs`
- `crates/elab/tests/function_types.rs`
- `crates/elab/tests/indexed_route_2b_declared.rs`
- `crates/elab/tests/indexed_route_2b_gen.rs`
- `crates/elab/tests/iwf_no_confusion.rs`
- `crates/elab/tests/lib_std_bounded_list.rs`
- `crates/elab/tests/lib_std_creal.rs`
- `crates/elab/tests/lib_std_float.rs`
- `crates/elab/tests/lib_std_ordered_field.rs`
- `crates/elab/tests/lib_std_rat.rs`
- `crates/elab/tests/lib_std_semiring.rs`
- `crates/elab/tests/omega_defined_propositions.rs`
- `crates/elab/tests/omega_fact_arguments.rs`
- `crates/elab/tests/pos_binder_sugar.rs`
- `crates/elab/tests/recursion_meaning.rs`
- `crates/elab/tests/tactic_generate.rs`
- `crates/elab/tests/tactic_host.rs`
- `crates/elab/tests/tactic_snapshot.rs`
- `crates/elab/tests/tactic_splits.rs`
- `crates/elab/tests/warnings.rs`

The log's only process past 60% of its CPU rail is
`crates/core-kernel/tests/k0_5_sweep.rs` (288.9 CPU-s, 96% of 300 s), which
is not a failing target.

## Blame (first failing first-parent commit since 6ccb4eecf4a3)

None of these commits carries a PR number in its subject; they sit directly
on master's first-parent chain.

The sentinel's own `bisect()` was driven by hand over five representative
targets (178 first-parent commits). Its 2-hour run was cut off, so the blame
below rests on direct probes of the last five commits, each target run
alone with `scripts/test` at each commit:

| target | 8655ba653 (Stage 1a) | 471d6cd64 (Stage 1b) | c720a4948 (Stage 1c) | 984b1df77 (Stage 2) | 3eaceec42 (merge) |
|---|---|---|---|---|---|
| `crates/elab/tests/constructor_values.rs` | pass | **FAIL** | FAIL | FAIL | FAIL |
| `crates/elab/tests/iwf_no_confusion.rs` | pass | **FAIL** | FAIL | FAIL | FAIL |
| `crates/cli/tests/native_binary_search.rs` | pass | pass | **FAIL** | FAIL | FAIL |
| `crates/cli/tests/readme.rs` | pass | pass | **FAIL** | FAIL | FAIL |
| `crates/cli/tests/check.rs` | pass | pass | pass | pass | **FAIL** |

- **471d6cd64 `Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank`**:
  first failure of `constructor_values.rs` and `iwf_no_confusion.rs`, with the same
  `cyclic dependency between declarations` messages seen on master
  (e.g. `` `ap` -> `t` -> `ap` ``, `` `Rt` -> `n` -> `Rt` ``).
- **c720a4948 `elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration`**:
  first failure of `native_binary_search.rs` and `readme.rs`, with the same
  `semantic image was rejected: invalid module-image structure: slices do not cover the delta`
  error seen on master.
- **3eaceec42 `Merge branch 'data-structures/next' into master`**: first failure of
  `check.rs::a_file_import_cycle_without_declaration_cycle_checks_ok`
  (`error[load/import-cycle]`), which passes at 984b1df77 (its first parent).

The other 27 failing targets were not bisected; they are attributed above
only by message shape (see "One cause or several").

Caveats, read from the probe logs. The probes ran in one checkout, one after
another, and shared its image store, so the image-rejection results may
depend on the store's state. One commit in the interrupted bisect, 9f1109b32af8, refused
to run any target at all (`library modules nothing imports and no test names:
['lib/c0/k0_batch.hthr']`). That bisect also saw `readme.rs` fail at
ebdbbac1a9ca with a different error (a list-lint warning set), which is not
the error seen on master.

## One cause or several

Several: the logs show at least three distinct failure messages, and the probes
put them on three different commits. These are false `cyclic dependency
between declarations` errors (most `crates/elab` targets, first at
Stage 1b), `slices do not cover the delta` image rejections (the
`crates/cli/tests/native*`, `readme.rs` and `library.rs` targets, first at
Stage 1c), and `load/import-cycle` in `check.rs` (first at the merge).
`native_dropin.rs` and `library.rs` also show
`` `first_of` takes no type arguments `` / `unbound name fi_prop_leaf_fast` errors in
`lib/std/tactic/solver_induct.hthr`. These were not bisected.

## Failures (from `target/sentinel/suite.log`)

### `crates/elab/tests/constructor_values.rs`

```
[done  29/351] crates/elab/tests/constructor_values.rs: FAIL (exit=101, 1 failed) (0.17s, 0.1 CPU-s)
  | test constructor_values::a_tier1_child_field_eta_expands ... FAILED <0.009s>
  | failures:
  | ---- constructor_values::a_tier1_child_field_eta_expands stdout ----
  | thread 'constructor_values::a_tier1_child_field_eta_expands' (21653) panicked at crates/elab/tests/families/../constructor_values.rs:15:45:
  | 6:9: cyclic dependency between declarations: `ap` -> `t` -> `ap` (recursive functions that call each other need a `decreases` measure or mutual structural recu…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     constructor_values::a_tier1_child_field_eta_expands
  | … buffered log follows after targets finish
```

### `crates/cli/tests/library.rs`

```
[done  50/351] crates/cli/tests/library.rs: INCOMPLETE (exit=101, result-lines=0) (175.68s)
  | test every_library_module_checks ... FAILED <175.652s>
  | failures:
  | ---- every_library_module_checks stdout ----
  | build: x86_64_call_contract (failed):
  | build: sint (failed):
  | build: rt_held (failed):
  | build: stored_words (failed):
  | build: solver_induct (failed):
  | … buffered log follows after targets finish
  | output truncated after 1048576 bytes
```

### `crates/cli/tests/check.rs`

```
[done  55/351] crates/cli/tests/check.rs: FAIL (exit=101, 1 failed) (13.04s, 1.0 CPU-s)
  | test a_file_import_cycle_without_declaration_cycle_checks_ok ... FAILED <0.003s>
  | failures:
  | ---- a_file_import_cycle_without_declaration_cycle_checks_ok stdout ----
  | thread 'a_file_import_cycle_without_declaration_cycle_checks_ok' (23814) panicked at crates/cli/tests/check.rs:240:5:
  | assertion `left == right` failed: stderr: error[load/import-cycle]: import cycle: cyc_a -> cyc_b -> cyc_a
  |   left: Some(2)
  |  right: Some(0)
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_binary_search.rs`

```
[done  67/351] crates/cli/tests/native_binary_search.rs: FAIL (exit=101, 1 failed) (12.84s, 0.0 CPU-s)
  | test binary_search_agrees_with_partition_point ... FAILED <12.825s>
  | failures:
  | ---- binary_search_agrees_with_partition_point stdout ----
  | thread 'binary_search_agrees_with_partition_point' (25226) panicked at crates/cli/tests/native_binary_search.rs:51:5:
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta…
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta)…
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_dropin.rs`

```
[done  69/351] crates/cli/tests/native_dropin.rs: FAIL (exit=101, 5 failed) (44.02s, 3.9 CPU-s)
  | test dropin_objects_link_into_c_behind_libc_signatures ... FAILED <25.204s>
  | test crc32_with_a_stack_table_links_behind_zlibs_signature ... FAILED <27.527s>
  | test levenshtein_minimum_and_native_byte_distances ... FAILED <4.045s>
  | test owned_bulk_fills_respect_count_and_word_width ... FAILED <11.723s>
  | test dropin_spec_has_no_axioms ... FAILED <18.794s>
  | failures:
  | ---- dropin_objects_link_into_c_behind_libc_signatures stdout ----
  | thread 'dropin_objects_link_into_c_behind_libc_signatures' (25333) panicked at crates/cli/tests/native_dropin.rs:42:5:
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_lift_obj.rs`

```
[done  70/351] crates/cli/tests/native_lift_obj.rs: FAIL (exit=101, 6 failed) (40.06s, 0.8 CPU-s)
  | test audit_obj_census_of_gcc_leaf_routines ... FAILED <21.554s>
  | test audit_obj_separates_lifted_from_proved_and_names_the_gray ... FAILED <22.824s>
  | test lift_obj_mode1_loop_meets_the_owned_fn ... FAILED <4.276s>
  | test lift_obj_mode1_meets_the_owned_fn ... FAILED <6.974s>
  | test lift_obj_mode1_second_loop_meets_memchr8 ... FAILED <7.022s>
  | test lift_obj_mode1_third_loop_strlen_by_the_walk_tactic ... FAILED <8.390s>
  | failures:
  | ---- audit_obj_census_of_gcc_leaf_routines stdout ----
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_linked.rs`

```
[done  76/351] crates/cli/tests/native_linked.rs: FAIL (exit=101, 1 failed) (649.75s, 0.2 CPU-s)
  | test linked_exports_are_what_the_compiler_emits ... FAILED <649.726s>
  | failures:
  | ---- linked_exports_are_what_the_compiler_emits stdout ----
  | thread 'linked_exports_are_what_the_compiler_emits' (26600) panicked at crates/cli/tests/native_linked.rs:118:5:
  | compile-owned lib/_tests/lang/ownership/owned_union_find_tests.hthr uf_find (exit status: 1):
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_memory_contract` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuil…
  | error: error[elab/unclassified]: `first_of` takes no type arguments (only a `fn` or `theorem` declared `first_of<A, …>` does)
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native.rs`

```
[done  78/351] crates/cli/tests/native.rs: FAIL (exit=101, 1 failed) (32.11s, 4.6 CPU-s)
  | test source_to_native_binary ... FAILED <4.560s>
  | failures:
  | ---- source_to_native_binary stdout ----
  | thread 'source_to_native_binary' (3283) panicked at crates/cli/tests/native.rs:19:5:
  | note: `heather compile-x86` is now `heather native x86`; the old name keeps working
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta…
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | … buffered log follows after targets finish
```

### `crates/cli/tests/readme.rs`

```
[done  82/351] crates/cli/tests/readme.rs: FAIL (exit=101, 1 failed) (0.69s, 0.0 CPU-s)
  | test readme_examples_check ... FAILED <0.676s>
  | failures:
  | ---- readme_examples_check stdout ----
  | thread 'readme_examples_check' (5098) panicked at crates/cli/tests/readme.rs:138:9:
  | examples/readme/lines.hthr did not check:
  | error[elab/unclassified]: module `lines` could not be placed in its world: the image of `x86_64_data_read` is unusable: semantic image was rejected: invalid mo…
  |   --> examples/readme/lines.hthr:1:1
  |   |
  | … buffered log follows after targets finish
```

### `crates/cli/tests/showcase.rs`

```
[done  85/351] crates/cli/tests/showcase.rs: FAIL (exit=101, 5 failed) (8.17s, 0.1 CPU-s)
  | test cli_check_linux_spec_client ... FAILED <0.265s>
  | test cli_showcase_creal_client ... FAILED <1.917s>
  | test cli_showcase_ordered_field_client ... FAILED <1.726s>
  | test cli_showcase_rat_client ... FAILED <3.518s>
  | test cli_showcase_semiring_client ... FAILED <2.094s>
  | failures:
  | ---- cli_check_linux_spec_client stdout ----
  | thread 'cli_check_linux_spec_client' (5387) panicked at crates/cli/tests/showcase.rs:73:5:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/function_types.rs`

```
[done  95/351] crates/elab/tests/function_types.rs: FAIL (exit=101, 1 failed) (0.34s, 0.1 CPU-s)
  | test function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda ... FAILED <0.008s>
  | failures:
  | ---- function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda stdout ----
  | thread 'function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda' (6859) panicked at crates/elab/tests/families/../function_types.rs:14:45:
  | 11:13: cyclic dependency between declarations: `ap` -> `f` -> `ap` (recursive functions that call each other need a `decreases` measure or mutual structural re…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda
  | … buffered log follows after targets finish
```

### `crates/elab/tests/indexed_route_2b_declared.rs`

```
[done  110/351] crates/elab/tests/indexed_route_2b_declared.rs: FAIL (exit=101, 1 failed) (0.07s, 0.1 CPU-s)
  | test indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree ... FAILED <0.016s>
  | failures:
  | ---- indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree stdout ----
  | thread 'indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree' (7151) panicked at crates/elab/tests/families/../indexed_route_2b_declared.rs:34…
  | 11:1: cyclic dependency between declarations: `add` -> `a` -> `rd` -> `add` (recursive functions that call each other need a `decreases` measure or mutual stru…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree
  | … buffered log follows after targets finish
```

### `crates/elab/tests/indexed_route_2b_gen.rs`

```
[done  111/351] crates/elab/tests/indexed_route_2b_gen.rs: FAIL (exit=101, 1 failed) (0.08s, 0.1 CPU-s)
  | test indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes ... FAILED <0.007s>
  | failures:
  | ---- indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes stdout ----
  | thread 'indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes' (7173) panicked at crates/elab/tests/families/../indexed_route_…
  | 4:1: cyclic dependency between declarations: `add` -> `a` -> `count` -> `Tree` -> `add` (recursive functions that call each other need a `decreases` measure or…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes
  | … buffered log follows after targets finish
```

### `crates/elab/tests/iwf_no_confusion.rs`

```
[done  122/351] crates/elab/tests/iwf_no_confusion.rs: FAIL (exit=101, 1 failed) (0.10s, 0.2 CPU-s)
  | test iwf_no_confusion::a_neutral_side_is_not_a_constructor ... FAILED <0.004s>
  | failures:
  | ---- iwf_no_confusion::a_neutral_side_is_not_a_constructor stdout ----
  | thread 'iwf_no_confusion::a_neutral_side_is_not_a_constructor' (7353) panicked at crates/elab/tests/families/../support/mod.rs:363:36:
  | neutral: expected an error saying `needs both sides of the equation to be constructor applications`, got:
  | 10:1: cyclic dependency between declarations: `Rt` -> `n` -> `Rt` (recursive functions that call each other need a `decreases` measure or mutual structural rec…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_owned.rs`

```
[done  129/351] crates/cli/tests/native_owned.rs: FAIL (exit=101, 24 failed) (774.55s, 0.3 CPU-s)
  | test owned_client_refinement_tactics ... FAILED <5.668s>
  | test owned_bit_counts_compile_certify_and_run has been running for over 60 seconds
  | test owned_client_rules_and_learners has been running for over 60 seconds
  | test owned_bit_counts_compile_certify_and_run ... FAILED <84.527s>
  | test owned_client_rules_and_learners ... FAILED <82.910s>
  | test owned_div_rem_compile_certify_and_run has been running for over 60 seconds
  | test owned_erased_proof_params_compile_certify_and_run has been running for over 60 seconds
  | test owned_div_rem_compile_certify_and_run ... FAILED <110.698s>
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_bounded_list.rs`

```
[done  132/351] crates/elab/tests/lib_std_bounded_list.rs: FAIL (exit=101, 1 failed) (1.86s, 1.7 CPU-s)
  | test lib_std_bounded_list::an_invalid_fit_witness_is_rejected ... FAILED <1.834s>
  | failures:
  | ---- lib_std_bounded_list::an_invalid_fit_witness_is_rejected stdout ----
  | thread 'lib_std_bounded_list::an_invalid_fit_witness_is_rejected' (7610) panicked at crates/elab/tests/families/../support/mod.rs:395:13:
  | bounded_list did not check:
  | 37:1: cyclic dependency between declarations: `BoundedList` -> `capacity` -> `BoundedList` (recursive functions that call each other need a `decreases` measure…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_creal.rs`

```
[done  137/351] crates/elab/tests/lib_std_creal.rs: FAIL (exit=101, 3 failed) (11.43s, 8.5 CPU-s)
  | test lib_std_creal::laws_are_not_termwise ... FAILED <2.739s>
  | test lib_std_creal::lemmas_are_cited_at_their_own_statements ... FAILED <7.185s>
  | test lib_std_creal::the_inverse_needs_a_gap ... FAILED <8.650s>
  | failures:
  | ---- lib_std_creal::laws_are_not_termwise stdout ----
  | thread 'lib_std_creal::laws_are_not_termwise' (7734) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | 469:1: cyclic dependency between declarations: `Rat` -> `generate decidable(…)` -> `Rat::Lt` -> `Rat` (recursive functions that call each other need a `decreas…
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_program.rs`

```
[done  140/351] crates/cli/tests/native_program.rs: FAIL (exit=101, 2 failed) (599.41s, 1.9 CPU-s)
  | test programs_with_measured_loops_execute ... FAILED <40.127s>
  | test programs_with_shifts_execute ... FAILED <20.032s>
  | failures:
  | ---- programs_with_measured_loops_execute stdout ----
  | thread '<unnamed>' (5093) panicked at crates/cli/tests/native_program.rs:226:17:
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_memory_contract` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuil…
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_tools.rs`

```
[done  145/351] crates/cli/tests/native_tools.rs: FAIL (exit=101, 2 failed) (380.74s, 10.9 CPU-s)
  | test a_tool_calls_a_runtime_fn ... FAILED <4.675s>
  | test a_procedure_and_a_function_compile_into_one_file has been running for over 60 seconds
  | test compiled_ascii_check_reads_its_whole_input_then_answers has been running for over 60 seconds
  | test compiled_cat_files_runs_as_gnu_cat has been running for over 60 seconds
  | test compiled_grep_f_runs_as_gnu_grep has been running for over 60 seconds
  | test compiled_head_holding_its_whole_input_runs_as_gnu_head has been running for over 60 seconds
  | test compiled_wc_calling_a_function_over_its_buffer_counts_as_gnu_wc ... FAILED <4.579s>
  | failures:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_ordered_field.rs`

```
[done  148/351] crates/elab/tests/lib_std_ordered_field.rs: FAIL (exit=101, 4 failed) (26.43s, 9.7 CPU-s)
  | test lib_std_ordered_field::a_wrong_law_is_refused ... FAILED <3.931s>
  | test lib_std_ordered_field::each_layer_is_refused_one_layer_down ... FAILED <10.172s>
  | test lib_std_ordered_field::nothing_in_the_interface_decides ... FAILED <13.926s>
  | test lib_std_ordered_field::the_inverse_wants_its_own_argument_apart ... FAILED <16.236s>
  | failures:
  | ---- lib_std_ordered_field::a_wrong_law_is_refused stdout ----
  | thread 'lib_std_ordered_field::a_wrong_law_is_refused' (8308) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_semiring.rs`

```
[done  152/351] crates/elab/tests/lib_std_semiring.rs: FAIL (exit=101, 3 failed) (22.95s, 8.0 CPU-s)
  | test lib_std_semiring::at_rat_a_law_holds_modulo_same ... FAILED <6.273s>
  | test lib_std_semiring::each_layer_is_refused_one_layer_down ... FAILED <14.674s>
  | test lib_std_semiring::nat_has_no_ring_and_laws_are_checked ... FAILED <16.649s>
  | failures:
  | ---- lib_std_semiring::at_rat_a_law_holds_modulo_same stdout ----
  | thread 'lib_std_semiring::at_rat_a_law_holds_modulo_same' (8886) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | 469:1: cyclic dependency between declarations: `Rat` -> `generate decidable(…)` -> `Rat::Lt` -> `Rat` (recursive functions that call each other need a `decreas…
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_float.rs`

```
[done  154/351] crates/elab/tests/lib_std_float.rs: FAIL (exit=101, 8 failed) (47.39s, 20.4 CPU-s)
  | test lib_std_float::a_product_of_too_many_roundings_is_refused ... FAILED <4.466s>
  | test lib_std_float::an_inexact_decimal_literal_draws_a_warning ... FAILED <9.140s>
  | test lib_std_float::an_unrepresentable_hex_float_is_refused ... FAILED <9.200s>
  | test lib_std_float::arithmetic_lemmas_are_cited_at_their_own_statements ... FAILED <7.103s>
  | test lib_std_float::division_at_a_format_without_nan_needs_its_evidence ... FAILED <8.840s>
  | test lib_std_float::error_bounds_are_cited_at_their_own_statements ... FAILED <14.042s>
  | test lib_std_float::rounding_correctness_is_cited_at_its_own_mode_and_value ... FAILED <16.284s>
  | test lib_std_float::rounding_laws_are_cited_at_their_own_statements ... FAILED <17.041s>
  | … buffered log follows after targets finish
```

### `crates/elab/tests/omega_defined_propositions.rs`

```
[done  185/351] crates/elab/tests/omega_defined_propositions.rs: FAIL (exit=101, 1 failed) (0.17s, 0.1 CPU-s)
  | test omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded ... FAILED <0.010s>
  | failures:
  | ---- omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded stdout ----
  | thread 'omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded' (10005) panicked at crates/elab/tests/families/../omega_defined_proposi…
  | expected this to check, got: cyclic dependency between declarations: `NBelow` -> `n` -> `NBelow` (recursive functions that call each other need a `decreases` m…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded
  | … buffered log follows after targets finish
```

### `crates/elab/tests/omega_fact_arguments.rs`

```
[done  186/351] crates/elab/tests/omega_fact_arguments.rs: FAIL (exit=101, 1 failed) (0.27s, 0.2 CPU-s)
  | test omega_fact_arguments::several_arguments_combine ... FAILED <0.004s>
  | failures:
  | ---- omega_fact_arguments::several_arguments_combine stdout ----
  | thread 'omega_fact_arguments::several_arguments_combine' (10026) panicked at crates/elab/tests/families/../omega_fact_arguments.rs:72:31:
  | expected this to check, got: cyclic dependency between declarations: `ibump_ge` -> `t` -> `ibump_ge` (recursive functions that call each other need a `decrease…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     omega_fact_arguments::several_arguments_combine
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_rat.rs`

```
[done  194/351] crates/elab/tests/lib_std_rat.rs: FAIL (exit=101, 9 failed) (45.75s, 24.0 CPU-s)
  | test lib_std_rat::a_denominator_carries_its_positivity ... FAILED <5.108s>
  | test lib_std_rat::a_power_needs_its_side_condition ... FAILED <10.969s>
  | test lib_std_rat::an_inverse_needs_apartness ... FAILED <14.137s>
  | test lib_std_rat::calc_chains_prove_no_more_than_their_steps ... FAILED <16.285s>
  | test lib_std_rat::cancellation_is_only_by_a_positive ... FAILED <14.890s>
  | test lib_std_rat::lemmas_are_cited_at_their_own_statements ... FAILED <9.592s>
  | test lib_std_rat::rel_cong_checks_its_context ... FAILED <5.260s>
  | test lib_std_rat::ring_and_omega_read_fields_of_a_record_with_a_proof_field ... FAILED <5.360s>
  | … buffered log follows after targets finish
```

### `crates/elab/tests/pos_binder_sugar.rs`

```
[done  205/351] crates/elab/tests/pos_binder_sugar.rs: FAIL (exit=101, 1 failed) (0.20s, 0.1 CPU-s)
  | test pos_binder_sugar::a_field_declares_a_rule_about_its_projection ... FAILED <0.001s>
  | failures:
  | ---- pos_binder_sugar::a_field_declares_a_rule_about_its_projection stdout ----
  | thread 'pos_binder_sugar::a_field_declares_a_rule_about_its_projection' (10289) panicked at crates/elab/tests/families/../pos_binder_sugar.rs:47:9:
  | expected success, got: 4:1: cyclic dependency between declarations: `Frac` -> `den` -> `Frac` (recursive functions that call each other need a `decreases` meas…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     pos_binder_sugar::a_field_declares_a_rule_about_its_projection
  | … buffered log follows after targets finish
```

### `crates/elab/tests/recursion_meaning.rs`

```
[done  215/351] crates/elab/tests/recursion_meaning.rs: FAIL (exit=101, 1 failed) (0.15s, 0.1 CPU-s)
  | test recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure ... FAILED <0.001s>
  | failures:
  | ---- recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure stdout ----
  | thread 'recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure' (10509) panicked at crates/elab/tests/families/../recursion_meaning.rs:7…
  | expected this to check, got: cyclic dependency between declarations: `plus` -> `a` -> `plus` (recursive functions that call each other need a `decreases` measu…
  | fn a(n: Nat, x: Nat) -> Nat { let y = plus(x, 1); match n { Zero => x, Succ(k) => a(k, y) } }
  |         theorem a_2(): a(2, 0) = 2 { refl }
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_generate.rs`

```
[done  234/351] crates/elab/tests/tactic_generate.rs: FAIL (exit=101, 2 failed) (0.14s, 0.1 CPU-s)
  | test tactic_generate::forged_parameters_are_refused ... FAILED <0.102s>
  | test tactic_generate::names_are_checked ... FAILED <0.002s>
  | failures:
  | ---- tactic_generate::forged_parameters_are_refused stdout ----
  | thread 'tactic_generate::forged_parameters_are_refused' (10949) panicked at crates/elab/tests/families/../tactic_generate.rs:91:5:
  | cyclic dependency between declarations: `forged` -> `generate forged(…)` -> `forged` (recursive functions that call each other need a `decreases` measure or mu…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | ---- tactic_generate::names_are_checked stdout ----
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_snapshot.rs`

```
[done  236/351] crates/elab/tests/tactic_snapshot.rs: FAIL (exit=101, 1 failed) (0.23s, 0.1 CPU-s)
  | test tactic_snapshot::generators_have_no_snapshot ... FAILED <0.001s>
  | failures:
  | ---- tactic_snapshot::generators_have_no_snapshot stdout ----
  | thread 'tactic_snapshot::generators_have_no_snapshot' (11086) panicked at crates/elab/tests/families/../tactic_snapshot.rs:307:5:
  | cyclic dependency between declarations: `snap_gen` -> `generate snap_gen(…)` -> `snap_gen` (recursive functions that call each other need a `decreases` measure…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     tactic_snapshot::generators_have_no_snapshot
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_splits.rs`

```
[done  238/351] crates/elab/tests/tactic_splits.rs: FAIL (exit=101, 1 failed) (0.37s, 0.2 CPU-s)
  | test tactic_splits::constructor_splits_independent_fields ... FAILED <0.048s>
  | failures:
  | ---- tactic_splits::constructor_splits_independent_fields stdout ----
  | thread 'tactic_splits::constructor_splits_independent_fields' (11222) panicked at crates/elab/tests/families/../tactic_splits.rs:94:5:
  | cyclic dependency between declarations: `fields` -> `t` -> `fields` (recursive functions that call each other need a `decreases` measure or mutual structural r…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     tactic_splits::constructor_splits_independent_fields
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_host.rs`

```
[done  240/351] crates/elab/tests/tactic_host.rs: FAIL (exit=101, 2 failed) (1.63s, 1.6 CPU-s)
  | test tactic_host::a_forward_tactic_can_infer_its_own_result ... FAILED <0.109s>
  | test tactic_host::view_dispatches_on_the_goal ... FAILED <0.006s>
  | failures:
  | ---- tactic_host::a_forward_tactic_can_infer_its_own_result stdout ----
  | thread 'tactic_host::a_forward_tactic_can_infer_its_own_result' (10970) panicked at crates/elab/tests/families/../tactic_host.rs:197:5:
  | cyclic dependency between declarations: `unfinished` -> `t` -> `unfinished` (recursive functions that call each other need a `decreases` measure or mutual stru…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | ---- tactic_host::view_dispatches_on_the_goal stdout ----
  | … buffered log follows after targets finish
```

### `crates/elab/tests/warnings.rs`

```
[done  263/351] crates/elab/tests/warnings.rs: FAIL (exit=101, 1 failed) (0.59s, 0.6 CPU-s)
  | test warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation ... FAILED <0.005s>
  | failures:
  | ---- warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation stdout ----
  | thread 'warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation' (11730) panicked at crates/elab/tests/families/../warnings.rs:389:5:
  | assertion `left == right` failed: []
  |   left: 0
  |  right: 1
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```

