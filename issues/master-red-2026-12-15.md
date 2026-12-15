---
title: Master red 2026-12-15 — 32 targets (elab cyclic-dependency refusals, cli library/native), suite INCOMPLETE
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-15
updated: 2026-12-15
---

Nightly sentinel on master `3eaceec42` (Merge branch 'data-structures/next' into master).

Suite line: `== suite: INCOMPLETE (4582 passed before death, 93 failed) ==` (fresh box, exact images; runner wall time 1515 s).
Last green run: `6ccb4eecf4a3` (2026-12-08, `== suite: 4400 passed, 0 failed, 5 ignored ==`), 178 first-parent merges back.

## The sentinel itself failed twice on this run

`scripts/sentinel run` did not produce the report or the bisect by itself:

1. After the suite it died with a traceback and no `target/sentinel/report.md`:
   ```
     File "scripts/sentinel", line 151, in target_cpu
       return {r[2]: float(r[3]) for r in rows if r[0] == newest}
   ValueError: could not convert string to float: ''
   ```
   The row it read from `target/test-target-timings-full.tsv` is the INCOMPLETE target's, whose CPU field is empty:
   `2026-12-15T09:05:00.824Z	190.073	crates/cli/tests/library.rs		1233.0`.
2. Resumed from the saved `suite.log` (script unmodified, `target_cpu` skipping the empty field), it reported
   "The last green run (6ccb4eecf4a3) is not an ancestor of this commit; no bisect." The checkout was shallow at that point
   (`git rev-parse --is-shallow-repository` = true); after `git fetch --unshallow`,
   `git merge-base --is-ancestor 6ccb4eecf4a3 3eaceec` exits 0. `run` tests ancestry before `bisect()` unshallows.

The bisect below was therefore driven by hand with the script's own `run_suite`/`target_args` over the same
first-parent range. It ran into the session's background time limit three times and is partial (see the table).
The relocation audit line of the resumed report: "Relocation audit from 6ccb4eecf4a3: a library check failed".

## Failing targets and first failing merge

None of the blamed commits' subjects carries a PR number, and the GitHub API lists no pull request for
`471d6cd64`, `c720a4948` or `7496d3838`.

| target | first failing merge |
|---|---|
| `crates/cli/tests/check.rs` | `3eaceec42 Merge branch 'data-structures/next' into master` |
| `crates/cli/tests/library.rs` | failed at all 8 probed merges, so the bisect lands on the first merge after the last green run (`93a605478`) by construction; one probe (`3b8e41a1ff93`) failed differently (exit 1 in 4 s, "library modules nothing imports and no test names"). Not a trustworthy blame. |
| `crates/cli/tests/native.rs` | `7496d3838 Prove logical immediates, NOT and direct narrowing moves in x86 lowering` |
| `crates/cli/tests/native_binary_search.rs` | not bisected (time limit) |
| `crates/cli/tests/native_dropin.rs` | not bisected (time limit) |
| `crates/cli/tests/native_lift_obj.rs` | not bisected (time limit) |
| `crates/cli/tests/native_linked.rs` | not bisected (time limit) |
| `crates/cli/tests/native_owned.rs` | not bisected (time limit) |
| `crates/cli/tests/native_program.rs` | not bisected (time limit) |
| `crates/cli/tests/native_tools.rs` | not bisected (time limit) |
| `crates/cli/tests/readme.rs` | not established: probes were not monotone (`e5602fd3ec37` fail, `cf3e26b665cf` pass, `ebdbbac1a9ca` fail, `0479edf40aca` pass) before the time limit. |
| `crates/cli/tests/showcase.rs` | not bisected (time limit) |
| `crates/elab/tests/constructor_values.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/function_types.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/indexed_route_2b_declared.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/indexed_route_2b_gen.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/iwf_no_confusion.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/lib_std_bounded_list.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/lib_std_creal.rs` | `c720a4948 elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration` |
| `crates/elab/tests/lib_std_float.rs` | `c720a4948 elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration` |
| `crates/elab/tests/lib_std_ordered_field.rs` | `c720a4948 elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration` |
| `crates/elab/tests/lib_std_rat.rs` | `c720a4948 elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration` |
| `crates/elab/tests/lib_std_semiring.rs` | `c720a4948 elab+cli: Stage 1c cross-file cyclic SCC elaboration and CLI integration` |
| `crates/elab/tests/omega_defined_propositions.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/omega_fact_arguments.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/pos_binder_sugar.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/recursion_meaning.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/tactic_generate.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/tactic_host.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/tactic_snapshot.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/tactic_splits.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |
| `crates/elab/tests/warnings.rs` | `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank` |

Blamed merges, in first-parent order: `7496d3838` (2026-12-12, 56th from head), `471d6cd64` (2026-12-13, 4th from head),
`c720a4948` (2026-12-13, 3rd from head), `3eaceec42` (head).

Processes past 60% of their own CPU rail: `298.3 CPU-s  99% of 300 s  crates/core-kernel/tests/k0_5_sweep.rs` (it passed; not a failing target).

## One cause or several

Several: the logs show at least three distinct errors — `cyclic dependency between declarations: …` refusals (the elab
targets, bisected to the adjacent Stage 1b/1c merges `471d6cd64`/`c720a4948`), `semantic image was rejected: invalid
module-image structure: slices do not cover the delta` in the cli native targets, and `error[load/import-cycle]` in
`check.rs` (bisected to the head merge) — and `native.rs` bisects to a fourth, earlier merge (`7496d3838`).

## Failures from `target/sentinel/suite.log`

First lines after each target's `[done … FAIL`/`INCOMPLETE` line (lines cut at 300 characters).

### `crates/cli/tests/check.rs`

```
[done  52/351] crates/cli/tests/check.rs: FAIL (exit=101, 1 failed) (17.55s, 1.3 CPU-s)
  | test a_file_import_cycle_without_declaration_cycle_checks_ok ... FAILED <0.014s>
  | failures:
  | ---- a_file_import_cycle_without_declaration_cycle_checks_ok stdout ----
  | thread 'a_file_import_cycle_without_declaration_cycle_checks_ok' (6647) panicked at crates/cli/tests/check.rs:240:5:
  | assertion `left == right` failed: stderr: error[load/import-cycle]: import cycle: cyc_a -> cyc_b -> cyc_a
  |   left: Some(2)
  |  right: Some(0)
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```

### `crates/cli/tests/library.rs`

```
[done  50/351] crates/cli/tests/library.rs: INCOMPLETE (exit=101, result-lines=0) (190.07s)
  | test every_library_module_checks ... FAILED <188.799s>
  | failures:
  | ---- every_library_module_checks stdout ----
  | build: x86_64_call_contract (failed):
  | build: sint (failed):
  | build: rt_held (failed):
  | build: rat (failed):
  | build: stored_words (failed):
  | … buffered log follows after targets finish
  | output truncated after 1048576 bytes
```

### `crates/cli/tests/native.rs`

```
[done  78/351] crates/cli/tests/native.rs: FAIL (exit=101, 1 failed) (22.32s, 4.3 CPU-s)
  | test source_to_native_binary ... FAILED <4.230s>
  | failures:
  | ---- source_to_native_binary stdout ----
  | thread 'source_to_native_binary' (18481) panicked at crates/cli/tests/native.rs:19:5:
  | note: `heather compile-x86` is now `heather native x86`; the old name keeps working
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta…
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_binary_search.rs`

```
[done  67/351] crates/cli/tests/native_binary_search.rs: FAIL (exit=101, 1 failed) (14.24s, 0.0 CPU-s)
  | test binary_search_agrees_with_partition_point ... FAILED <14.062s>
  | failures:
  | ---- binary_search_agrees_with_partition_point stdout ----
  | thread 'binary_search_agrees_with_partition_point' (8099) panicked at crates/cli/tests/native_binary_search.rs:51:5:
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta…
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: the previous image of module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta)…
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_dropin.rs`

```
[done  69/351] crates/cli/tests/native_dropin.rs: FAIL (exit=101, 5 failed) (48.94s, 3.7 CPU-s)
  | test crc32_with_a_stack_table_links_behind_zlibs_signature ... FAILED <27.168s>
  | test dropin_objects_link_into_c_behind_libc_signatures ... FAILED <29.653s>
  | test levenshtein_minimum_and_native_byte_distances ... FAILED <3.870s>
  | test owned_bulk_fills_respect_count_and_word_width ... FAILED <14.347s>
  | test dropin_spec_has_no_axioms ... FAILED <21.741s>
  | failures:
  | ---- crc32_with_a_stack_table_links_behind_zlibs_signature stdout ----
  | thread 'crc32_with_a_stack_table_links_behind_zlibs_signature' (8205) panicked at crates/cli/tests/native_dropin.rs:42:5:
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_lift_obj.rs`

```
[done  70/351] crates/cli/tests/native_lift_obj.rs: FAIL (exit=101, 6 failed) (44.12s, 0.8 CPU-s)
  | test audit_obj_census_of_gcc_leaf_routines ... FAILED <24.316s>
  | test audit_obj_separates_lifted_from_proved_and_names_the_gray ... FAILED <25.712s>
  | test lift_obj_mode1_loop_meets_the_owned_fn ... FAILED <3.516s>
  | test lift_obj_mode1_meets_the_owned_fn ... FAILED <5.377s>
  | test lift_obj_mode1_second_loop_meets_memchr8 ... FAILED <7.954s>
  | test lift_obj_mode1_third_loop_strlen_by_the_walk_tactic ... FAILED <9.750s>
  | failures:
  | ---- audit_obj_census_of_gcc_leaf_routines stdout ----
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_linked.rs`

```
[done  76/351] crates/cli/tests/native_linked.rs: FAIL (exit=101, 1 failed) (711.54s, 0.3 CPU-s)
  | test linked_exports_are_what_the_compiler_emits ... FAILED <711.340s>
  | failures:
  | ---- linked_exports_are_what_the_compiler_emits stdout ----
  | thread 'linked_exports_are_what_the_compiler_emits' (9497) panicked at crates/cli/tests/native_linked.rs:118:5:
  | compile-owned lib/lang/lexer/lexer_escape.hthr lex_escape_step (exit status: 1):
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_memory_contract` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuil…
  | error: error[elab/unclassified]: `first_of` takes no type arguments (only a `fn` or `theorem` declared `first_of<A, …>` does)
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_owned.rs`

```
[done  91/351] crates/cli/tests/native_owned.rs: FAIL (exit=101, 24 failed) (871.82s, 0.2 CPU-s)
  | test owned_client_refinement_tactics ... FAILED <5.278s>
  | test owned_bit_counts_compile_certify_and_run has been running for over 60 seconds
  | test owned_client_rules_and_learners has been running for over 60 seconds
  | test owned_bit_counts_compile_certify_and_run ... FAILED <142.747s>
  | test owned_client_rules_and_learners ... FAILED <139.891s>
  | test owned_div_rem_compile_certify_and_run has been running for over 60 seconds
  | test owned_erased_proof_params_compile_certify_and_run has been running for over 60 seconds
  | test owned_div_rem_compile_certify_and_run ... FAILED <118.293s>
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_program.rs`

```
[done  138/351] crates/cli/tests/native_program.rs: FAIL (exit=101, 2 failed) (574.73s, 2.0 CPU-s)
  | test programs_with_measured_loops_execute ... FAILED <45.199s>
  | test programs_with_shifts_execute ... FAILED <17.850s>
  | failures:
  | ---- programs_with_measured_loops_execute stdout ----
  | thread '<unnamed>' (20217) panicked at crates/cli/tests/native_program.rs:226:17:
  | cache: stored module `function_ir_lower` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_data_read` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuilding
  | cache: stored module `x86_64_memory_contract` is unusable (semantic image was rejected: invalid module-image structure: slices do not cover the delta) — rebuil…
  | … buffered log follows after targets finish
```

### `crates/cli/tests/native_tools.rs`

```
[done  145/351] crates/cli/tests/native_tools.rs: FAIL (exit=101, 2 failed) (348.24s, 11.2 CPU-s)
  | test a_tool_calls_a_runtime_fn ... FAILED <4.777s>
  | test a_procedure_and_a_function_compile_into_one_file has been running for over 60 seconds
  | test compiled_ascii_check_reads_its_whole_input_then_answers has been running for over 60 seconds
  | test compiled_echo_runs_as_gnu_echo has been running for over 60 seconds
  | test compiled_grep_f_runs_as_gnu_grep has been running for over 60 seconds
  | test compiled_wc_calling_a_function_over_its_buffer_counts_as_gnu_wc ... FAILED <4.666s>
  | failures:
  | ---- a_tool_calls_a_runtime_fn stdout ----
  | … buffered log follows after targets finish
```

### `crates/cli/tests/readme.rs`

```
[done  82/351] crates/cli/tests/readme.rs: FAIL (exit=101, 1 failed) (0.96s, 0.0 CPU-s)
  | test readme_examples_check ... FAILED <0.843s>
  | failures:
  | ---- readme_examples_check stdout ----
  | thread 'readme_examples_check' (20279) panicked at crates/cli/tests/readme.rs:138:9:
  | examples/readme/lines.hthr did not check:
  | error[elab/unclassified]: module `lines` could not be placed in its world: the image of `x86_64_data_read` is unusable: semantic image was rejected: invalid mo…
  |   --> examples/readme/lines.hthr:1:1
  |   |
  | … buffered log follows after targets finish
```

### `crates/cli/tests/showcase.rs`

```
[done  85/351] crates/cli/tests/showcase.rs: FAIL (exit=101, 5 failed) (9.31s, 0.1 CPU-s)
  | test cli_check_linux_spec_client ... FAILED <0.294s>
  | test cli_showcase_creal_client ... FAILED <2.079s>
  | test cli_showcase_ordered_field_client ... FAILED <2.342s>
  | test cli_showcase_rat_client ... FAILED <4.277s>
  | test cli_showcase_semiring_client ... FAILED <2.369s>
  | failures:
  | ---- cli_check_linux_spec_client stdout ----
  | thread 'cli_check_linux_spec_client' (20605) panicked at crates/cli/tests/showcase.rs:73:5:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/constructor_values.rs`

```
[done  29/351] crates/elab/tests/constructor_values.rs: FAIL (exit=101, 1 failed) (0.46s, 0.2 CPU-s)
  | test constructor_values::a_tier1_child_field_eta_expands ... FAILED <0.283s>
  | failures:
  | ---- constructor_values::a_tier1_child_field_eta_expands stdout ----
  | thread 'constructor_values::a_tier1_child_field_eta_expands' (4695) panicked at crates/elab/tests/families/../constructor_values.rs:15:45:
  | 6:9: cyclic dependency between declarations: `ap` -> `t` -> `ap` (recursive functions that call each other need a `decreases` measure or mutual structural recu…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     constructor_values::a_tier1_child_field_eta_expands
  | … buffered log follows after targets finish
```

### `crates/elab/tests/function_types.rs`

```
[done  95/351] crates/elab/tests/function_types.rs: FAIL (exit=101, 1 failed) (0.46s, 0.1 CPU-s)
  | test function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda ... FAILED <0.007s>
  | failures:
  | ---- function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda stdout ----
  | thread 'function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda' (22056) panicked at crates/elab/tests/families/../function_types.rs:14:45:
  | 11:13: cyclic dependency between declarations: `ap` -> `f` -> `ap` (recursive functions that call each other need a `decreases` measure or mutual structural re…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     function_types::interactions::an_alias_is_shifted_correctly_under_a_lambda
  | … buffered log follows after targets finish
```

### `crates/elab/tests/indexed_route_2b_declared.rs`

```
[done  111/351] crates/elab/tests/indexed_route_2b_declared.rs: FAIL (exit=101, 1 failed) (0.13s, 0.1 CPU-s)
  | test indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree ... FAILED <0.008s>
  | failures:
  | ---- indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree stdout ----
  | thread 'indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree' (22374) panicked at crates/elab/tests/families/../indexed_route_2b_declared.rs:3…
  | 11:1: cyclic dependency between declarations: `add` -> `a` -> `rd` -> `add` (recursive functions that call each other need a `decreases` measure or mutual stru…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     indexed_route_2b_declared::a_flat_declared_index_inverts_by_case_tree
  | … buffered log follows after targets finish
```

### `crates/elab/tests/indexed_route_2b_gen.rs`

```
[done  113/351] crates/elab/tests/indexed_route_2b_gen.rs: FAIL (exit=101, 1 failed) (0.16s, 0.2 CPU-s)
  | test indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes ... FAILED <0.012s>
  | failures:
  | ---- indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes stdout ----
  | thread 'indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes' (22394) panicked at crates/elab/tests/families/../indexed_route…
  | 4:1: cyclic dependency between declarations: `add` -> `a` -> `count` -> `Tree` -> `add` (recursive functions that call each other need a `decreases` measure or…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes
  | … buffered log follows after targets finish
```

### `crates/elab/tests/iwf_no_confusion.rs`

```
[done  122/351] crates/elab/tests/iwf_no_confusion.rs: FAIL (exit=101, 1 failed) (0.24s, 0.2 CPU-s)
  | test iwf_no_confusion::a_neutral_side_is_not_a_constructor ... FAILED <0.005s>
  | failures:
  | ---- iwf_no_confusion::a_neutral_side_is_not_a_constructor stdout ----
  | thread 'iwf_no_confusion::a_neutral_side_is_not_a_constructor' (22584) panicked at crates/elab/tests/families/../support/mod.rs:363:36:
  | neutral: expected an error saying `needs both sides of the equation to be constructor applications`, got:
  | 10:1: cyclic dependency between declarations: `Rt` -> `n` -> `Rt` (recursive functions that call each other need a `decreases` measure or mutual structural rec…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_bounded_list.rs`

```
[done  135/351] crates/elab/tests/lib_std_bounded_list.rs: FAIL (exit=101, 1 failed) (2.31s, 1.9 CPU-s)
  | test lib_std_bounded_list::an_invalid_fit_witness_is_rejected ... FAILED <2.292s>
  | failures:
  | ---- lib_std_bounded_list::an_invalid_fit_witness_is_rejected stdout ----
  | thread 'lib_std_bounded_list::an_invalid_fit_witness_is_rejected' (22795) panicked at crates/elab/tests/families/../support/mod.rs:395:13:
  | bounded_list did not check:
  | 37:1: cyclic dependency between declarations: `BoundedList` -> `capacity` -> `BoundedList` (recursive functions that call each other need a `decreases` measure…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_creal.rs`

```
[done  137/351] crates/elab/tests/lib_std_creal.rs: FAIL (exit=101, 3 failed) (14.87s, 10.6 CPU-s)
  | test lib_std_creal::laws_are_not_termwise ... FAILED <3.720s>
  | test lib_std_creal::lemmas_are_cited_at_their_own_statements ... FAILED <9.104s>
  | test lib_std_creal::the_inverse_needs_a_gap ... FAILED <11.096s>
  | failures:
  | ---- lib_std_creal::laws_are_not_termwise stdout ----
  | thread 'lib_std_creal::laws_are_not_termwise' (22867) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | 469:1: cyclic dependency between declarations: `Rat` -> `generate decidable(…)` -> `Rat::Lt` -> `Rat` (recursive functions that call each other need a `decreas…
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_float.rs`

```
[done  154/351] crates/elab/tests/lib_std_float.rs: FAIL (exit=101, 8 failed) (55.97s, 24.8 CPU-s)
  | test lib_std_float::a_product_of_too_many_roundings_is_refused ... FAILED <5.722s>
  | test lib_std_float::an_inexact_decimal_literal_draws_a_warning ... FAILED <11.328s>
  | test lib_std_float::an_unrepresentable_hex_float_is_refused ... FAILED <11.409s>
  | test lib_std_float::arithmetic_lemmas_are_cited_at_their_own_statements ... FAILED <10.928s>
  | test lib_std_float::division_at_a_format_without_nan_needs_its_evidence ... FAILED <11.650s>
  | test lib_std_float::error_bounds_are_cited_at_their_own_statements ... FAILED <15.909s>
  | test lib_std_float::rounding_correctness_is_cited_at_its_own_mode_and_value ... FAILED <19.765s>
  | test lib_std_float::rounding_laws_are_cited_at_their_own_statements ... FAILED <17.742s>
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_ordered_field.rs`

```
[done  148/351] crates/elab/tests/lib_std_ordered_field.rs: FAIL (exit=101, 4 failed) (26.40s, 11.0 CPU-s)
  | test lib_std_ordered_field::a_wrong_law_is_refused ... FAILED <2.907s>
  | test lib_std_ordered_field::each_layer_is_refused_one_layer_down ... FAILED <9.782s>
  | test lib_std_ordered_field::nothing_in_the_interface_decides ... FAILED <14.139s>
  | test lib_std_ordered_field::the_inverse_wants_its_own_argument_apart ... FAILED <16.582s>
  | failures:
  | ---- lib_std_ordered_field::a_wrong_law_is_refused stdout ----
  | thread 'lib_std_ordered_field::a_wrong_law_is_refused' (23574) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_rat.rs`

```
[done  195/351] crates/elab/tests/lib_std_rat.rs: FAIL (exit=101, 9 failed) (54.23s, 27.1 CPU-s)
  | test lib_std_rat::a_denominator_carries_its_positivity ... FAILED <7.002s>
  | test lib_std_rat::a_power_needs_its_side_condition ... FAILED <13.752s>
  | test lib_std_rat::an_inverse_needs_apartness ... FAILED <16.488s>
  | test lib_std_rat::calc_chains_prove_no_more_than_their_steps ... FAILED <19.605s>
  | test lib_std_rat::cancellation_is_only_by_a_positive ... FAILED <17.420s>
  | test lib_std_rat::lemmas_are_cited_at_their_own_statements ... FAILED <10.637s>
  | test lib_std_rat::rel_cong_checks_its_context ... FAILED <6.448s>
  | test lib_std_rat::ring_and_omega_read_fields_of_a_record_with_a_proof_field ... FAILED <6.339s>
  | … buffered log follows after targets finish
```

### `crates/elab/tests/lib_std_semiring.rs`

```
[done  152/351] crates/elab/tests/lib_std_semiring.rs: FAIL (exit=101, 3 failed) (24.66s, 8.9 CPU-s)
  | test lib_std_semiring::at_rat_a_law_holds_modulo_same ... FAILED <7.170s>
  | test lib_std_semiring::each_layer_is_refused_one_layer_down ... FAILED <17.122s>
  | test lib_std_semiring::nat_has_no_ring_and_laws_are_checked ... FAILED <17.453s>
  | failures:
  | ---- lib_std_semiring::at_rat_a_law_holds_modulo_same stdout ----
  | thread 'lib_std_semiring::at_rat_a_law_holds_modulo_same' (24355) panicked at crates/elab/tests/families/../support/mod.rs:157:13:
  | rat did not check:
  | 469:1: cyclic dependency between declarations: `Rat` -> `generate decidable(…)` -> `Rat::Lt` -> `Rat` (recursive functions that call each other need a `decreas…
  | … buffered log follows after targets finish
```

### `crates/elab/tests/omega_defined_propositions.rs`

```
[done  185/351] crates/elab/tests/omega_defined_propositions.rs: FAIL (exit=101, 1 failed) (0.18s, 0.2 CPU-s)
  | test omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded ... FAILED <0.014s>
  | failures:
  | ---- omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded stdout ----
  | thread 'omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded' (25455) panicked at crates/elab/tests/families/../omega_defined_proposi…
  | expected this to check, got: cyclic dependency between declarations: `NBelow` -> `n` -> `NBelow` (recursive functions that call each other need a `decreases` m…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     omega_defined_propositions::a_fact_through_a_defined_relation_is_read_unfolded
  | … buffered log follows after targets finish
```

### `crates/elab/tests/omega_fact_arguments.rs`

```
[done  186/351] crates/elab/tests/omega_fact_arguments.rs: FAIL (exit=101, 1 failed) (0.30s, 0.2 CPU-s)
  | test omega_fact_arguments::several_arguments_combine ... FAILED <0.009s>
  | failures:
  | ---- omega_fact_arguments::several_arguments_combine stdout ----
  | thread 'omega_fact_arguments::several_arguments_combine' (25478) panicked at crates/elab/tests/families/../omega_fact_arguments.rs:72:31:
  | expected this to check, got: cyclic dependency between declarations: `ibump_ge` -> `t` -> `ibump_ge` (recursive functions that call each other need a `decrease…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     omega_fact_arguments::several_arguments_combine
  | … buffered log follows after targets finish
```

### `crates/elab/tests/pos_binder_sugar.rs`

```
[done  205/351] crates/elab/tests/pos_binder_sugar.rs: FAIL (exit=101, 1 failed) (0.14s, 0.1 CPU-s)
  | test pos_binder_sugar::a_field_declares_a_rule_about_its_projection ... FAILED <0.001s>
  | failures:
  | ---- pos_binder_sugar::a_field_declares_a_rule_about_its_projection stdout ----
  | thread 'pos_binder_sugar::a_field_declares_a_rule_about_its_projection' (25738) panicked at crates/elab/tests/families/../pos_binder_sugar.rs:47:9:
  | expected success, got: 4:1: cyclic dependency between declarations: `Frac` -> `den` -> `Frac` (recursive functions that call each other need a `decreases` meas…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     pos_binder_sugar::a_field_declares_a_rule_about_its_projection
  | … buffered log follows after targets finish
```

### `crates/elab/tests/recursion_meaning.rs`

```
[done  215/351] crates/elab/tests/recursion_meaning.rs: FAIL (exit=101, 1 failed) (0.14s, 0.1 CPU-s)
  | test recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure ... FAILED <0.002s>
  | failures:
  | ---- recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure stdout ----
  | thread 'recursion_meaning::every_way_of_reading_a_varied_value_is_compiled_by_measure' (25961) panicked at crates/elab/tests/families/../recursion_meaning.rs:7…
  | expected this to check, got: cyclic dependency between declarations: `plus` -> `a` -> `plus` (recursive functions that call each other need a `decreases` measu…
  | fn a(n: Nat, x: Nat) -> Nat { let y = plus(x, 1); match n { Zero => x, Succ(k) => a(k, y) } }
  |         theorem a_2(): a(2, 0) = 2 { refl }
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_generate.rs`

```
[done  233/351] crates/elab/tests/tactic_generate.rs: FAIL (exit=101, 2 failed) (0.12s, 0.1 CPU-s)
  | test tactic_generate::forged_parameters_are_refused ... FAILED <0.075s>
  | test tactic_generate::names_are_checked ... FAILED <0.002s>
  | failures:
  | ---- tactic_generate::forged_parameters_are_refused stdout ----
  | thread 'tactic_generate::forged_parameters_are_refused' (26394) panicked at crates/elab/tests/families/../tactic_generate.rs:91:5:
  | cyclic dependency between declarations: `forged` -> `generate forged(…)` -> `forged` (recursive functions that call each other need a `decreases` measure or mu…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | ---- tactic_generate::names_are_checked stdout ----
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_host.rs`

```
[done  242/351] crates/elab/tests/tactic_host.rs: FAIL (exit=101, 2 failed) (2.23s, 2.3 CPU-s)
  | test tactic_host::a_forward_tactic_can_infer_its_own_result ... FAILED <0.140s>
  | test tactic_host::view_dispatches_on_the_goal ... FAILED <0.004s>
  | failures:
  | ---- tactic_host::a_forward_tactic_can_infer_its_own_result stdout ----
  | thread 'tactic_host::a_forward_tactic_can_infer_its_own_result' (26428) panicked at crates/elab/tests/families/../tactic_host.rs:197:5:
  | cyclic dependency between declarations: `unfinished` -> `t` -> `unfinished` (recursive functions that call each other need a `decreases` measure or mutual stru…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | ---- tactic_host::view_dispatches_on_the_goal stdout ----
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_snapshot.rs`

```
[done  236/351] crates/elab/tests/tactic_snapshot.rs: FAIL (exit=101, 1 failed) (0.18s, 0.1 CPU-s)
  | test tactic_snapshot::generators_have_no_snapshot ... FAILED <0.003s>
  | failures:
  | ---- tactic_snapshot::generators_have_no_snapshot stdout ----
  | thread 'tactic_snapshot::generators_have_no_snapshot' (26494) panicked at crates/elab/tests/families/../tactic_snapshot.rs:307:5:
  | cyclic dependency between declarations: `snap_gen` -> `generate snap_gen(…)` -> `snap_gen` (recursive functions that call each other need a `decreases` measure…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     tactic_snapshot::generators_have_no_snapshot
  | … buffered log follows after targets finish
```

### `crates/elab/tests/tactic_splits.rs`

```
[done  238/351] crates/elab/tests/tactic_splits.rs: FAIL (exit=101, 1 failed) (0.19s, 0.2 CPU-s)
  | test tactic_splits::constructor_splits_independent_fields ... FAILED <0.026s>
  | failures:
  | ---- tactic_splits::constructor_splits_independent_fields stdout ----
  | thread 'tactic_splits::constructor_splits_independent_fields' (26653) panicked at crates/elab/tests/families/../tactic_splits.rs:94:5:
  | cyclic dependency between declarations: `fields` -> `t` -> `fields` (recursive functions that call each other need a `decreases` measure or mutual structural r…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     tactic_splits::constructor_splits_independent_fields
  | … buffered log follows after targets finish
```

### `crates/elab/tests/warnings.rs`

```
[done  263/351] crates/elab/tests/warnings.rs: FAIL (exit=101, 1 failed) (0.71s, 0.6 CPU-s)
  | test warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation ... FAILED <0.003s>
  | failures:
  | ---- warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation stdout ----
  | thread 'warnings::operator_fallback_warns_only_after_a_known_carrier_misses_designation' (27175) panicked at crates/elab/tests/families/../warnings.rs:389:5:
  | assertion `left == right` failed: []
  |   left: 0
  |  right: 1
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
```
