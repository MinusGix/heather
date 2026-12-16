---
title: Master red 2026-12-16 — 21 targets fail, 4 killed at the suite ceiling, sentinel crashed before its report
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-16
updated: 2026-12-16
---

Nightly sentinel on master `e88963952` (Merge branch 'master' into data-structures/next), `scripts/sentinel run` on a fresh cloud box.

Suite line (`target/sentinel/suite.log`): `== suite: INCOMPLETE (4476 passed before death, 42 failed) ==`
(`runner wall time: compile 0s + tests 1806s = 2228s total`). Last green run on record: `6ccb4eecf4a3` (2026-12-08, `== suite: 4400 passed, 0 failed, 5 ignored ==`).

## The sentinel did not write a report

`scripts/sentinel run` exited 1 from an uncaught exception after the suite finished, before writing `target/sentinel/report.md` and before bisecting:

```
  File "/home/user/heather/scripts/sentinel", line 389, in run
    cpu = target_cpu()
  File "/home/user/heather/scripts/sentinel", line 151, in target_cpu
    return {r[2]: float(r[3]) for r in rows if r[0] == newest}
ValueError: could not convert string to float: ''
```

The rows of `target/test-target-timings-full.tsv` for the four targets killed at the suite ceiling have an empty fourth column, e.g. `2026-12-16T09:18:12.150Z	1800.009	crates/cli/tests/library.rs		312.7`.

So there is no report to quote. Everything below is read from `target/sentinel/suite.log`, and the bisect was run by hand through the script's own helpers (`failing_targets`, `target_args`, `run_suite`), one target per `scripts/test` call as `bisect()` does, sharing probes between targets.

## Failing targets

21 targets `FAIL` (what `failing_targets()` returns):

| target | first line of the failure |
|---|---|
| `crates/cli/tests/probe.rs` (2 tests) | ``assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))``; the child's stderr: `import cycle: ordered_field -> linarith -> ordered_field` |
| `crates/core-kernel/tests/bytes_level_sweep.rs` (1) | `load bytes_level_whole + bytes_level_arena + bytes_level_replay closure: "import cycle: ordered_field -> linarith -> ordered_field"` |
| `crates/core-kernel/tests/c0_sweep.rs` (2) | `load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"` |
| `crates/core-kernel/tests/k0_5_sweep.rs` (1) | `load k0_5_elf closure: "import cycle: ordered_field -> linarith -> ordered_field"` |
| `crates/core-kernel/tests/k0_alg_sweep.rs` (1) | `load k0_scope + k0_domain_eval closure: "import cycle: ordered_field -> linarith -> ordered_field"` |
| `crates/core-kernel/tests/library_sweep.rs` (5) | `load modules: "import cycle: ordered_field -> linarith -> ordered_field"` |
| `crates/elab/tests/function_ir_compile.rs` (3), `function_ir_lower_calls.rs` (1), `function_ir_lower_loops.rs` (3), `function_ir_lower_structured.rs` (1), `linux_wp.rs` (1), `linux_wp_call.rs` (3), `linux_wp_count.rs` (3), `x86_64_byte_memory.rs` (2), `x86_64_stack_runs.rs` (1) | `x86_64_stack_runs did not check:` (in `function_ir_lower_calls`: ``25:8: unknown module `memory`: it is not in this run's import closure``) |
| `crates/elab/tests/function_ir_eval.rs` (3), `native_cat_spec.rs` (3), `native_source.rs` (3) | `function_ir_eval did not check:` |
| `crates/elab/tests/function_ir_lower.rs` (1) | `bitvec_count did not check:` |
| `crates/elab/tests/indexed_route_2b_gen.rs` (1) | ``19:10: cyclic dependency between declarations: `count` -> `a` -> `count` (recursive functions that call each other need a `decreases` measure or mutual structural recursion)`` |
| `crates/elab/tests/lib_std_ordered_field.rs` (1) | ``no_le_decider: expected an error saying `unbound name `le_dec``, got: 3:73: no instance for `Cmp<A>` `` |

4 targets `TERMINATED (signal=SIGTERM)` when the runner hit its ceiling, with 24 targets never started:

```
[suite timeout: exceeded 1800s wall-clock ceiling; 342/370 done, 24 unstarted, killing 4 active: crates/cli/tests/library.rs, crates/cli/tests/check.rs, crates/cli/tests/readme.rs, crates/cli/tests/showcase.rs]
```

These four are not in `failing_targets()` (its pattern matches `PASS|FAIL|INCOMPLETE`, not `TERMINATED`) and were not bisected; whether they fail or only ran out of wall time is not known from this run.

## Bisect

Over the 260 first-parent commits `6ccb4eecf4a3..e88963952`. No blamed commit has a PR number in its subject.

- `c66b5a2a2 Merge branch 'master' into data-structures/next` (parents `4c968daa6`, `2517e0751`): 19 targets. `probe.rs`, `c0_sweep.rs`, `k0_5_sweep.rs`, `library_sweep.rs`, and the 13 elab targets other than the two below pass at its first parent `4c968daa6` and fail at it. `bytes_level_sweep.rs` and `k0_alg_sweep.rs` do not exist before it (`error: no test target named … in heather-core-kernel` at `4c968daa6` and at every earlier probe) and fail at it.
- `471d6cd64 Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank`: `crates/elab/tests/indexed_route_2b_gen.rs` (passes at `8655ba653`, fails at `471d6cd64` with the same `cyclic dependency` message as at head).
- `1f8f5fece tests: load the implicit common prelude in embedded module closures`: `crates/elab/tests/lib_std_ordered_field.rs` (passes at `80b08447b`, fails at `1f8f5fece` with the same `no_le_decider` message as at head).

Two things about the range, both from the probe logs (`target/sentinel/bisect*.log`):

- At `5a21db56e` through `66c01eec9` (5 commits) `scripts/test` itself stops in `scripts/lib-closures` before any target runs: `library modules nothing imports and no test names: ['lib/std/text/regex/regex_longest.hthr', …]`. A first pass over the whole range therefore put every target on `5a21db56e`; the blames above are from a second pass over `fff5a0fd3..e88963952`, where `scripts/lib-closures` passes at every commit. `indexed_route_2b_gen.rs` and `lib_std_ordered_field.rs` passed at `35955fec0`, the commit before that window, and at `fff5a0fd3` and `883e37109` respectively after it.
- The probes ran over the image stores the head run left warm, not a cold store.

## One cause or several

Several: the logs show at least three distinct failures with three different first-failing commits — the `import cycle: ordered_field -> linarith -> ordered_field` / `did not check` group arriving with the merge `c66b5a2a2`, the `cyclic dependency` refusal in `indexed_route_2b_gen` from `471d6cd64`, and the `no_le_decider` expectation in `lib_std_ordered_field` from `1f8f5fece` — plus the suite ceiling and the sentinel's own crash, which are separate from all three. Within the `c66b5a2a2` group I have only read the first lines quoted above; whether the `unknown module `memory`` and `import cycle` messages share a cause is not established.

## Failure excerpts

First lines of each target's failure from the buffered section of `target/sentinel/suite.log` (long lines cut at 400 characters).

### `crates/cli/tests/check.rs`

`[done  345/370] crates/cli/tests/check.rs: TERMINATED (signal=SIGTERM) (1612.09s)`

```
     Running crates/cli/tests/check.rs

running 56 tests
test a_cached_run_says_so_and_counts_what_it_trusted has been running for over 60 seconds
test a_corrupt_semantic_module_is_reported_and_rebuilt has been running for over 60 seconds
test a_load_failure_is_a_coded_diagnostic_in_every_format has been running for over 60 seconds
test a_module_in_two_search_directories_is_an_error_not_a_precedence has been running for over 60 seconds
test a_prefix_generator_sees_an_edited_sibling_it_reads has been running for over 60 seconds
test a_root_checks_its_imports_and_reports_only_itself has been running for over 60 seconds
test a_search_directory_exposes_the_modules_below_it has been running for over 60 seconds
test a_short_run_is_one_line_per_diagnostic_and_target has been running for over 60 seconds
test a_stale_cache_is_discarded_out_loud has been running for over 60 seconds
[target exit: code=none, signal=SIGTERM, result-lines=0]
```

### `crates/cli/tests/library.rs`

`[done  343/370] crates/cli/tests/library.rs: TERMINATED (signal=SIGTERM) (1800.01s)`

```
     Running crates/cli/tests/library.rs

running 5 tests
test every_library_module_checks has been running for over 60 seconds
[target exit: code=none, signal=SIGTERM, result-lines=0]
```

### `crates/cli/tests/probe.rs`

`[done  338/370] crates/cli/tests/probe.rs: FAIL (exit=101, 2 failed) (0.05s, 0.0 CPU-s)`

```
---- probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely stdout ----

thread 'probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely' (17938) panicked at crates/cli/tests/probe.rs:95:5:
assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))
stdout:
=== heather probe report ===
files: 0 | theorems: 0 (0 probed, >= 4 lines, depth <= 1) | probes: 0
ladder: refl | caps: 2000ms / 5000 reqs | time: 18.3ms (deps -0.0ms)
memory: start 16.4 MiB | end 21.7 MiB | peak 21.7 MiB

--- Compression Wins (fast): 0 wins, 0 lines saveable ---
  (none)

--- Clustered Failures (ranked by manual lines blocked): 0 clusters, 0 targets, 0 lines blocked ---
  breakdown: 0 perf bug(s), 0 solver/tactic gap(s), 0 counterexample(s)
  (none)

stderr:
note: `heather probe` is now `heather dev probe`; the old name keeps working
error: /tmp/heather-probe-test-17936/sample.hthr: import cycle: ordered_field -> linarith -> ordered_field

  left: Some(1)
 right: Some(0)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems stdout ----

thread 'probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems' (17937) panicked at crates/cli/tests/probe.rs:271:5:
assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))
stdout:
```

### `crates/cli/tests/readme.rs`

`[done  344/370] crates/cli/tests/readme.rs: TERMINATED (signal=SIGTERM) (296.21s)`

```
     Running crates/cli/tests/readme.rs

running 3 tests
test readme_examples_check has been running for over 60 seconds
[target exit: code=none, signal=SIGTERM, result-lines=0]
```

### `crates/cli/tests/showcase.rs`

`[done  346/370] crates/cli/tests/showcase.rs: TERMINATED (signal=SIGTERM) (280.15s)`

```
     Running crates/cli/tests/showcase.rs

running 34 tests
test cli_check_calc has been running for over 60 seconds
test cli_check_calc_parser has been running for over 60 seconds
[target exit: code=none, signal=SIGTERM, result-lines=0]
```

### `crates/core-kernel/tests/bytes_level_sweep.rs`

`[done  3/370] crates/core-kernel/tests/bytes_level_sweep.rs: FAIL (exit=101, 1 failed) (0.07s, 0.0 CPU-s)`

```
---- k0_verifies_bytes_level_compiler_and_optimizer_strictly stdout ----

thread 'k0_verifies_bytes_level_compiler_and_optimizer_strictly' (17182) panicked at crates/core-kernel/tests/bytes_level_sweep.rs:41:6:
load bytes_level_whole + bytes_level_arena + bytes_level_replay closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_bytes_level_compiler_and_optimizer_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/core-kernel/tests/c0_sweep.rs`

`[done  4/370] crates/core-kernel/tests/c0_sweep.rs: FAIL (exit=101, 2 failed) (0.08s, 0.0 CPU-s)`

```
---- k0_verifies_c0_ir_structured_compiler_strictly stdout ----

thread 'k0_verifies_c0_ir_structured_compiler_strictly' (17185) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- k0_verifies_rung1_c0_and_k05_dag_strictly stdout ----

thread 'k0_verifies_rung1_c0_and_k05_dag_strictly' (17186) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"


failures:
    k0_verifies_c0_ir_structured_compiler_strictly
    k0_verifies_rung1_c0_and_k05_dag_strictly

test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/core-kernel/tests/k0_5_sweep.rs`

`[done  7/370] crates/core-kernel/tests/k0_5_sweep.rs: FAIL (exit=101, 1 failed) (0.07s, 0.0 CPU-s)`

```
---- k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly stdout ----

thread 'k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly' (17240) panicked at crates/core-kernel/tests/k0_5_sweep.rs:29:10:
load k0_5_elf closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/core-kernel/tests/k0_alg_sweep.rs`

`[done  8/370] crates/core-kernel/tests/k0_alg_sweep.rs: FAIL (exit=101, 1 failed) (0.06s, 0.0 CPU-s)`

```
---- k0_verifies_domain_model_and_scope_strictly stdout ----

thread 'k0_verifies_domain_model_and_scope_strictly' (17261) panicked at crates/core-kernel/tests/k0_alg_sweep.rs:38:10:
load k0_scope + k0_domain_eval closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_domain_model_and_scope_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/core-kernel/tests/library_sweep.rs`

`[done  26/370] crates/core-kernel/tests/library_sweep.rs: FAIL (exit=101, 5 failed) (3.94s, 4.9 CPU-s)`

```
---- k0_checks_itree_w_types_pruned stdout ----

thread 'k0_checks_itree_w_types_pruned' (17266) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- k0_checks_kernel_model_pruned stdout ----

thread 'k0_checks_kernel_model_pruned' (17267) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_utf8_pruned stdout ----

thread 'k0_checks_utf8_pruned' (17635) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_world_squash_pruned stdout ----

thread 'k0_checks_world_squash_pruned' (17646) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_x86_64_asm_runs_pruned stdout ----

thread 'k0_checks_x86_64_asm_runs_pruned' (17652) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"


failures:
    k0_checks_itree_w_types_pruned
    k0_checks_kernel_model_pruned
```

### `crates/elab/tests/function_ir_compile.rs`

`[done  56/370] crates/elab/tests/function_ir_compile.rs: FAIL (exit=101, 3 failed) (7.85s, 5.5 CPU-s)`

```
---- function_ir_compile::a_wrong_source_is_refused stdout ----

thread 'function_ir_compile::a_wrong_source_is_refused' (22553) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- function_ir_compile::a_rotation_needs_its_staging_move stdout ----

thread 'function_ir_compile::a_rotation_needs_its_staging_move' (22552) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure

---- function_ir_compile::compiled_programs_check stdout ----

thread 'function_ir_compile::compiled_programs_check' (23936) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure


failures:
    function_ir_compile::a_rotation_needs_its_staging_move
    function_ir_compile::a_wrong_source_is_refused
    function_ir_compile::compiled_programs_check

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 7.83s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/function_ir_eval.rs`

`[done  57/370] crates/elab/tests/function_ir_eval.rs: FAIL (exit=101, 3 failed) (7.83s, 5.3 CPU-s)`

```
---- function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples stdout ----

thread 'function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples' (22747) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- function_ir_eval::a_wrong_result_is_refused stdout ----

thread 'function_ir_eval::a_wrong_result_is_refused' (22746) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure

---- function_ir_eval::the_theorem_does_not_instantiate_at_the_wrong_arity stdout ----

thread 'function_ir_eval::the_theorem_does_not_instantiate_at_the_wrong_arity' (24192) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure


failures:
    function_ir_eval::a_wrong_result_is_refused
    function_ir_eval::function_ir_eval_checks_and_evaluates_the_examples
    function_ir_eval::the_theorem_does_not_instantiate_at_the_wrong_arity

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 7.80s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/function_ir_lower.rs`

`[done  58/370] crates/elab/tests/function_ir_lower.rs: FAIL (exit=101, 1 failed) (0.25s, 0.2 CPU-s)`

```
---- function_ir_lower::verified_lowering_checks_and_lowers_the_examples stdout ----

thread 'function_ir_lower::verified_lowering_checks_and_lowers_the_examples' (27829) panicked at crates/elab/tests/families/../support/mod.rs:315:9:
bitvec_count did not check:
100:56: `omega` requires its certificate library; add `import omega;`

116:56: `omega` requires its certificate library; add `import omega;`

134:13: `omega` requires its certificate library; add `import omega;`

142:33: `omega` requires its certificate library; add `import omega;`

146:5: `BitVec::count_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name

150:5: `BitVec::count_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name

154:5: `BitVec::count_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name

188:70: `omega` requires its certificate library; add `import omega;`

207:44: `omega` requires its certificate library; add `import omega;`

221:14: `BitVec::bit_length_le` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here with a member by that name

230:44: `omega` requires its certificate library; add `import omega;`

256:97: `omega` requires its certificate library; add `import omega;`

365:8: `omega` requires its certificate library; add `import omega;`
```

### `crates/elab/tests/function_ir_lower_calls.rs`

`[done  55/370] crates/elab/tests/function_ir_lower_calls.rs: FAIL (exit=101, 1 failed) (2.49s, 1.8 CPU-s)`

```
---- function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples stdout ----

thread 'function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples' (23980) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 2.47s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/function_ir_lower_loops.rs`

`[done  89/370] crates/elab/tests/function_ir_lower_loops.rs: FAIL (exit=101, 3 failed) (8.18s, 5.4 CPU-s)`

```
---- function_ir_lower_loops::a_back_edge_to_the_wrong_label_is_refused stdout ----

thread 'function_ir_lower_loops::a_back_edge_to_the_wrong_label_is_refused' (25820) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early stdout ----

thread 'function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early' (25821) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure

---- function_ir_lower_loops::verified_loop_lowering_checks_and_lowers_the_examples stdout ----

thread 'function_ir_lower_loops::verified_loop_lowering_checks_and_lowers_the_examples' (27437) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure


failures:
    function_ir_lower_loops::a_back_edge_to_the_wrong_label_is_refused
    function_ir_lower_loops::a_fold_is_not_claimed_to_leave_early
    function_ir_lower_loops::verified_loop_lowering_checks_and_lowers_the_examples

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 8.15s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/function_ir_lower_structured.rs`

`[done  61/370] crates/elab/tests/function_ir_lower_structured.rs: FAIL (exit=101, 1 failed) (2.55s, 1.7 CPU-s)`

```
---- function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples stdout ----

thread 'function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples' (27473) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 2.54s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/indexed_route_2b_gen.rs`

`[done  80/370] crates/elab/tests/indexed_route_2b_gen.rs: FAIL (exit=101, 1 failed) (0.15s, 0.2 CPU-s)`

```
---- indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes stdout ----

thread 'indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes' (30297) panicked at crates/elab/tests/families/../indexed_route_2b_gen.rs:29:45:
19:10: cyclic dependency between declarations: `count` -> `a` -> `count` (recursive functions that call each other need a `decreases` measure or mutual structural recursion)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes

test result: FAILED. 21 passed; 1 failed; 0 ignored; 0 measured; 164 filtered out; finished in 0.13s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/lib_std_ordered_field.rs`

`[done  120/370] crates/elab/tests/lib_std_ordered_field.rs: FAIL (exit=101, 1 failed) (5.39s, 3.8 CPU-s)`

```
---- lib_std_ordered_field::nothing_in_the_interface_decides stdout ----

thread 'lib_std_ordered_field::nothing_in_the_interface_decides' (4215) panicked at crates/elab/tests/families/../support/mod.rs:1109:36:
no_le_decider: expected an error saying `unbound name `le_dec``, got:
3:73: no instance for `Cmp<A>` — the search:
  goal: Cmp<A>
  scope: 9 binder(s) consulted, none of the goal type
  class: Cmp (3 instance(s))
  candidate: algebra::Bool::Cmp
    rejected: built, but not of the goal type
  candidate: algebra::Nat::Cmp
    rejected: built, but not of the goal type
  candidate: int::Int::Cmp
    rejected: built, but not of the goal type
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    lib_std_ordered_field::nothing_in_the_interface_decides

test result: FAILED. 3 passed; 1 failed; 0 ignored; 0 measured; 222 filtered out; finished in 5.37s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/linux_wp.rs`

`[done  130/370] crates/elab/tests/linux_wp.rs: FAIL (exit=101, 1 failed) (3.56s, 1.9 CPU-s)`

```
---- linux_wp::the_io_loop_reads_to_the_end_and_exits stdout ----

thread 'linux_wp::the_io_loop_reads_to_the_end_and_exits' (8601) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    linux_wp::the_io_loop_reads_to_the_end_and_exits

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 3.54s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/linux_wp_call.rs`

`[done  122/370] crates/elab/tests/linux_wp_call.rs: FAIL (exit=101, 3 failed) (9.74s, 6.3 CPU-s)`

```
---- linux_wp_call::an_exit_with_the_wrong_status_is_refused stdout ----

thread 'linux_wp_call::an_exit_with_the_wrong_status_is_refused' (4236) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- linux_wp_call::a_reload_from_the_wrong_slot_is_refused stdout ----

thread 'linux_wp_call::a_reload_from_the_wrong_slot_is_refused' (4235) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure

---- linux_wp_call::the_call_spills_reloads_and_returns stdout ----

thread 'linux_wp_call::the_call_spills_reloads_and_returns' (5905) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure


failures:
    linux_wp_call::a_reload_from_the_wrong_slot_is_refused
    linux_wp_call::an_exit_with_the_wrong_status_is_refused
    linux_wp_call::the_call_spills_reloads_and_returns

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 9.72s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/linux_wp_count.rs`

`[done  123/370] crates/elab/tests/linux_wp_count.rs: FAIL (exit=101, 3 failed) (9.33s, 6.3 CPU-s)`

```
---- linux_wp_count::a_loop_over_the_wrong_slot_is_refused stdout ----

thread 'linux_wp_count::a_loop_over_the_wrong_slot_is_refused' (5388) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- linux_wp_count::an_exit_with_the_wrong_status_is_refused stdout ----

thread 'linux_wp_count::an_exit_with_the_wrong_status_is_refused' (5389) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure

---- linux_wp_count::the_pure_loop_counts_down_and_exits stdout ----

thread 'linux_wp_count::the_pure_loop_counts_down_and_exits' (6534) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure


failures:
    linux_wp_count::a_loop_over_the_wrong_slot_is_refused
    linux_wp_count::an_exit_with_the_wrong_status_is_refused
    linux_wp_count::the_pure_loop_counts_down_and_exits

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 9.31s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/native_cat_spec.rs`

`[done  146/370] crates/elab/tests/native_cat_spec.rs: FAIL (exit=101, 3 failed) (9.71s, 5.3 CPU-s)`

```
---- native_cat_spec::cat_at_an_open_and_a_literal_capacity stdout ----

thread 'native_cat_spec::cat_at_an_open_and_a_literal_capacity' (10532) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- native_cat_spec::a_cat_ignoring_a_failed_write_has_no_proof stdout ----

thread 'native_cat_spec::a_cat_ignoring_a_failed_write_has_no_proof' (10531) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure

---- native_cat_spec::cat_implements_tr_and_the_kit_is_there stdout ----

thread 'native_cat_spec::cat_implements_tr_and_the_kit_is_there' (12118) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure


failures:
    native_cat_spec::a_cat_ignoring_a_failed_write_has_no_proof
    native_cat_spec::cat_at_an_open_and_a_literal_capacity
    native_cat_spec::cat_implements_tr_and_the_kit_is_there

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 9.68s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/native_source.rs`

`[done  152/370] crates/elab/tests/native_source.rs: FAIL (exit=101, 3 failed) (9.49s, 5.3 CPU-s)`

```
---- native_source::a_cat_ignoring_a_failed_write_is_refused stdout ----

thread 'native_source::a_cat_ignoring_a_failed_write_is_refused' (12092) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- native_source::a_run_sending_the_wrong_bytes_is_refused stdout ----

thread 'native_source::a_run_sending_the_wrong_bytes_is_refused' (12093) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure

---- native_source::native_source_checks_and_cat_runs stdout ----

thread 'native_source::native_source_checks_and_cat_runs' (13383) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
function_ir_eval did not check:
34:8: unknown module `set_solve`: it is not in this run's import closure


failures:
    native_source::a_cat_ignoring_a_failed_write_is_refused
    native_source::a_run_sending_the_wrong_bytes_is_refused
    native_source::native_source_checks_and_cat_runs

test result: FAILED. 0 passed; 3 failed; 0 ignored; 0 measured; 52 filtered out; finished in 9.46s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/x86_64_byte_memory.rs`

`[done  240/370] crates/elab/tests/x86_64_byte_memory.rs: FAIL (exit=101, 2 failed) (6.38s, 3.8 CPU-s)`

```
---- x86_64_byte_memory::the_machine_runs_on_the_byte_model stdout ----

thread 'x86_64_byte_memory::the_machine_runs_on_the_byte_model' (21198) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- x86_64_byte_memory::what_the_model_refuses_the_machine_does_not_get stdout ----

thread 'x86_64_byte_memory::what_the_model_refuses_the_machine_does_not_get' (21199) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure


failures:
    x86_64_byte_memory::the_machine_runs_on_the_byte_model
    x86_64_byte_memory::what_the_model_refuses_the_machine_does_not_get

test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 53 filtered out; finished in 6.35s

[target exit: code=101, signal=none, result-lines=1]
```

### `crates/elab/tests/x86_64_stack_runs.rs`

`[done  234/370] crates/elab/tests/x86_64_stack_runs.rs: FAIL (exit=101, 1 failed) (2.51s, 1.7 CPU-s)`

```
---- x86_64_stack_runs::the_stack_runs_compose_a_call stdout ----

thread 'x86_64_stack_runs::the_stack_runs_compose_a_call' (21359) panicked at crates/elab/tests/families/../support/mod.rs:466:21:
x86_64_stack_runs did not check:
25:8: unknown module `memory`: it is not in this run's import closure
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    x86_64_stack_runs::the_stack_runs_compose_a_call

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 2.49s

[target exit: code=101, signal=none, result-lines=1]
```
