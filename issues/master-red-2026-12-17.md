---
title: Master red 2026-12-17 — suite INCOMPLETE, 13 targets fail, 4 terminated; sentinel crashed before its report
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

Nightly sentinel on master `505db5463` (Merge remote-tracking branch 'origin/master').

Suite line: `== suite: INCOMPLETE (4780 passed before death, 22 failed) ==`
(`runner wall time: compile 1s + tests 1806s = 2006s total`; fresh box, exact images).

`scripts/sentinel run` itself exited 1 with a traceback after the suite and
wrote no `target/sentinel/report.md`, so nothing below comes from a report:
the suite line and failures are quoted from `target/sentinel/suite.log`, and
the bisect is the sentinel's own algorithm (`run_suite(target_args(label))`
over the first-parent commits since the last green run) driven from a wrapper
outside the repository.

## The sentinel's own crash

```
  File "/home/user/heather/scripts/sentinel", line 389, in run
    cpu = target_cpu()
  File "/home/user/heather/scripts/sentinel", line 151, in target_cpu
    return {r[2]: float(r[3]) for r in rows if r[0] == newest}
ValueError: could not convert string to float: ''
```

The rows of `target/test-target-timings-full.tsv` with an empty fourth column
are the four targets the runner terminated:

```
2026-12-17T09:16:36.133Z	346.440	crates/cli/tests/native_branches.rs		661.3
2026-12-17T09:16:36.133Z	346.437	crates/cli/tests/native_cat.rs		476.0
2026-12-17T09:16:36.133Z	346.434	crates/cli/tests/native_dropin.rs		1727.6
2026-12-17T09:16:36.133Z	196.476	crates/cli/tests/native_linked.rs		1209.3
```

Also note `DONE` in `scripts/sentinel` matches `PASS|FAIL|INCOMPLETE` only, so
its `failing_targets` would not have listed the `TERMINATED` targets.

## Runner events in the log

```
[suite daemon exited unexpectedly: code=none, signal=SIGABRT]
[suite timeout: exceeded 1800s wall-clock ceiling; 356/370 done, 10 unstarted, killing 4 active: crates/cli/tests/native_branches.rs, crates/cli/tests/native_cat.rs, crates/cli/tests/native_dropin.rs, crates/cli/tests/native_linked.rs]
== processes past 60% of their own CPU rail (each process has its own; sampled every 2 s) ==
   301.9 CPU-s 101% of 300 s  crates/cli/tests/library.rs: heather check --cache --cache-dir /home/user/heather/target/cli-check-images
   294.0 CPU-s  98% of 300 s  crates/cli/tests/library.rs: heather check --cache --cache-dir /home/user/heather/target/cli-check-images
   283.3 CPU-s  94% of 300 s  crates/cli/tests/readme.rs: heather check --cache --cache-dir /home/user/heather/target/cli-check-images
memory summary: peak concurrent RSS 10.66 GiB (suite daemon peak 9.85 GiB), min host available 3.51 GiB
```

Inside `crates/cli/tests/library.rs` the log has `== lib/_tests/native (signal: 9 (SIGKILL))`
and `== lib/_tests/std/tactic (signal: 9 (SIGKILL))`, and
`(exit status: 1)` for `lib/std/data`, `lib/_tests/std/core`, `lib/_tests/lang`,
`lib/_tests/std/data`.

## Failing targets

FAIL (13):

- `crates/core-kernel/tests/bytes_level_sweep.rs` (1 failed)
- `crates/core-kernel/tests/c0_sweep.rs` (2 failed)
- `crates/core-kernel/tests/k0_5_sweep.rs` (1 failed)
- `crates/core-kernel/tests/k0_alg_sweep.rs` (1 failed)
- `crates/core-kernel/tests/library_sweep.rs` (5 failed)
- `crates/elab/tests/indexed_route_2b_gen.rs` (1 failed)
- `crates/elab/tests/lib_std_ordered_field.rs` (1 failed)
- `crates/cli/tests/perf_obj.rs` (1 failed)
- `crates/cli/tests/probe.rs` (2 failed)
- `crates/cli/tests/web_bundle.rs` (1 failed)
- `crates/cli/tests/readme.rs` (1 failed)
- `crates/cli/tests/library.rs` (1 failed)
- `crates/cli/tests/native_lift_obj.rs` (4 failed)

TERMINATED by the suite's 1800 s wall-clock ceiling (4): `crates/cli/tests/native_dropin.rs`,
`crates/cli/tests/native_branches.rs`, `crates/cli/tests/native_linked.rs`,
`crates/cli/tests/native_cat.rs`. 10 targets never started.

## Bisect

Last green run: `6ccb4eecf4a3` (2026-12-08, `== suite: 4400 passed, 0 failed, 5 ignored ==`);
495 first-parent commits to head. The bisect was stopped by the background
time limit after six targets and part of a seventh.

| target | first failing first-parent commit |
|---|---|
| `crates/core-kernel/tests/c0_sweep.rs` | `c66b5a2a2` Merge branch 'master' into data-structures/next |
| `crates/core-kernel/tests/k0_5_sweep.rs` | `c66b5a2a2` Merge branch 'master' into data-structures/next |
| `crates/core-kernel/tests/library_sweep.rs` | `c66b5a2a2` Merge branch 'master' into data-structures/next |
| `crates/elab/tests/indexed_route_2b_gen.rs` | `471d6cd64` Stage 1b: in-file demand driver, non-adjacent mutual groups, topological rank |
| `crates/elab/tests/lib_std_ordered_field.rs` | unfinished: passes at `f6e1eda23`, fails at `86f6a723f` |
| `crates/core-kernel/tests/bytes_level_sweep.rs` | not valid (see below) |
| `crates/core-kernel/tests/k0_alg_sweep.rs` | not valid (see below) |

Neither blamed subject carries a PR number (of the 495 first-parent subjects
only `8242d5497 Merge pull request #975` names a pull request). The commit
before `c66b5a2a2` on the first-parent line is `4c968daa6`, where all three
targets pass.

`bytes_level_sweep` and `k0_alg_sweep` failed at every probe down to the
first commit after the last green run (`93a605478`), but that is because the
targets do not exist there: at `6ccb4eecf` itself, `scripts/test -p
heather-core-kernel --test bytes_level_sweep` ends with `error: no test
target named `bytes_level_sweep` in `heather-core-kernel` package`. Their
failure message at head is the same `import cycle` as the three sweeps that
bisect to `c66b5a2a2`.

Not bisected: `crates/cli/tests/probe.rs`, `perf_obj.rs`, `web_bundle.rs`,
`native_lift_obj.rs`, `readme.rs`, `library.rs`, and the four terminated
targets.

## Assessment

Several causes: failing tests in six targets
(`bytes_level_sweep`, `c0_sweep`, `k0_5_sweep`, `k0_alg_sweep`,
`library_sweep`, `web_bundle`) quote the same `import cycle: ordered_field ->
linarith -> ordered_field`, while `indexed_route_2b_gen` (`cyclic dependency
between declarations`), `lib_std_ordered_field` (`no instance for `Cmp<A>``
where `unbound name `le_dec`` was expected), `perf_obj` (a missing `push qword
ptr [rsp + 0x8]` in a heatmap), `readme` (``List::newlines::ext` is not in
scope`), `native_lift_obj` (`elab/type-mismatch`, `conv/mismatch`) and
`library.rs` (many distinct errors, plus two folders killed by SIGKILL) each
show a different message, and the four `native_*` terminations are the
suite's wall-clock ceiling; I have not read further than these log lines.

## Failures from `target/sentinel/suite.log`

Each target's `[done …` block, then (where the buffered log has it) the first
30 lines from its first failing test. Long lines are cut at 400 characters.

### `crates/core-kernel/tests/bytes_level_sweep.rs`

````
[done  4/370] crates/core-kernel/tests/bytes_level_sweep.rs: FAIL (exit=101, 1 failed) (0.06s, 0.0 CPU-s)
  | test k0_verifies_bytes_level_compiler_and_optimizer_strictly ... FAILED <0.033s>
  | failures:
  | ---- k0_verifies_bytes_level_compiler_and_optimizer_strictly stdout ----
  | thread 'k0_verifies_bytes_level_compiler_and_optimizer_strictly' (11887) panicked at crates/core-kernel/tests/bytes_level_sweep.rs:41:6:
  | load bytes_level_whole + bytes_level_arena + bytes_level_replay closure: "import cycle: ordered_field -> linarith -> ordered_field"
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     k0_verifies_bytes_level_compiler_and_optimizer_strictly
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- k0_verifies_bytes_level_compiler_and_optimizer_strictly stdout ----

thread 'k0_verifies_bytes_level_compiler_and_optimizer_strictly' (11887) panicked at crates/core-kernel/tests/bytes_level_sweep.rs:41:6:
load bytes_level_whole + bytes_level_arena + bytes_level_replay closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_bytes_level_compiler_and_optimizer_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/core-kernel/tests/c0_sweep.rs

running 2 tests
test k0_verifies_c0_ir_structured_compiler_strictly ... FAILED <0.028s>
test k0_verifies_rung1_c0_and_k05_dag_strictly ... FAILED <0.041s>

failures:

---- k0_verifies_c0_ir_structured_compiler_strictly stdout ----

thread 'k0_verifies_c0_ir_structured_compiler_strictly' (11925) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- k0_verifies_rung1_c0_and_k05_dag_strictly stdout ----

````

### `crates/core-kernel/tests/c0_sweep.rs`

````
[done  6/370] crates/core-kernel/tests/c0_sweep.rs: FAIL (exit=101, 2 failed) (0.06s, 0.0 CPU-s)
  | test k0_verifies_c0_ir_structured_compiler_strictly ... FAILED <0.028s>
  | test k0_verifies_rung1_c0_and_k05_dag_strictly ... FAILED <0.041s>
  | failures:
  | ---- k0_verifies_c0_ir_structured_compiler_strictly stdout ----
  | thread 'k0_verifies_c0_ir_structured_compiler_strictly' (11925) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
  | load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | ---- k0_verifies_rung1_c0_and_k05_dag_strictly stdout ----
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- k0_verifies_c0_ir_structured_compiler_strictly stdout ----

thread 'k0_verifies_c0_ir_structured_compiler_strictly' (11925) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- k0_verifies_rung1_c0_and_k05_dag_strictly stdout ----

thread 'k0_verifies_rung1_c0_and_k05_dag_strictly' (11926) panicked at crates/core-kernel/tests/c0_sweep.rs:37:6:
load C0 module: "import cycle: ordered_field -> linarith -> ordered_field"


failures:
    k0_verifies_c0_ir_structured_compiler_strictly
    k0_verifies_rung1_c0_and_k05_dag_strictly

test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/core-kernel/tests/core_tests.rs

running 18 tests

test result: ok. 18 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s


     Running crates/core-kernel/tests/k0_5_sweep.rs

running 1 test
````

### `crates/core-kernel/tests/k0_5_sweep.rs`

````
[done  7/370] crates/core-kernel/tests/k0_5_sweep.rs: FAIL (exit=101, 1 failed) (0.06s, 0.0 CPU-s)
  | test k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly ... FAILED <0.031s>
  | failures:
  | ---- k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly stdout ----
  | thread 'k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly' (11952) panicked at crates/core-kernel/tests/k0_5_sweep.rs:29:10:
  | load k0_5_elf closure: "import cycle: ordered_field -> linarith -> ordered_field"
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly stdout ----

thread 'k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly' (11952) panicked at crates/core-kernel/tests/k0_5_sweep.rs:29:10:
load k0_5_elf closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_rung2b_c0_func_arena_core_conv_check_elf_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.03s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/core-kernel/tests/k0_alg_sweep.rs

running 1 test
test k0_verifies_domain_model_and_scope_strictly ... FAILED <0.049s>

failures:

---- k0_verifies_domain_model_and_scope_strictly stdout ----

thread 'k0_verifies_domain_model_and_scope_strictly' (11967) panicked at crates/core-kernel/tests/k0_alg_sweep.rs:38:10:
load k0_scope + k0_domain_eval closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_domain_model_and_scope_strictly
````

### `crates/core-kernel/tests/k0_alg_sweep.rs`

````
[done  8/370] crates/core-kernel/tests/k0_alg_sweep.rs: FAIL (exit=101, 1 failed) (0.09s, 0.0 CPU-s)
  | test k0_verifies_domain_model_and_scope_strictly ... FAILED <0.049s>
  | failures:
  | ---- k0_verifies_domain_model_and_scope_strictly stdout ----
  | thread 'k0_verifies_domain_model_and_scope_strictly' (11967) panicked at crates/core-kernel/tests/k0_alg_sweep.rs:38:10:
  | load k0_scope + k0_domain_eval closure: "import cycle: ordered_field -> linarith -> ordered_field"
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     k0_verifies_domain_model_and_scope_strictly
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- k0_verifies_domain_model_and_scope_strictly stdout ----

thread 'k0_verifies_domain_model_and_scope_strictly' (11967) panicked at crates/core-kernel/tests/k0_alg_sweep.rs:38:10:
load k0_scope + k0_domain_eval closure: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    k0_verifies_domain_model_and_scope_strictly

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/core-kernel/tests/library_sweep.rs

running 7 tests
test k0_checks_itree_w_types_pruned ... FAILED <0.041s>
test k0_checks_kernel_model_pruned ... FAILED <0.043s>
test k0_checks_utf8_pruned ... FAILED <0.129s>
test k0_checks_world_squash_pruned ... FAILED <0.031s>
test k0_checks_x86_64_asm_runs_pruned ... FAILED <0.024s>

failures:

---- k0_checks_itree_w_types_pruned stdout ----

thread 'k0_checks_itree_w_types_pruned' (11965) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
````

### `crates/core-kernel/tests/library_sweep.rs`

````
[done  26/370] crates/core-kernel/tests/library_sweep.rs: FAIL (exit=101, 5 failed) (5.18s, 5.9 CPU-s)
  | test k0_checks_itree_w_types_pruned ... FAILED <0.041s>
  | test k0_checks_kernel_model_pruned ... FAILED <0.043s>
  | test k0_checks_utf8_pruned ... FAILED <0.129s>
  | test k0_checks_world_squash_pruned ... FAILED <0.031s>
  | test k0_checks_x86_64_asm_runs_pruned ... FAILED <0.024s>
  | failures:
  | ---- k0_checks_itree_w_types_pruned stdout ----
  | thread 'k0_checks_itree_w_types_pruned' (11965) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- k0_checks_itree_w_types_pruned stdout ----

thread 'k0_checks_itree_w_types_pruned' (11965) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- k0_checks_kernel_model_pruned stdout ----

thread 'k0_checks_kernel_model_pruned' (11966) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_utf8_pruned stdout ----

thread 'k0_checks_utf8_pruned' (12246) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_world_squash_pruned stdout ----

thread 'k0_checks_world_squash_pruned' (12249) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"

---- k0_checks_x86_64_asm_runs_pruned stdout ----

thread 'k0_checks_x86_64_asm_runs_pruned' (12250) panicked at crates/core-kernel/tests/library_sweep.rs:47:6:
load modules: "import cycle: ordered_field -> linarith -> ordered_field"


failures:
    k0_checks_itree_w_types_pruned
    k0_checks_kernel_model_pruned
````

### `crates/elab/tests/indexed_route_2b_gen.rs`

````
[done  81/370] crates/elab/tests/indexed_route_2b_gen.rs: FAIL (exit=101, 1 failed) (0.14s, 0.1 CPU-s)
  | test indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes ... FAILED <0.016s>
  | failures:
  | ---- indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes stdout ----
  | thread 'indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes' (26239) panicked at crates/elab/tests/families/../indexed_route…
  | 19:10: cyclic dependency between declarations: `count` -> `a` -> `count` (recursive functions that call each other need a `decreases` measure or mutual structu…
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | failures:
  |     indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes stdout ----

thread 'indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes' (26239) panicked at crates/elab/tests/families/../indexed_route_2b_gen.rs:29:45:
19:10: cyclic dependency between declarations: `count` -> `a` -> `count` (recursive functions that call each other need a `decreases` measure or mutual structural recursion)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    indexed_route_2b_gen::an_undetermined_instantiation_is_rejected_and_names_both_escapes

test result: FAILED. 21 passed; 1 failed; 0 ignored; 0 measured; 164 filtered out; finished in 0.12s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/elab/tests/indexed_route1.rs

running 12 tests

test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 174 filtered out; finished in 0.01s


     Running crates/elab/tests/inductive_tier0.rs

running 31 tests

test result: ok. 31 passed; 0 failed; 0 ignored; 0 measured; 54 filtered out; finished in 0.16s


     Running crates/elab/tests/inductive_tier1.rs

````

### `crates/elab/tests/lib_std_ordered_field.rs`

````
[done  118/370] crates/elab/tests/lib_std_ordered_field.rs: FAIL (exit=101, 1 failed) (1.66s, 1.1 CPU-s)
  | test lib_std_ordered_field::nothing_in_the_interface_decides ... FAILED <0.032s>
  | failures:
  | ---- lib_std_ordered_field::nothing_in_the_interface_decides stdout ----
  | thread 'lib_std_ordered_field::nothing_in_the_interface_decides' (31225) panicked at crates/elab/tests/families/../support/mod.rs:1109:36:
  | no_le_decider: expected an error saying `unbound name `le_dec``, got:
  | 3:73: no instance for `Cmp<A>` — the search:
  |   goal: Cmp<A>
  |   scope: 9 binder(s) consulted, none of the goal type
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- lib_std_ordered_field::nothing_in_the_interface_decides stdout ----

thread 'lib_std_ordered_field::nothing_in_the_interface_decides' (31225) panicked at crates/elab/tests/families/../support/mod.rs:1109:36:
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

test result: FAILED. 3 passed; 1 failed; 0 ignored; 0 measured; 222 filtered out; finished in 1.65s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/elab/tests/lib_std_rat.rs

running 9 tests

test result: ok. 9 passed; 0 failed; 0 ignored; 0 measured; 217 filtered out; finished in 1.39s

````

### `crates/cli/tests/perf_obj.rs`

````
[done  336/370] crates/cli/tests/perf_obj.rs: FAIL (exit=101, 1 failed) (0.82s, 0.7 CPU-s)
  | test perf_obj_decodes_swiss_flat_insert_and_prefetcht0 ... FAILED <0.068s>
  | failures:
  | ---- perf_obj_decodes_swiss_flat_insert_and_prefetcht0 stdout ----
  | thread 'perf_obj_decodes_swiss_flat_insert_and_prefetcht0' (30721) panicked at crates/cli/tests/perf_obj.rs:245:5:
  | expected `push qword ptr [rsp + 0x8]` in heatmap:
  | heatmap: swiss_flat_insert.o::swiss_flat_insert  [profile=zen3, misp=50%]
  |   summary: 286 insns, 290 uops, 1094 B (35 fetch win, cov: full (1094 B)) │ crit=38 cyc, thr=48.34 cyc, pred=48.34 cyc (issue-width), exp@50%=197.84 cyc │ 46 s…
  |   loop #0: [0x2e9..=0x3a8] BBs [35, 36, 37, 38, 39, 40, 41, 42, 43, 44] │ 52 insns, 52 uops, 196 B, 6 inner-jcc │ per-iter crit=15 thr=8.67 base=15.00 (latency…
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- perf_obj_decodes_swiss_flat_insert_and_prefetcht0 stdout ----

thread 'perf_obj_decodes_swiss_flat_insert_and_prefetcht0' (30721) panicked at crates/cli/tests/perf_obj.rs:245:5:
expected `push qword ptr [rsp + 0x8]` in heatmap:
heatmap: swiss_flat_insert.o::swiss_flat_insert  [profile=zen3, misp=50%]
  summary: 286 insns, 290 uops, 1094 B (35 fetch win, cov: full (1094 B)) │ crit=38 cyc, thr=48.34 cyc, pred=48.34 cyc (issue-width), exp@50%=197.84 cyc │ 46 spills, 23 jcc, 2 loops
  loop #0: [0x2e9..=0x3a8] BBs [35, 36, 37, 38, 39, 40, 41, 42, 43, 44] │ 52 insns, 52 uops, 196 B, 6 inner-jcc │ per-iter crit=15 thr=8.67 base=15.00 (latency) exp0/25/50=15.00/34.50/54.00
  loop #1: [0x2e9..=0x400] BBs [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] │ 80 insns, 80 uops, 284 B, 8 inner-jcc │ per-iter crit=26 thr=13.34 base=26.00 (latency) exp0/25/50=26.00/52.00/78.00
  legend:  CRIT=critical path  SPILL=stack spill/push/pop  BR=cond branch  heat=[cool ░░░░░░░░░░ .. hot ██████████]

  offset  bytes              instruction                   lat  uops   misp  flags           heat (cyc)
  ───────────────────────────────────────────────────────────────────────────────────────────────────────────
  ── BB0 [0x0..0x27) ── 9 insns, 9 uops, 39 B · crit=5 thr=2.50 pred=5.00 (latency)
  0x0000  4c 8b 54 24 08     mov r10, [rsp + 0x8]            5     1      -  CRIT SPILL LD   ██░░░░░░░░   5.0
  0x0005  48 83 c4 90        add rsp, -0x70                  1     1      -  ALU             ░░░░░░░░░░   0.6
  0x0009  4c 89 64 24 48     mov [rsp + 0x48], r12           1     1      -  SPILL ST        ░░░░░░░░░░   0.8
  0x000e  4c 89 6c 24 50     mov [rsp + 0x50], r13           1     1      -  SPILL ST        ░░░░░░░░░░   0.8
  0x0013  4c 89 74 24 58     mov [rsp + 0x58], r14           1     1      -  SPILL ST        ░░░░░░░░░░   0.8
  0x0018  4c 89 7c 24 60     mov [rsp + 0x60], r15           1     1      -  SPILL ST        ░░░░░░░░░░   0.8
  0x001d  48 89 5c 24 68     mov [rsp + 0x68], rbx           1     1      -  SPILL ST        ░░░░░░░░░░   0.8
  0x0022  48 85 f6           test rsi, rsi                   1     1      -  ALU             ░░░░░░░░░░   0.6
  0x0025  75 0b              jne +0x0b                       1     1    6.5  BR              ███░░░░░░░   7.3
  ── BB1 [0x27..0x32) ── 2 insns, 2 uops, 11 B · crit=1 thr=0.50 pred=1.00 (latency)
  0x0027  40 b8 03 00 00 00  mov eax, 3                      1     1      -  CRIT ALU        ░░░░░░░░░░   1.0
  0x002d  e9 fc 01 00 00     jmp +0x1fc                      0     1      -  BR              ░░░░░░░░░░   0.5
  ── BB2 [0x32..0xe4) ── 40 insns, 41 uops, 178 B · crit=11 thr=6.84 pred=11.00 (latency)
  0x0032  49 89 f3           mov r11, rsi                    0     1      -                  ░░░░░░░░░░   0.2
  0x0035  49 c1 e3 03        shl r11, 3                      1     1      -  ALU             ░░░░░░░░░░   0.6
  0x0039  48 b8 15 7c 4a 7…  movabs rax, 0x9e3779b97f4a7…    1     1      -  ALU             ░░░░░░░░░░   0.6
  0x0043  4d 89 cc           mov r12, r9                     0     1      -                  ░░░░░░░░░░   0.2
````

### `crates/cli/tests/probe.rs`

````
[done  338/370] crates/cli/tests/probe.rs: FAIL (exit=101, 2 failed) (0.06s, 0.1 CPU-s)
  | test probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely ... FAILED <0.035s>
  | test probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems ... FAILED <0.041s>
  | failures:
  | ---- probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely stdout ----
  | thread 'probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely' (31173) panicked at crates/cli/tests/probe.rs:95:5:
  | assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))
  | stdout:
  | === heather probe report ===
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely stdout ----

thread 'probe_finds_whole_win_subblock_win_skips_fn_and_applies_safely' (31173) panicked at crates/cli/tests/probe.rs:95:5:
assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))
stdout:
=== heather probe report ===
files: 0 | theorems: 0 (0 probed, >= 4 lines, depth <= 1) | probes: 0
ladder: refl | caps: 2000ms / 5000 reqs | time: 21.4ms (deps -0.0ms)
memory: start 16.2 MiB | end 21.5 MiB | peak 21.5 MiB

--- Compression Wins (fast): 0 wins, 0 lines saveable ---
  (none)

--- Clustered Failures (ranked by manual lines blocked): 0 clusters, 0 targets, 0 lines blocked ---
  breakdown: 0 perf bug(s), 0 solver/tactic gap(s), 0 counterexample(s)
  (none)

stderr:
note: `heather probe` is now `heather dev probe`; the old name keeps working
error: /tmp/heather-probe-test-31169/sample.hthr: import cycle: ordered_field -> linarith -> ordered_field

  left: Some(1)
 right: Some(0)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems stdout ----

thread 'probe_descends_to_depth_2_prunes_closed_and_probes_instance_theorems' (31172) panicked at crates/cli/tests/probe.rs:271:5:
assertion `left == right` failed: status: ExitStatus(unix_wait_status(256))
stdout:
````

### `crates/cli/tests/web_bundle.rs`

````
[done  352/370] crates/cli/tests/web_bundle.rs: FAIL (exit=101, 1 failed) (14.22s, 13.4 CPU-s)
  | test the_sorting_closure_replays_whole ... FAILED <14.009s>
  | failures:
  | ---- the_sorting_closure_replays_whole stdout ----
  | thread 'the_sorting_closure_replays_whole' (21576) panicked at crates/cli/tests/web_bundle.rs:22:5:
  | heather ["web-bundle", "--limits", "dev", "-o", "/tmp/heather-web-bundle-std-21528/bundle", "--cache-dir", "/tmp/heather-web-bundle-std-21528/bundle.store", "l…
  | note: `heather web-bundle` is now `heather export web`; the old name keeps working
  | heather web-bundle: import cycle: ordered_field -> linarith -> ordered_field
  | note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- the_sorting_closure_replays_whole stdout ----

thread 'the_sorting_closure_replays_whole' (21576) panicked at crates/cli/tests/web_bundle.rs:22:5:
heather ["web-bundle", "--limits", "dev", "-o", "/tmp/heather-web-bundle-std-21528/bundle", "--cache-dir", "/tmp/heather-web-bundle-std-21528/bundle.store", "lib/std/data/sorting.hthr"]:
note: `heather web-bundle` is now `heather export web`; the old name keeps working
heather web-bundle: import cycle: ordered_field -> linarith -> ordered_field

note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    the_sorting_closure_replays_whole

test result: FAILED. 5 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 14.19s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/cli/tests/world.rs

running 9 tests

test result: ok. 9 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.60s


     Running crates/core-kernel/tests/bytes_level_sweep.rs

running 1 test
test k0_verifies_bytes_level_compiler_and_optimizer_strictly ... FAILED <0.033s>

failures:
````

### `crates/cli/tests/readme.rs`

````
[done  353/370] crates/cli/tests/readme.rs: FAIL (exit=101, 1 failed) (712.25s, 285.2 CPU-s)
  | test readme_examples_check ... FAILED <712.244s>
  | failures:
  | ---- readme_examples_check stdout ----
  | thread 'readme_examples_check' (31620) panicked at crates/cli/tests/readme.rs:138:9:
  | examples/readme/lines.hthr did not check:
  | error[elab/unclassified]: `runtime fn List::newlines`: the generator failed: runtime: `List::newlines::ext` is not in scope (`import runtime;` and the modules …
  |   --> examples/readme/lines.hthr:20:1
  |    |
  | … buffered log follows after targets finish
  | process at 94% of its 300 s CPU rail: 283.3 CPU-s, heather check --cache --cache-dir /home/user/heather/target/cli-check-images
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- readme_examples_check stdout ----

thread 'readme_examples_check' (31620) panicked at crates/cli/tests/readme.rs:138:9:
examples/readme/lines.hthr did not check:
error[elab/unclassified]: `runtime fn List::newlines`: the generator failed: runtime: `List::newlines::ext` is not in scope (`import runtime;` and the modules `runtime` imports): `runtime::List::newlines::ext` names no global here
  --> examples/readme/lines.hthr:20:1
   |
20 | runtime fn List::newlines(self span: List<u8>, length, i, count: u64) → u64
   | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

examples/readme/lines.hthr: 1 error

note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    readme_examples_check

test result: FAILED. 2 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 712.25s

[target exit: code=101, signal=none, result-lines=1]

     Running crates/cli/tests/runs.rs

running 6 tests

test result: ok. 6 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.32s


     Running crates/cli/tests/semantic.rs
````

### `crates/cli/tests/library.rs`

````
[done  354/370] crates/cli/tests/library.rs: FAIL (exit=101, 1 failed) (1453.56s, 605.9 CPU-s)
  | test every_library_module_checks ... FAILED <1453.538s>
  | failures:
  | ---- every_library_module_checks stdout ----
  | build: 0 modules built ahead, 0 failed
  | gate folder	lib/std/core	0.0	3.1
  | gate folder	lib/_tests/kernel_model	0.0	3.7
  | gate folder	lib/std/relation	0.0	5.5
  | gate folder	lib/kernel_model	0.0	5.9
  | … buffered log follows after targets finish
  | process at 101% of its 300 s CPU rail: 301.9 CPU-s, heather check --cache --cache-dir /home/user/heather/target/cli-check-images
  | process at 98% of its 300 s CPU rail: 294.0 CPU-s, heather check --cache --cache-dir /home/user/heather/target/cli-check-images
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- every_library_module_checks stdout ----
build: 0 modules built ahead, 0 failed
gate folder	lib/std/core	0.0	3.1
gate folder	lib/_tests/kernel_model	0.0	3.7
gate folder	lib/std/relation	0.0	5.5
gate folder	lib/kernel_model	0.0	5.9
gate folder	lib/std/itree	3.1	7.1
gate folder	lib/std/locale	3.7	11.0
gate folder	lib/std/std.hthr	5.5	11.4
gate folder	lib/std/algebra	5.9	12.1
gate folder	lib/std/crypto	7.1	16.9
gate folder	lib/std/bitvec	11.4	19.4
gate folder	lib/std/parser	11.0	24.7
gate folder	lib/std/machine	16.9	25.1
gate folder	lib/std/algo	12.1	25.6
gate folder	lib/std/analysis	19.4	29.8
gate folder	lib/std/os	25.1	31.6
gate folder	lib/std/num	24.7	31.8
gate folder	lib/std/arch	25.6	34.3
gate folder	lib/std/tactic	31.6	41.1
gate folder	lib/std/text	34.3	75.2
gate folder	lib/std/data	31.8	85.7
gate folder	lib/lang	41.1	145.9
gate folder	lib/native	85.7	266.5
gate folder	lib/c0	29.8	267.7
gate folder	lib/_tests/std/algebra	266.5	292.0
gate folder	lib/_tests/std/algo	267.7	297.3
gate folder	lib/_tests/std/analysis	292.0	320.0
gate folder	lib/_tests/std/arch	297.3	330.8
gate folder	lib/_tests/std/bitvec	320.0	346.5
````

### `crates/cli/tests/native_lift_obj.rs`

````
[done  356/370] crates/cli/tests/native_lift_obj.rs: FAIL (exit=101, 4 failed) (103.27s, 196.2 CPU-s)
  | test lift_obj_mode1_loop_meets_the_owned_fn ... FAILED <9.864s>
  | test lift_obj_mode1_second_loop_meets_memchr8 ... FAILED <11.668s>
  | test lift_obj_mode1_meets_the_owned_fn ... FAILED <33.763s>
  | test lift_obj_mode1_third_loop_strlen_by_the_walk_tactic ... FAILED <12.771s>
  | failures:
  | ---- lift_obj_mode1_loop_meets_the_owned_fn stdout ----
  | thread 'lift_obj_mode1_loop_meets_the_owned_fn' (2005) panicked at crates/cli/tests/native_lift_obj.rs:539:5:
  | error[elab/type-mismatch]: this has type `Moves(c_sum_site(fetch, data, origin), stack.writes, prog_len(asm_back(c_sum_prog, 6)), prog_len(asm_back(c_sum_prog,…
  | … buffered log follows after targets finish
````

Buffered log, first failing test (first 30 lines, long lines cut at 400 chars):

````
---- lift_obj_mode1_loop_meets_the_owned_fn stdout ----

thread 'lift_obj_mode1_loop_meets_the_owned_fn' (2005) panicked at crates/cli/tests/native_lift_obj.rs:539:5:
error[elab/type-mismatch]: this has type `Moves(c_sum_site(fetch, data, origin), stack.writes, prog_len(asm_back(c_sum_prog, 6)), prog_len(asm_back(c_sum_prog, 6)) + len(bytes(ByteRead(False, Rdx, AtBase(PRdi)))), λ (y: MachineState<M>) => c_sum_head(s0, at(stack, i), q, next_rip(q, len(rest) + 1), acc, y), λ (y: MachineState<M>) => c_sum_read(s0, at(stack, i), q, next_rip(q, len(rest) + 1), acc, 
  --> /home/user/heather/crates/cli/../../target/native-lift-obj-loop-1503-1797498758585586659/buggy/c_sum_mode1.hthr:144:9
    |
144 |         site.moves_memory(stack.writes, trivial, 5, asm_back(c_sum_prog(), 6), 1, ByteRead(False, Rdx, AtBase(PRdi)), refl,
    |         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

/home/user/heather/crates/cli/../../target/native-lift-obj-loop-1503-1797498758585586659/buggy/c_sum_mode1.hthr: 1 error
note: 172 warnings in imported modules not shown; `--all-warnings` prints them

note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- lift_obj_mode1_second_loop_meets_memchr8 stdout ----

thread 'lift_obj_mode1_second_loop_meets_memchr8' (7428) panicked at crates/cli/tests/native_lift_obj.rs:597:5:
error[conv/mismatch]: the kernel rejected `c_find_step` (NotConvertible): `refl` needs both sides to be definitionally equal, but `asm_back(c_find_site(fetch, data, origin).program, 2)` and `At(asm_back(c_find_prog, 3), 0, JccShort(NE, 1))` are not
  --> /home/user/heather/crates/cli/../../target/native-lift-obj-find-1503-1797498768449857798/buggy/c_find_mode1.hthr:147:105
    |
147 |                 site.finishes_jcc_taken(stack.writes, trivial, 2, asm_back(c_find_prog(), 3), 0, NE, 1, refl, 16, Inr(refl), compared, goal,
    |                                                                                                         ^^^^

/home/user/heather/crates/cli/../../target/native-lift-obj-find-1503-1797498768449857798/buggy/c_find_mode1.hthr: 1 error
note: 186 warnings in imported modules not shown; `--all-warnings` prints them


---- lift_obj_mode1_meets_the_owned_fn stdout ----

thread 'lift_obj_mode1_meets_the_owned_fn' (2275) panicked at crates/cli/tests/native_lift_obj.rs:455:53:
````

### `crates/cli/tests/native_dropin.rs`

````
[done  357/370] crates/cli/tests/native_dropin.rs: TERMINATED (signal=SIGTERM) (346.43s)
  | running 5 tests
  | test crc32_with_a_stack_table_links_behind_zlibs_signature has been running for over 60 seconds
  | test dropin_objects_link_into_c_behind_libc_signatures has been running for over 60 seconds
  | test dropin_spec_has_no_axioms has been running for over 60 seconds
  | test levenshtein_minimum_and_native_byte_distances has been running for over 60 seconds
  | test owned_bulk_fills_respect_count_and_word_width has been running for over 60 seconds
````

### `crates/cli/tests/native_branches.rs`

````
[done  358/370] crates/cli/tests/native_branches.rs: TERMINATED (signal=SIGTERM) (346.44s)
  | running 1 test
  | test source_nested_conditionals_execute has been running for over 60 seconds
````

### `crates/cli/tests/native_linked.rs`

````
[done  359/370] crates/cli/tests/native_linked.rs: TERMINATED (signal=SIGTERM) (196.48s)
  | running 3 tests
  | test linked_exports_are_what_the_compiler_emits has been running for over 60 seconds
  | test what_the_contract_does_not_take_is_refused has been running for over 60 seconds
````

### `crates/cli/tests/native_cat.rs`

````
[done  360/370] crates/cli/tests/native_cat.rs: TERMINATED (signal=SIGTERM) (346.44s)
  | running 11 tests
  | test a_function_lending_a_view_runs has been running for over 60 seconds
  | test a_short_stack_ends_a_touched_program_before_any_output has been running for over 60 seconds
  | test compiled_cat_runs_as_cat has been running for over 60 seconds
  | test every_written_program_gets_its_theorem has been running for over 60 seconds
````

## Log

- 2026-12-17: Filed by the nightly sentinel session.
