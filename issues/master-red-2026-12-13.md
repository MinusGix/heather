---
title: Master red 2026-12-13 — verified lowering refusals (function_ir_lower*, native*), linux_determinism
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-13
updated: 2026-12-13
---

Nightly sentinel on master `a90efc6fec5f` ("Check each planner attempt
separately in the nested pass regression proof").

Suite line: `== suite: 4622 passed, 9 failed, 6 ignored ==` in 1981 s (fresh box, exact images).

## Failing targets

- `crates/cli/tests/native.rs` (`source_to_native_binary`)
- `crates/cli/tests/native_branches.rs` (`source_nested_conditionals_execute`)
- `crates/cli/tests/native_owned.rs` (`owned_swar_table_nested_loop_and_two_mut_caller`, `owned_variable_shifts_compile_certify_and_run`)
- `crates/elab/tests/function_ir_lower.rs` (`verified_lowering_checks_and_lowers_the_examples`)
- `crates/elab/tests/function_ir_lower_calls.rs` (`verified_call_lowering_checks_and_lowers_the_examples`)
- `crates/elab/tests/function_ir_lower_loops.rs` (`verified_loop_lowering_checks_and_lowers_the_examples`)
- `crates/elab/tests/function_ir_lower_structured.rs` (`verified_structured_lowering_checks_and_lowers_the_examples`)
- `crates/elab/tests/linux_determinism.rs` (`refuses_immediate_dropped`)

## Failures (from `target/sentinel/suite.log`)

### function_ir_lower.rs

```
thread 'function_ir_lower::verified_lowering_checks_and_lowers_the_examples' (18123) panicked at crates/elab/tests/families/../function_ir_lower.rs:40:9:
the lowered examples did not check: 20:5: the kernel rejected `add64_lowers` (NotConvertible): `refl` needs both sides to be definitionally equal, but `lower_planned(add64_raw, [Rdi, Rsi], [Rax])` and `Some(add64_code)` are not
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 0.36s
```

### function_ir_lower_calls.rs

```
thread 'function_ir_lower_calls::verified_call_lowering_checks_and_lowers_the_examples' (17986) panicked at crates/elab/tests/families/../function_ir_lower_calls.rs:46:9:
the lowered examples did not check: 68:95: the kernel rejected `pair_lowers` (NotConvertible): `refl` needs both sides to be definitionally equal, but `lower_program(pair, [Into(Rax), Into(Rax)])` and `Some(pair_program)` are not
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 1.56s
```

### function_ir_lower_loops.rs

```
thread 'function_ir_lower_loops::verified_loop_lowering_checks_and_lowers_the_examples' (18098) panicked at crates/elab/tests/families/../function_ir_lower_loops.rs:51:9:
the lowered loops did not check: 152:87: the kernel rejected `gcd_lowers` (NotConvertible): `refl` needs both sides to be definitionally equal, but `lower_program([gcd], gcd_placement)` and `Some(gcd_program)` are not
test result: FAILED. 2 passed; 1 failed; 0 ignored; 0 measured; 52 filtered out; finished in 0.75s
```

### function_ir_lower_structured.rs

```
thread 'function_ir_lower_structured::verified_structured_lowering_checks_and_lowers_the_examples' (18101) panicked at crates/elab/tests/families/../function_ir_lower_structured.rs:31:9:
the lowered examples did not check: 51:102: the kernel rejected `select_lowers` (NotConvertible): `refl` needs both sides to be definitionally equal, but `lower_planned(select_region, [Rdi, Rsi], [Rax])` and `Some(select_program)` are not
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 54 filtered out; finished in 0.60s
```

### native.rs

```
thread 'source_to_native_binary' (21514) panicked at crates/cli/tests/native.rs:19:5:
note: `heather compile-x86` is now `heather native x86`; the old name keeps working
error: verified lowering: the verified lowering refused this program with the planner's placement: its function 0 of 1, callees first, at the node `4 = add64 2, 3`, placed in rcx, where rax holds 3; rsi holds 1; rdi holds 2;
  the function's nodes, values by their ids: 2 = add64 0, 1; 3 = const64 81985529216486895; 4 = add64 2, 3; 5 = xor64 2, 4;
test result: FAILED. 4 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 42.68s
```

### native_branches.rs

```
thread '<unnamed>' (31241) panicked at crates/cli/tests/native_branches.rs:23:17:
error: verified lowering: the verified lowering refused this program with the planner's placement: its function 0 of 1, callees first, at where 2 is false, the node `11 = add64 9, 10`, placed in rdi, where rcx holds 10; rsi holds 1; rdi holds 9;
  the function's nodes, values by their ids: 2 = below64 0, 1; if 2 { 3 = const64 16; 4 = add64 0, 3; 5 = const64 18446744073709551615; 6 = add64 1, 5; 7 = add64 4, 6; 12 = move64 7; } else { 8 = const64 65536; 9 = add64 0, 8; 10 = const64 2147483648; 11 = add64 9, 10; 12 = move64 11; }
thread 'source_nested_conditionals_execute' (31237) panicked at crates/cli/tests/native_branches.rs:13:5:
a scoped thread panicked
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 16.44s
```

### native_owned.rs

```
---- owned_swar_table_nested_loop_and_two_mut_caller stdout ----
thread 'owned_swar_table_nested_loop_and_two_mut_caller' (31718) panicked at crates/cli/tests/native_owned.rs:57:5:
find_key ["--report", "--run", "--arg", "0x80806d8080808080", "--arg", "0,0,0,0,0,3,0,0", "--arg", "3"]:
error: `owned fn find_key` cannot be compiled to native code: the register plan (`Program::plan`, bytes_level_plan.hthr) found no registers for the function itself (routine 0); the planner is untrusted and partial: a plan it cannot find is a gap in it, not in the lowering
  the planner's report (bytes_level_refusal.hthr): routine 0, with 6 callee-saved registers, folding, spilling: in the second arm of the branch on 8: in a loop's pass: in the first arm of the branch on 57: node `70 = add64 68, 69`: no register takes 70 (the lowering refuses it in each free one: r15, rbx, rbp), where rax holds 63; rcx holds 37; rdx holds 36; rsi holds 35; rdi holds 34; r8 holds 38;

---- owned_variable_shifts_compile_certify_and_run stdout ----
thread 'owned_variable_shifts_compile_certify_and_run' (32097) panicked at crates/cli/tests/native_owned.rs:431:5:
`set_byte` (shifts): placed as 1 routine, planned and lowered: 83 bytes of code, the start code 36 bytes after it (stack budget 1048576)
signature: set_byte(w: u64, lane: u64, tag: u64) -> u64
certificate: kernel-checked (placed, lowered with its start, the bytes, `StartRuns`, `LowerProgramSpends` and `EndToEnd` at them); name an output to keep it
ran: answer [0]
ran: exit status 0
test result: FAILED. 19 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1012.79s
```

(The log shows no further panic text for `owned_variable_shifts_compile_certify_and_run`
beyond the assertion location and the run output above.)

### linux_determinism.rs

```
thread 'linux_determinism::refuses_immediate_dropped' (20727) panicked at crates/elab/tests/families/../linux_determinism.rs:75:5:
assertion `left != right` failed: immediate_dropped
  left: "// Every byte form a step of an emitted program can fetch, and one decoder\n// that reads each back from the front of any byte list\n// (docs/native/fetched-step-determinism-design.md). … (truncated in log)
 right: "// Every byte form a step of an emitted program can fetch, and one decoder\n// that reads each back from the front of any byte list\n// (docs/native/fetched-step-determinism-design.md). … (truncated in log)
test result: FAILED. 12 passed; 1 failed; 0 ignored; 0 measured; 42 filtered out; finished in 20.93s
```

## Bisect

None ran. The report: "The last green run (6ccb4eecf4a3) is not an ancestor
of this commit; no bisect." `git merge-base 6ccb4ee a90efc6` returns nothing
(no common ancestor in this clone), so no first-failing merge or PR number can
be named from the sentinel.

For orientation only (not a bisect result): master's first-parent line ends
with direct commits of the verified native optimizer work — `a90efc6` on top
of `437a1d3` "Merge master into verified native optimizer work" (parents
`5d22572`, `a2ac44a`), preceded by commits such as `5e118d4` "Reuse an addend
already held in the destination before commuting a literal", `05aada2` "Pin
folded and register-only AND masks and the five-byte translated add" and
`ae61556` "Drop narrowing under a fitting constant mask with a standard
Heather rule". None of these carries a PR number.

## Other report notes

- CPU rail: `228.8 CPU-s  76% of 300 s  crates/core-kernel/tests/k0_5_sweep.rs`.
- Relocation audit from 6ccb4eecf4a3 failed, but on the audit's own setup:
  `error[load/ambiguous-module]: module `bool` is in two search directories
  (…/lib/std/core/bool.hthr, …/target/sentinel/relocation-audit/old/lib/std/core/bool.hthr)`.

## One cause or several

Seven of the eight targets fail in the verified x86 lowering/planner (kernel
`NotConvertible` on `*_lowers` refl examples, or "the verified lowering
refused this program" / "found no registers") and look like one cause;
`linux_determinism::refuses_immediate_dropped` (`assert_ne!(bad, FORMS)` at
`linux_determinism.rs:75`: the test's `FORMS.replacen(from, to, 1)` left the
source unchanged, i.e. the pattern it mutates was not found) is a separate symptom whose relation the
logs do not show.
