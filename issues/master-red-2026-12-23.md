---
title: Master red 2026-12-23 — k1-cli and k1-owned native tests
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-23
updated: 2026-12-23
---

Nightly sentinel on master `bb74b8ae7b127ea4fc8c7bb1e5916a42244a7505`.

Suite line: `== suite: 1075 passed, 11 failed, 19 ignored ==` in 1196 s.
`scripts/sentinel run` exited 2: the suite completed and is red, then the
bisect crashed (last section).

## Failing targets

| Target | Failed | First failing merge |
|---|---|---|
| `crates/k1-cli/tests/cli.rs` | 2 | `9347050c2` |
| `crates/k1-owned/tests/owned.rs` | 3 | `9347050c2` |
| `crates/k1-owned/tests/phase3.rs` | 2 | `9347050c2` |
| `crates/k1-owned/tests/end_to_end.rs` | 2 | `9347050c2` (adds this file) |
| `heather-k1-owned` `--lib` | 1 | `9347050c2` (adds this test) |
| `heather-k1-cli` `--lib` | 1 | `c985ad481` (adds this test, then under `--bin heather-k1`) |

- `9347050c2`: Merge K1 lane HY (owned-end-to-end-cert). No PR number in the subject.
- `c985ad481`: Merge K1 lane IB (owned-x86-refinement). No PR number in the subject.

The sentinel's bisect ran nine steps, all for `cli.rs`, and then crashed. Its
logs show `cli.rs` passing at `50dfdb980` and failing at the next first-parent
commit, `9347050c2`. The other rows are manual reruns through `scripts/test`
on the same box: `k1-owned` is 11 passed, 0 failed at `50dfdb980` and
6 passed, 8 failed at `9347050c2`. These merges are where the tests start to
fail on this box's compiler, see below.

## Assessment

All 11 failures look like one cause, the box's C compiler. Ten print
`unsupported .text encoding`. The eleventh, `owned_outputs_preserve_sources`,
only fails an assertion that the error contains `distinct`, and it passes
once `-fcf-protection=none` is set. `crates/k1-owned/README.md` requires GCC 14.2.0. This box has
Ubuntu GCC 13.3.0. Reruns at `bb74b8ae7b12` with a `gcc` wrapper on `PATH`:

| Compiler | `k1-cli` (`--lib`, `cli.rs`) | `k1-owned` |
|---|---|---|
| Ubuntu GCC 13.3.0 (box default) | 3 failed | 8 failed |
| Ubuntu GCC 13.3.0 with `-fcf-protection=none` | 1 failed | 6 failed |
| Ubuntu GCC 14.2.0 | 3 failed | 8 failed |
| Ubuntu GCC 14.2.0 with `-fcf-protection=none` | 31 passed, 0 failed | 19 passed, 0 failed |

So the version pin alone does not clear them on Ubuntu. [[k1-owned-kernels-gcc-pin]]
owns the fix; assumed here only that it covers these tests.

The 11 `heather-elab-v2-arena` failures of the 2026-12-22 run (PR #990) do not
appear in this run.

## Failure output

From `target/sentinel/suite.log`:

### `heather-k1-cli (crates/k1-cli/src/lib.rs)`

```
---- build::owned::tests::reject_tampering_on_disk_for_every_export stdout ----

thread 'build::owned::tests::reject_tampering_on_disk_for_every_export' (20121) panicked at crates/k1-cli/src/build/owned.rs:189:55:
called `Result::unwrap()` on an `Err` value: "memcmp_u64: unsupported .text encoding (check 8: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    build::owned::tests::reject_tampering_on_disk_for_every_export

test result: FAILED. 2 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.06s
[done  30/114] heather-k1-cli (crates/k1-cli/src/lib.rs): FAIL (exit=101, 1 failed, 0.1 s, 0.1 s CPU, 0.0 GiB)
```

### `crates/k1-cli/tests/cli.rs`

```
---- owned_sum_round_trip stdout ----

thread 'owned_sum_round_trip' (21107) panicked at crates/k1-cli/tests/cli.rs:39:5:
assertion `left == right` failed: ["build", "--owned", "sum", "--obj", "/tmp/heather-k1-20917-owned.o", "--header", "/tmp/heather-k1-20917-owned.h", "--emit-c", "/tmp/heather-k1-20917-owned.c", "--cert", "/tmp/heather-k1-20917-owned.cert"]: Output { status: ExitStatus(unix_wait_status(256)), stdout: "", stderr: "sum: unsupported .text encoding (check 15: Mismatch)\n" }
  left: Some(1)
 right: Some(0)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- owned_outputs_preserve_sources stdout ----

thread 'owned_outputs_preserve_sources' (21084) panicked at crates/k1-cli/tests/cli.rs:469:5:
assertion failed: attempt(&header.0).contains("distinct")


failures:
    owned_outputs_preserve_sources
    owned_sum_round_trip

test result: FAILED. 26 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.38s
[done  34/114] crates/k1-cli/tests/cli.rs: FAIL (exit=101, 2 failed, 0.4 s, 0.9 s CPU, 0.0 GiB)
```

### `heather-k1-owned (crates/k1-owned/src/lib.rs)`

```
---- reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow stdout ----

thread 'reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow' (4360) panicked at crates/k1-owned/src/reference/model.rs:639:51:
called `Result::unwrap()` on an `Err` value: "fill_u64: unsupported .text encoding (check 6: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow

test result: FAILED. 5 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 4.57s
[done  90/114] heather-k1-owned (crates/k1-owned/src/lib.rs): FAIL (exit=101, 1 failed, 4.6 s, 5.5 s CPU, 0.0 GiB)
```

### `crates/k1-owned/tests/end_to_end.rs`

```
---- new_exports_link_and_preserve_guards stdout ----

thread 'new_exports_link_and_preserve_guards' (4369) panicked at crates/k1-owned/tests/end_to_end.rs:42:42:
called `Result::unwrap()` on an `Err` value: "zero_u64: unsupported .text encoding (check 6: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- checked_statements_and_negative_replay stdout ----

thread 'checked_statements_and_negative_replay' (4368) panicked at crates/k1-owned/tests/end_to_end.rs:9:37:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"


failures:
    checked_statements_and_negative_replay
    new_exports_link_and_preserve_guards

test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s
[done  91/114] crates/k1-owned/tests/end_to_end.rs: FAIL (exit=101, 2 failed, 0.1 s, 0.1 s CPU, 0.0 GiB)
```

### `crates/k1-owned/tests/owned.rs`

```
---- mutable_native stdout ----

thread 'mutable_native' (4387) panicked at crates/k1-owned/tests/owned.rs:284:45:
called `Result::unwrap()` on an `Err` value: "fill_u64: unsupported .text encoding (check 6: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- native stdout ----

thread 'native' (4388) panicked at crates/k1-owned/tests/owned.rs:114:42:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"

---- binding stdout ----

thread 'binding' (4381) panicked at crates/k1-owned/tests/owned.rs:91:47:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"


failures:
    binding
    mutable_native
    native

test result: FAILED. 5 passed; 3 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s
[done  92/114] crates/k1-owned/tests/owned.rs: FAIL (exit=101, 3 failed, 0.1 s, 0.1 s CPU, 0.0 GiB)
```

### `crates/k1-owned/tests/phase3.rs`

```
---- tamper stdout ----

thread 'tamper' (4410) panicked at crates/k1-owned/tests/phase3.rs:126:47:
called `Result::unwrap()` on an `Err` value: "axpy_inplace: unsupported .text encoding (check 8: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- differential stdout ----

thread 'differential' (4409) panicked at crates/k1-owned/tests/phase3.rs:101:37:
called `Result::unwrap()` on an `Err` value: "dot_product: unsupported .text encoding (check 8: Mismatch)"


failures:
    differential
    tamper

test result: FAILED. 1 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.06s
[done  93/114] crates/k1-owned/tests/phase3.rs: FAIL (exit=101, 2 failed, 0.1 s, 0.1 s CPU, 0.0 GiB)
```

## Sentinel problem seen in this run

The bisect stopped with `FileNotFoundError ... crates/k1-owned/Cargo.toml`. The
range since the last green (`2b4e84cc7a7b`, 2026-12-19) contains commits from
before `crates/k1-owned` existed, and `scripts/sentinel` reads the target's
`Cargo.toml` from the checked-out commit. No blame was reported, and no
relocation audit result is in the report.
