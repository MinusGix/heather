---
title: Master red 2026-12-22 — elab-v2-arena algebra/live, k1-cli and k1-owned native tests
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-22
updated: 2026-12-22
---

Nightly sentinel on master `9f220fc82b3e4f53fa0e9c8d2799bd612ddd54e7`.

Suite line: `== suite: 921 passed, 22 failed, 19 ignored ==` in 1589 s.
`scripts/sentinel run` exited 2 because its relocation audit failed after the
suite; the suite itself completed and is red.

## Failing targets

- `-p heather-elab-v2-arena --test algebra` (4 failed)
- `-p heather-elab-v2-arena --test live` (7 failed)
- `-p heather-k1-cli --lib` (1 failed)
- `-p heather-k1-cli --test cli` (2 failed)
- `-p heather-k1-owned --lib` (1 failed)
- `-p heather-k1-owned --test end_to_end` (2 failed)
- `-p heather-k1-owned --test owned` (3 failed)
- `-p heather-k1-owned --test phase3` (2 failed)

## First failing merge

The sentinel did not bisect. Its report says `No previous green commit or no
target labels for the bisect.`; `latest.json` has a last green (`2b4e84cc7a7b`,
2026-12-19) but `failed_targets: []`. The results below are manual reruns of
the affected targets on the same box, through `scripts/test`.

| Targets | First failing merge |
|---|---|
| `elab-v2-arena` `algebra`, `live` (11 tests) | `a2959b5` Merge k1/lib-modernization-and-fmt-sweep (LJ); no PR number in the subject |
| `k1-cli`, `k1-owned` (11 tests) | None identified; depends on the box's GCC (below) |

- `a2959b5` fails the same 11 tests; its first parent `5f1820b` passes both
  targets (`19 passed, 0 failed, 1 ignored`), as do `5283527`, `fcc5f00`,
  `cbe9d38`, `dd6ce9f` and `24b4a12`.
- The `k1-cli` and `k1-owned` failures were not walked over older merges.
- Ten of them print `unsupported .text encoding`; the eleventh,
  `owned_outputs_preserve_sources`, fails an assertion that the error contains
  `distinct`. `crates/k1-owned/README.md` requires GCC 14.2.0 (its
  measurements name Debian 14.2.0-19). This box has Ubuntu GCC 13.3.0, whose
  default is `-fcf-protection=full`. Reruns at `9f220fc82b3e`:

  | Compiler | `k1-cli` | `k1-owned` |
  |---|---|---|
  | Ubuntu GCC 13.3.0 (box default) | 3 failed | 8 failed |
  | Ubuntu GCC 14.2.0 | 3 failed | 8 failed |
  | Ubuntu GCC 14.2.0 with `-fcf-protection=none` | 29 passed, 0 failed | 19 passed, 0 failed |

  The version alone does not clear them; 14.2.0 with that default off does.

## Assessment

Two separate causes: the 11 arena failures begin at merge `a2959b5`, and the
11 `k1-cli`/`k1-owned` failures follow the compiler configuration of the box.

## Sentinel problems seen in this run

- `failed_targets` was empty although Cargo listed 8 failed targets, so the
  bisect was skipped. `scripts/sentinel:129` matches `[done n/m] … FAIL` lines,
  which this suite log does not contain.
- The relocation audit runs `cargo build --quiet --release -p heather-cli`
  (`scripts/sentinel:413`), which printed ``error: package ID specification
  `heather-cli` did not match any packages``. The report calls this "a library
  check failed" and points at a `check.log` that was not written. This makes
  the run exit 2 here, and the same step also runs after a green suite.

## Failure output

From `target/sentinel/suite.log`, first 30 lines of each target's failures.

### `-p heather-elab-v2-arena --test algebra`

```
failures:

---- mismatched_normal_forms_fail stdout ----

thread 'mismatched_normal_forms_fail' (15907) panicked at crates/elab-v2-arena/tests/algebra.rs:14:25:
called `Result::unwrap()` on an `Err` value: Error { span: Span { start: 4875, end: 4878 }, message: "unknown primitive or wrong arity", resource: false }
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- abstract_ordered_addition stdout ----

thread 'abstract_ordered_addition' (15905) panicked at crates/elab-v2-arena/tests/algebra.rs:14:25:
called `Result::unwrap()` on an `Err` value: Error { span: Span { start: 4875, end: 4878 }, message: "unknown primitive or wrong arity", resource: false }

---- abstract_order_rejects_unproved_bounds stdout ----

thread 'abstract_order_rejects_unproved_bounds' (15904) panicked at crates/elab-v2-arena/tests/algebra.rs:14:25:
called `Result::unwrap()` on an `Err` value: Error { span: Span { start: 4875, end: 4878 }, message: "unknown primitive or wrong arity", resource: false }

---- explicit_and_implicit_dictionaries stdout ----

thread 'explicit_and_implicit_dictionaries' (15906) panicked at crates/elab-v2-arena/tests/algebra.rs:14:25:
called `Result::unwrap()` on an `Err` value: Error { span: Span { start: 4875, end: 4878 }, message: "unknown primitive or wrong arity", resource: false }


failures:
    abstract_order_rejects_unproved_bounds
    abstract_ordered_addition
    explicit_and_implicit_dictionaries
    mismatched_normal_forms_fail
```

### `-p heather-elab-v2-arena --test live`

```
failures:

---- bounded_evaluation stdout ----

thread 'bounded_evaluation' (16042) panicked at crates/elab-v2-arena/tests/live.rs:169:29:
Error { span: Span { start: 134, end: 145 }, message: "type mismatch", resource: false } at Pure(False)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- corrupt_cdcl_log stdout ----

thread 'corrupt_cdcl_log' (16044) panicked at crates/elab-v2-arena/tests/live.rs:169:29:
Error { span: Span { start: 190, end: 195 }, message: "type mismatch", resource: false } at False

---- lowercase_bool_taut stdout ----

thread 'lowercase_bool_taut' (16048) panicked at crates/elab-v2-arena/tests/live.rs:205:37:
std::core::bool: Error { span: Span { start: 2416, end: 2421 }, message: "type mismatch", resource: false } at false

---- cdcl stdout ----

thread 'cdcl' (16043) panicked at crates/elab-v2-arena/tests/live.rs:169:29:
Error { span: Span { start: 190, end: 195 }, message: "type mismatch", resource: false } at False

---- proof_context stdout ----

thread 'proof_context' (16050) panicked at crates/elab-v2-arena/tests/live.rs:169:29:
Error { span: Span { start: 134, end: 145 }, message: "type mismatch", resource: false } at Pure(False)

---- refutation stdout ----
```

### `-p heather-k1-cli --lib`

```
failures:

---- build::owned::tests::reject_tampering_on_disk_for_every_export stdout ----

thread 'build::owned::tests::reject_tampering_on_disk_for_every_export' (16404) panicked at crates/k1-cli/src/build/owned.rs:183:55:
called `Result::unwrap()` on an `Err` value: "memcmp_u64: unsupported .text encoding (check 8: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    build::owned::tests::reject_tampering_on_disk_for_every_export

test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.19s
```

### `-p heather-k1-cli --test cli`

```
failures:

---- owned_outputs_preserve_sources stdout ----

thread 'owned_outputs_preserve_sources' (16506) panicked at crates/k1-cli/tests/cli.rs:469:5:
assertion failed: attempt(&header.0).contains("distinct")
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- owned_sum_round_trip stdout ----

thread 'owned_sum_round_trip' (16508) panicked at crates/k1-cli/tests/cli.rs:39:5:
assertion `left == right` failed: ["build", "--owned", "sum", "--obj", "/tmp/heather-k1-16412-owned.o", "--header", "/tmp/heather-k1-16412-owned.h", "--emit-c", "/tmp/heather-k1-16412-owned.c", "--cert", "/tmp/heather-k1-16412-owned.cert"]: Output { status: ExitStatus(unix_wait_status(256)), stdout: "", stderr: "sum: unsupported .text encoding (check 15: Mismatch)\n" }
  left: Some(1)
 right: Some(0)


failures:
    owned_outputs_preserve_sources
    owned_sum_round_trip

test result: FAILED. 26 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.29s
```

### `-p heather-k1-owned --lib`

```
failures:

---- reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow stdout ----

thread 'reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow' (21497) panicked at crates/k1-owned/src/reference/model.rs:639:51:
called `Result::unwrap()` on an `Err` value: "fill_u64: unsupported .text encoding (check 6: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    reference::model::tests::encoding_rule_rejects_modified_opcodes_and_control_flow

test result: FAILED. 5 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 5.63s
```

### `-p heather-k1-owned --test end_to_end`

```
failures:

---- new_exports_link_and_preserve_guards stdout ----

thread 'new_exports_link_and_preserve_guards' (21506) panicked at crates/k1-owned/tests/end_to_end.rs:42:42:
called `Result::unwrap()` on an `Err` value: "zero_u64: unsupported .text encoding (check 6: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- checked_statements_and_negative_replay stdout ----

thread 'checked_statements_and_negative_replay' (21505) panicked at crates/k1-owned/tests/end_to_end.rs:9:37:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"


failures:
    checked_statements_and_negative_replay
    new_exports_link_and_preserve_guards

test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s
```

### `-p heather-k1-owned --test owned`

```
failures:

---- native stdout ----

thread 'native' (21525) panicked at crates/k1-owned/tests/owned.rs:114:42:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- mutable_native stdout ----

thread 'mutable_native' (21523) panicked at crates/k1-owned/tests/owned.rs:284:45:
called `Result::unwrap()` on an `Err` value: "fill_u64: unsupported .text encoding (check 6: Mismatch)"

---- binding stdout ----

thread 'binding' (21518) panicked at crates/k1-owned/tests/owned.rs:91:47:
called `Result::unwrap()` on an `Err` value: "sum: unsupported .text encoding (check 15: Mismatch)"


failures:
    binding
    mutable_native
    native

test result: FAILED. 5 passed; 3 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.04s
```

### `-p heather-k1-owned --test phase3`

```
failures:

---- tamper stdout ----

thread 'tamper' (21547) panicked at crates/k1-owned/tests/phase3.rs:126:47:
called `Result::unwrap()` on an `Err` value: "axpy_inplace: unsupported .text encoding (check 8: Mismatch)"
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

---- differential stdout ----

thread 'differential' (21546) panicked at crates/k1-owned/tests/phase3.rs:101:37:
called `Result::unwrap()` on an `Err` value: "dot_product: unsupported .text encoding (check 8: Mismatch)"


failures:
    differential
    tamper

test result: FAILED. 1 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.07s
```
