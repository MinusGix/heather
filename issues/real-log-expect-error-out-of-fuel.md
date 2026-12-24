---
title: real_log_tests' exp_log_one_wrong control now refused by OutOfFuel, not the expected mismatch
status: closed
labels: [kernel,tests]
created: 2026-12-06
updated: 2026-12-24
---

Seen 2026-12-06 on a `scripts/test --pr` run over `origin/master` at 0ce4bc6
(with 576b609, "kernel: shrink VNeutral, Elim and ElimNode", the newest
kernel change), from a branch that touches nothing in the module's import
closure: `crates/cli/tests/library.rs` `every_library_module_checks` fails
on `lib/_tests/std/analysis/real/real_log_tests.hthr:44`.

The negative control `exp_log_one_wrong` (`CReal::exp_log_rat(1, omega)`
offered where `exp(log_rat(1, omega)) ≈ 2` is expected) is still refused,
but the kernel now gives `OutOfFuel` while deciding the conversion (the
two Cauchy-sequence statements differ at `1` against `2`), so the
`// expect-error:` snippet naming the type mismatch no longer matches.

Reproduce: `target/debug/heather check --limits dev,cpu=900 --cache
--expectations lib/_tests/std/analysis/real/real_log_tests.hthr`.

Either the conversion check now spends more fuel before it reaches the
differing literal (a kernel regression worth bisecting against 576b609),
or the expectation should accept the fuel refusal. The claim is still
refused, so nothing unsound is accepted.

## Log

- 2026-12-24: Closed: done. A wrong claim of this shape, exp(1) against exp(0) for real numbers, is refused as a type mismatch at once. Run on 2026-12-24 with lib/std/analysis/real/exp.hthr. The test file itself is gone
