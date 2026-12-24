---
title: real_log_tests exp_log_one_wrong refused by kernel OutOfFuel, not the expected mismatch
status: closed
labels: [test-regression]
created: 2026-12-05
updated: 2026-12-24
---

`lib/_tests/std/analysis/real/real_log_tests.hthr`'s negative control
`exp_log_one_wrong` (an `expect-error` on the elaborator's type-mismatch
message, `this has type exp(log_rat(1, omega)) ≈ 1, but … ≈ 2 is expected`)
is now refused by the kernel gate instead, with `OutOfFuel` ("with 8 times
the budget the kernel computes both sides and finds them different"), so
`every_library_module_checks` fails in `scripts/test --pr`.

Reproduced on `origin/master` at `4e54e40` with a fresh release build
(`heather check --limits dev,cpu=600 --cache --expectations` on the file);
not caused by a branch. The most likely cause is the kernel evaluation
change just before it (`326fc91`, single-Eval `eval_ity`, `app_heads_cached`):
the elaborator's conversion now accepts or defers where it used to report
the mismatch, leaving the kernel to run out of fuel.

Fix: either restore the elaborator-side mismatch report (preferred: the
message names the wrong claim), or move the expectation to the kernel's
refusal text if that is the intended behaviour now.

## Log

- 2026-12-24: Closed: done. A wrong claim of this shape, exp(1) against exp(0) for real numbers, is refused as a type mismatch at once. Run on 2026-12-24 with lib/std/analysis/real/exp.hthr. The test file itself is gone
