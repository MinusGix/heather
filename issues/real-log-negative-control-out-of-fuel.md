---
title: real_log_tests' false exp(log 1) = 2 is refused OutOfFuel, not as its expect-error says
status: open
labels: [kernel,diagnostics,tests]
area: language
created: 2026-12-05
updated: 2026-12-05
---

`lib/_tests/std/analysis/real/real_log_tests.hthr`'s negative control
`exp_log_one_wrong` (`exp(log_rat(1, omega)) ≈ 2`) carries
`// expect-error: this has type ... ≈ 1, but ... ≈ 2 is expected here`, but
on `origin/master` (da3d9e8, checked on a clean worktree build) the
declaration is refused by the kernel as `OutOfFuel` instead, with the
`fuel_note` "with 8 times the budget the kernel computes both sides and
finds them different: the claim is false". The claim is still refused, so
nothing unsound is accepted, but `heather check --expectations` fails and
so does `crates/cli/tests/library.rs` (`every_library_module_checks`) in
`scripts/test --pr` whenever the lane's diff selects the library sweep.

Reproduce:

    target/release/heather check --limits dev,cpu=600 --expectations \
        -L lib/std -L lib lib/_tests/std/analysis/real/real_log_tests.hthr

Either the elaborator stopped deciding this mismatch before the kernel
(a regression to find), or the expectation should be restated against the
refusal as it now reads (compare [[false-closed-claim-out-of-fuel]]).
