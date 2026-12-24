---
title: The LSP test of a slow proof once saw one error of two
status: open
labels: [editor,lsp,tests]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`lsp_timeout_reports_slow_decl_and_continues` in `crates/k1-cli/tests/lsp.rs` failed once, on 2026-12-24, in a full suite on
052de181e of `claude/machine-code`. It expects the time limit of `very_slow` and the wrong `Refl()` after it, and got one error.

It didn't fail again: 14 runs of that commit passed, 8 of them with all processors busy, and 8 of 8 on master 8d2ecda64 with
all processors busy. A benchmark ran beside the suite when it failed.

The one that came was "checking `very_slow` hit the time limit". The error of `after_slow`, which comes after it, was missing.

Each declaration has 0.15 s of time on the clock, and not of processor time. So a guess is that on a busy machine the next
declaration ran out of time as well, or that the check ended there, and that nothing said so. A user would then see a wrong
proof without an error, which is worse than a test that fails sometimes.

It goes with [[lsp-errors-before-the-slow-proof]], which is about when the errors are sent.
