---
title: The test of the editor's time limit fails when the machine is busy
status: open
labels: [testing,lsp]
area: tooling
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`lsp_timeout_reports_slow_decl_and_continues` in `crates/k1-cli/tests/lsp.rs` starts the server with `--timeout-secs 0.15` and opens a file with a slow theorem and a wrong one after it. It wants both errors. When the machine is
busy, only the one about the time limit comes.

| 25 runs beside 12 busy processes, on 4 cores | Failed |
| --- | --- |
| `master` at c1607fbd8 | 9 |
| `claude/outside-world` at eb0cccb7e | 5 |

Alone it passed in all of 5 runs. It failed in one of three full runs of `scripts/test` with `HEATHER_TEST_JOBS=4`.

The limit is for time on the clock, so `after_slow` can probably run into it as well, or the server starts again too late. I haven't looked which. For somebody with a slow machine that would be a missing error and not only a failing test, although their limit is
30 seconds and not 0.15.

## Done when

The test passes 25 times beside 12 busy processes. If the reason is only that 0.15 seconds are few, a larger limit with a slower theorem is enough. Otherwise the limit should count the time of the processor, or the diagnostics should say that the rest wasn't checked.
