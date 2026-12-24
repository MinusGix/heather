---
title: lsp_timeout_reports_slow_decl_and_continues fails on a busy machine
status: open
labels: [testing,lsp]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

The test in `crates/k1-cli/tests/lsp.rs` failed in two of two full `scripts/test` runs at `5876983a1`, and passes alone:

```
assertion `left == right` failed
  left: 1
 right: 2
```

It gives `heather lsp` 0.15 s per declaration, and expects two errors in the first message: `very_slow` hit the limit, and `after_slow` is false.
Normally the worker stops the slow declaration itself, goes on, and reports both. On a busy machine it hadn't
stopped after 5 more seconds. Then `crates/k1-lsp/src/supervisor.rs` kills it and reports the one error, before a new worker checks the
rest. The test only reads that first message.

With 20 busy loops on 4 cores it failed 6 of 6 times at `5876983a1`, and 6 of 6 at `147967193` (`claude/next` without
the kernel fix that I was testing). With 6 loops it always passed.

Two things to look at: why the worker doesn't notice its own limit within 5 s, which a user on a busy machine would
see too, and that the test should wait for the message that has both errors.
