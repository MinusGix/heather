---
title: lsp_timeout_reports_slow_decl_and_continues fails on a busy machine
status: open
labels: [testing,lsp]
area: infrastructure
created: 2026-12-24
updated: 2027-01-01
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

## Update on 2027-01-01

The same sequence affected `an_edit_elsewhere_goes_first_and_the_slow_file_is_finished_after_it`
in the full run on master at `1ab363b1e600`. The first message gave the timeout on line 2.
The test expected the error on line 5. Running that test with
`HEATHER_LSP_TIMEOUT_SECS=0.15` reproduced it on Wave B.

The [two tests](../crates/k1-cli/tests/lsp.rs) now distinguish the supervisor's
unversioned timeout from the replacement worker's report for the open version.
They check the timeout message when it arrives and still require the error at
the end of the file. Both passed with the short timeout. The other edit still
has to be answered first and within a second.

It remains worth finding why a worker can exceed its own limit by five seconds.
