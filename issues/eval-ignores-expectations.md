---
title: heather eval fails on a file whose expected refusals fire
status: closed
labels: [cli,diagnostics,ergonomics]
created: 2026-12-01
updated: 2026-12-24
area: tactics
---

`heather eval <file> <term>` reports the file's own `// expect-error`
refusals as errors and evaluates nothing, so a term cannot be probed in
the context of a test file that also carries expected refusals (e.g.
`lib/_tests/lang/ownership/surface_tests.hthr`). Workaround used: write
the probe as a `refl` theorem and run `heather check --expectations`.

## Wanted

`eval` honours `// expect-error` the way `check --expectations` does (or
takes `--expectations`), so the file's matched refusals do not block the
evaluation.

## Log

- 2026-12-24: Closed: merged into [[heather-eval]]. eval itself is gone; its return is that issue.
