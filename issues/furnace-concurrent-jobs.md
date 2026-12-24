---
title: The build machine runs one job at a time
status: open
labels: [tooling, infrastructure, testing, performance, ask-minus]
area: infrastructure
created: 2026-09-16
updated: 2026-12-24
milestone: [none]
---

`furnace` is Minus's remote build machine, and its program isn't in this repository. It copies the project into one checkout there.
A second `furnace run` while the first works copies over its files and deletes its `out/`.

```text
furnace run -- bash -c 'scripts/test' &       # from one checkout
furnace run -- bash -c 'scripts/perf' &       # from another one: breaks the first
```

Almost all work runs in cloud machines since October 2026, and no document of today mentions `furnace`.

**For Minus:** do you still use it? If not, this can be closed. If you do, it needs, in this order:

- One checkout there for each local one, a shared or separate directory for builds (two builds in one wait for each
  other), and removal of old ones. A second job from the same checkout waits and says so.
- The missing time: a job of 30 seconds took two to three minutes. Time `furnace run -- true` by phases first.
- `furnace run -- 'a; b'` fails because the text is taken as the name of a program. Accept it, or say what to write.
- `--log FILE` and an exit status to wait for, in place of a marker printed at the end.

The text before the move to K1: `git show legacy-final-2026-12:issues/furnace-concurrent-jobs.md`.

## From merged issues

- [[furnace-run-invocation-ergonomics]]: Output arrives in large pieces, so there is no way to follow a job as it runs.
- [[furnace-run-round-trip-latency]]: Suspects for the lost minutes, none measured: copying the tree, a new SSH connection for each run, buffered output, and Cargo's look at what is up to date.
