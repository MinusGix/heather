---
title: Check one theorem of a file
status: open
labels: [cli, ergonomics, performance, lost-in-cutover]
area: infrastructure
milestone: [[none]]
created: 2026-12-23
updated: 2026-12-23
---

While working on one proof you want an answer about that proof. `heather check` takes only files and folders,
and an edited file is checked whole. In a file with one slow proof you wait for it each time,
and an error above yours hides your own ([[check-reports-every-error]]).

The old command took

```text
heather check list::List::len_append        one declaration
heather check src/main.hthr:42              the declaration around line 42
heather check @failed                       what the last run refused
heather check @changed                      the files that git sees changed
```

## Wanted

The same four, in a project and with `--root`. The earlier declarations of the file are taken as they are
stated, or from the cache when unchanged. The answer says that it is about one
declaration, so that nobody takes it for a check of the file, and nothing goes into the cache:

```text
src/main.hthr: `sum_append` is checked. The other 2 declarations were not.
```

A name that doesn't exist gets the nearest ones. The rules of the old one are in
`docs/infrastructure/check-only-design.md`. `scripts/perf why NAME` finds the file of a declaration already.
Doing less after every edit without naming anything is [[declaration-slice-replay]].

## Done when

`heather check src/main.hthr:42` answers about that theorem without checking a slow one beside it.
