---
title: owned I/O: a compiled owned fn cannot read argc/argv
status: closed
labels: [ownership,io,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-24
---

A compiled `owned fn` takes its arguments from `--arg` values baked into
the ELF's prelude; it cannot read the process's own `argc`/`argv` or
environment, so a Linux tool cannot take a file name or a flag
(`untab -t 4`).

Wanted: the start code hands the function the initial stack's `argc` and
`argv` (a word and a sequence of byte sequences, or a view of them), and
`compile-owned` gains a signature form for it. Opening a named file then
wants an `open` world statement (`SysCall::Open` at the bytes level).

## Log

- 2026-12-24: Closed: merged into [[effects-uniqueness-surface]]. Arguments and opening a named file are step 2 of the target
