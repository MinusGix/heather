---
title: Say how many threads a check may use
status: open
labels: [cli, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`heather check` uses as many threads as there are cores, at least two and at most sixteen. There is no way to change that:

```text
$ heather check --jobs 1 src/main.hthr
unknown option --jobs
```

One wants it to leave the machine to other work, to use less memory (each thread has its own copy of the state), to find an error that comes and goes, and to
compare times. The old command had `--kernel-workers`, `--build-jobs` and variables for them.

## Wanted

- `--jobs N` and `HEATHER_JOBS`. The number is chosen in one place, `width` in `crates/k1-modules/src/schedule.rs`. With 1 there is
  one thread. A browser needs that too ([[wasm-build]]).
- `scripts/test` and `scripts/perf` use it in place of `taskset`.

## Files that get only one thread

The proofs of one file are shared among threads, but not in all files. The code (`Index::compile` in `lazy.rs`, `build_one` in `lib.rs`)
leaves out a file that
- names `grind` or a tactic written in Heather anywhere, even in one proof;
- declares a tactic;
- uses the first built-in tactic of a project;
- has no imports, or takes over the state of its only import;
- has something derived.

Tried on 2026-12-24: 300 theorems by `omega` used 2.0 s of processor time in 1.3 s. With one theorem by `grind` added,
1.8 s in 1.9 s. (Four cores with other work on them, so take only the direction from it.) For `grind`, it would be enough
to keep only the proofs that use it on the first thread. `crates/k1-modules/README.md` says why it is so.
