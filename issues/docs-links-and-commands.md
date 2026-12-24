---
title: Links and commands in the documents are not checked
status: open
labels: [lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Someone follows a link in `docs/` and finds nothing. Counted on 2026-12-24, without `docs/archive` and code blocks:

- 720 of 1,902 local links in `docs/` lead nowhere, in 46 files. Two files have more than a quarter of them:
  `docs/library/annotated-union-find-design.md` (132) and `docs/native/priorities.md` (72). Most point to `lib/std` files that have moved (221), to the
  old `lib/native` (210) and to `lib/_tests` (155).
- 57 more in five closed or old issues, 52 of them in one.
- New documents have some too: `docs/kernel/k1-fast-kernel-design.md` and `docs/native/rattle-x86-model-design.md` point to
  `crates/k1-arena/src/reduce.rs`, `docs/kernel/k1-vs-legacy-perf-record.md` to `SCALE_REPORT.md`, `docs/kernel/k1-owned-design.md` (4), `docs/kernel/k1-mathlib-100x.md` (3).
- About 200 times a document says to use a command that is gone, such as `heather eval` or `heather lift-obj`, in 54 files. That counts
  designs of the old commands too. `docs/how-heather-earns-trust.md` and `PRINCIPLES.md` matter most, since they are written for visitors.
- 237 of 431 documents outside the archive name a removed crate.

`README.md`, `CLAUDE.md`, `docs/README.md`, the book and `examples/README.md` have nearly no broken links. A test looks at five of them
(`crates/k1-cli/tests/front_door.rs`).
- `docs/kernel/k1-cutover-plan.md` says that the records of the move, `crates/k1-bench/SCALE_REPORT.md` and
  `crates/k1-arena/SCALE_RESULTS.md`, are kept. Both were deleted on 2026-12-23, and so were
  `docs/infrastructure/{benchmarking,cloud-benchmarks,frontend-benchmarking}.md`, which six documents outside the archive still cite. Either put the two
  records into `docs/archive/` or point to `git show legacy-final-2026-12:crates/k1-bench/SCALE_REPORT.md`.

The old tests read every `heather …` command in all documents.

## Wanted

1. A document about the old toolchain moves to `docs/archive/`, or says at the top that it is old and what replaced it. That takes care of most.
2. `PRINCIPLES.md` speaks of today: ordinary functions, no `owned fn`, `bytes_level`, `cs_grind`, `lift-obj` or `audit-obj`.
3. The test checks local links in all documents outside the archive, and commands against `heather --help`. Until step 1 is done it
   has a list of files that are excused, which may only get shorter.

`scripts/lib-paths` finds moved library files and can correct links (541 on 2026-12-24).
