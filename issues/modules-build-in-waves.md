---
title: Checking many modules waits for the slowest one in each batch
status: closed
labels: [performance,modules]
created: 2026-12-23
updated: 2026-12-23
---

`build_project` in `crates/k1-modules/src/lib.rs` sorts modules into batches by depth and runs each
batch in chunks of up to 16 threads. A chunk waits for its slowest module, and so does the next batch.
When a few files are much slower than the rest, most cores idle.

The proofs in `lib/x86/Proofs` show it. Checking `lib/x86/Proofs/Published.hthr` from an empty cache on
16 cores took 1,683 s of CPU time and 25 min of wall time (113% CPU) on 2026-12-23. A script that starts
one `heather check` per file as soon as the files it imports are done, all with one cache, took 13 min
for all of `lib/x86/entry.hthr`, although every process reads the imports again.

Starting a module as soon as its last import is done would fix this. What is in the way: `build_one`
borrows the map of finished modules for as long as it runs, and a batch hands a freshly checked arena
down a chain (`prefixes`). Which error is reported when several modules fail should stay the same from
run to run.

**Fixed** on 2026-12-23 by d367edc45: a module starts as soon as its imports are done. The whole of
`lib/x86/entry.hthr` now takes 143 s from an empty cache on 16 cores, and its longest chain of imports
takes 142 s. (The proofs themselves also got cheaper: 499 s of CPU time.)

To reproduce: `CPU_SECONDS=9000 MEMORY_GIB=20 scripts/capped target/release/heather check --root lib
--cache EMPTY_FOLDER lib/x86/entry.hthr` and compare user time with wall time.
