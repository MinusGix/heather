---
title: Results for older sources stay in the module cache
status: open
labels: [cache, tooling]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
code: crates/k1-modules/src/folder.rs
---

When a source or one of its imports changes, `heather check --cache DIR` stores the
new results beside the old ones. Those stay as long as the same version of
the checker is used. Results of other versions are deleted, except those of the last two
(`crates/k1-modules/src/folder.rs`).

So the cache grows for somebody who edits only the library, for a long time and with one
checker. An edit near the bottom of `std` can store most of a full cache again,
which is 94 MB for std, x86 and native. `heather gc` removes only registry files that no
segment uses. Deleting the folder by hand is safe and costs one check from empty, about 45 s.

## Directions

- Delete segments that no check has read for some days. Reading one would have to
  note that, for example in its time of change.
- Or let `heather gc` delete what the receipts of the last check don't use.

Both need the exclusive lock that `folder.rs` takes.

## Done when

A cache that is used through 100 edits of the library with one checker stays below three
times the size of a fresh one.
