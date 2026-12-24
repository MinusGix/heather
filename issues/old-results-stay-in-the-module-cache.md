---
title: Old results stay in the module cache forever
status: open
labels: [cache, tooling]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
code: crates/k1-modules/src/storage.rs:379 @ ef268ef62
---

`heather check --cache DIR` only adds files. When a source, an import or the
checker changes, the results get other keys and the old files stay. Nothing
ever deletes them: `prune_registry_sidecars` covers one kind of file, and no command calls it.

A full cache of std, x86, native and k1 is about 93 MB. The key now follows every
change to the checker's sources, so somebody who works on it leaves
93 MB behind with each build that they check the library with. Deleting the
folder by hand is safe and costs one check from empty, about 45 s.

## Directions

- A folder for each key of the checker, `DIR/<KEY>/segments` and so on. Then
  everything of an older checker can be deleted at once, for example all but the
  two last used. Results of the same checker for older sources would stay.
- Or delete files that no check has read for some days.

Either has to be safe while another `heather` uses the same folder.

## Done when

A cache that is used through 20 changes to the checker stays below three times
the size of a fresh one.
