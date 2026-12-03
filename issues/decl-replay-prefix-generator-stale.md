---
title: declaration replay: a prefix generator's output replays stale when a sibling it reads changes
status: closed
labels: [tooling,caching,elaboration]
area: infrastructure
created: 2026-12-03
updated: 2026-12-03
---

Two declaration-slice replay faults met while iterating on `owned fn`s in
one cached module (`heather check --cache`), each worked round by
copying the module under a fresh name:

1. Renaming or adding an `owned fn` with two `&mut` parameters in an
   edited module gives "unknown type `X#ret`" (the generated return
   record of the new or renamed function), as if a prefix generator's
   declarations were replayed from the module's previous image.
2. A prefix generator's output is replayed stale when other declarations
   of the same module it reads change: after `tabs_to_spaces` became an
   `owned fn`, `untab`'s generated declarations still saw the old callee.

Both look like the replay keying a generator's output on its own
declaration only, not on the declarations its tactic reads (`lookup`,
`tactic::body` of a sibling). Related: [[declaration-slice-replay]],
[[declaration-prefix-generators]].

## Log

- 2026-12-03: -
