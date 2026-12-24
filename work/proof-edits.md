---
title: Make opening and editing a big proof feel quick
reviewed: 2026-12-23
---
## Done when
You can open a large proof, break a line, fix it and undo the edit without waiting for the whole file each time. The editor reports the same errors as a fresh check.

## Evidence
An edited file is checked again as a whole, with its imports from the cache. For most library files that is well under a second. The old checker could redo a single declaration and kept a process running between edits. Both are gone.

## Remaining
Measure from saving the file to seeing the first useful answer, for a large file near the end of the import chain. Find out how much of a check is needed after changing one proof, and check that changing an import never leaves an old answer on screen.

## Resume
Run `scripts/perf` and look at its edited checks. Then take the slowest library file from `heather check --timings`, change one proof in the middle, and compare with a check from an empty cache. That says whether a cache for each declaration is worth building.

## Handoff
`crates/k1-modules/README.md` explains when a module is reused, and `perf/README.md` the measurements. The old design for single declarations is in `docs/infrastructure/declaration-slice-replay-design.md` and §8 of `docs/language/package-order-independence-design.md`. A language server would keep the imports in memory, see [[lsp-from-the-meta-layer]].
