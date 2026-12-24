---
title: Make a hash map that grows without losing entries
reviewed: 2026-12-23
milestone: [nc-ownership]
needs: [native-vectors]
---
## Done when
You can put 0, 256 and two keys that land in the same slot into one native map. After it grows twice, replacing one value and deleting another still leaves every other key intact.

## Evidence
Four tables are in the library as ordinary functions: Robin Hood, Swiss table, slot map and XOR filter. For Robin Hood, lookup is proved to find what is stored, and three keys that collide are checked by computation. None compiles to machine code yet. The two native maps of the old toolchain are gone.

## Remaining
Prove the full-sized map behaves like a simple list of key and value pairs: after replacing, after deleting, and after growing. Use growable storage and check that running out of space leaves the old map usable.

## Resume
Start with `rh_remove` in `lib/std/data/hash/robin_hood.hthr`. State what a cluster looks like after the backward shift, prove that every other key is still found, then prove that copying all entries into a larger table keeps them.

## Handoff
See [[runtime-hash-map-rehash]] and [native-ownership](native-ownership.md). The old proofs about removal are in `git show legacy-final-2026-12:lib/std/data/robin_hood.hthr`. Only growing depends on the vector. A hash table that changes in place is one of the three programs that finish part E of the native compiler.
