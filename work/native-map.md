---
title: Make a hash map that grows without losing entries
reviewed: 2026-12-24
milestone: [nc-ownership]
needs: [native-vectors]
---
## Done when
You can put 0, 256 and two keys that land in the same slot into one native map. After it grows twice, replacing one value and deleting another still leaves every other key intact.

## Evidence
`HashMap<K, V>` in [lib/std/memory](../lib/std/memory/README.md) takes any keys with a hash and an order. It stores its entries in slots with marks, grows and shrinks. Proved for all of them: after `insert` and `remove`, every other key has what it had before, also when the table moves. Two tables with the same entries are the same, whatever was done before. [Examples](../lib/std/memory/examples.hthr): counting words gives the same table for every order of the words.

None of it compiles to machine code yet. The older Robin Hood and Swiss tables in `lib/std/data/hash` keep functions and no slots.

## Remaining
Compile it. That needs growable storage, ownership for taking an entry out of its slot, and the hash of a key as machine code. Then: when there is no memory for the larger table, the old one is still whole. The new table is there before the first entry moves, so this should follow.

How long a search takes isn't proved. Minus decides when a table shrinks (question 120).

## Resume
Read [memory-design](../docs/native/memory-design.md#15-the-order-of-work), steps 2 to 4. `Table<K, V>(homes, room)` is the one to compile first. It has a fixed size, so it asks for memory once.

## Handoff
The library part is on `claude/memory-model`, tested at 14a475e9a with master 50edd9418. It uses `FinMap` and therefore contains `claude/finite`, which isn't on `master` yet: merge that one first or both at once.

See [[runtime-hash-map-rehash]], [[data-structures-stored-in-lists]] and [native-ownership](native-ownership.md). A hash table that changes in place is one of the three programs that finish part E of the native compiler.
