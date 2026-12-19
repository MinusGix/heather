---
title: Make a hash map that grows without losing entries
reviewed: 2026-12-17
milestone: [nh-heap, nh-ownership]
needs: [native-vectors]
---
## Done when
You can put 0, 256 and two keys that land in the same slot into one native map. After it grows twice, replacing one value and deleting another still leaves every other key intact.

## Evidence
One map grows, but it only holds tiny keys and treats zero as empty. Another takes full words, but you have to supply all its storage up front.

## Remaining
Prove the full-sized map behaves like a simple list of key and value pairs. Use growable storage and check that running out of space leaves the old map usable.

## Resume
Start independently with the fixed-storage lookup proof against `lib/std/data/robin_hood.hthr`. Follow replacement and backward-shift deletion through a collision cluster, then prove rehash preserves bindings.

## Handoff
See C and H in `docs/native/priorities.md`, `lib/native/data/poly_soa_containers_native.hthr` and [[runtime-hash-map-rehash]]. Only the growth step depends on the vector.
