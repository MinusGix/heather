---
title: After a new theorem, importers are opened only to find that nothing changed
status: open
labels: [tooling,caching,performance]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

Since 2026-12-24 a module is checked again only if it would see something else
([what a module saw](../crates/k1-modules/README.md#what-a-module-saw)). Three things still cost more than they should:

1. **An importer is opened to find that out.** Its receipt has one hash of all that the imports offer, so after a new theorem in
   `data/list/list.hthr` about a thousand modules are parsed and planned, and then not checked. That is most of the 2.1 s (5.1 CPU seconds).
   If the receipt had what is in the segment (what was asked and loaded, with the answers), they could stay closed.
2. **One more import low down changes the key of all that come after it.** The key has the modules that each import rests on, because of two equal instances the
   one from the older module is taken (`the_cache_knows_which_instance_is_older`). Only modules that searched a class with two such instances need that.
3. **A module with `grind` or a tactic written in Heather** has all that its imports offer in its key. `grind` could say which tables and facts it read.

## Done when

A new theorem in `list.hthr` opens only the modules that would be checked again, and a new import in it leaves alone those that use nothing of it.
