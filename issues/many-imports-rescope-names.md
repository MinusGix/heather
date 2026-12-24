---
title: Files with hundreds of imports spend seconds sorting out names
status: open
labels: [performance,modules]
area: infrastructure
created: 2026-12-22
updated: 2026-12-24
---

Checking one file that imports `lib/x86` (320 to 390 modules) takes 2 to 6 seconds even when
every import is cached. Stack samples put most of that in `Names::rescope`
(`crates/elab-v2-arena/src/names.rs`), called for every imported module from
`lazy::Index::compile` and `replay_imports` in `crates/k1-modules`. Each call walks all names
known so far, so the cost is modules times names.

If a declaration fails, a second full pass follows for the message.

Skipping the call for modules that are linked as terms, and need no name lookup, was tried on
2026-12-22. It gained nothing measurable (2.0 s before and after): most modules have at least one
declaration that is elaborated again.

A better shape is to keep each name's meanings with the module that declared them, and decide at
lookup whether the current module sees that one. Switching modules would then cost nothing.

To reproduce: `scripts/capped target/release/heather check --root lib --cache target/k1-cache FILE`
twice, where FILE imports `x86::Machine::Step`.

## From merged issues

- [[name-resolution-reads-entries-four-times]]: In the old checker one name was looked up over a million times in one file, 6% of the run. If lookup shows up in a profile again, count first how many lookups repeat the same name in the same place.

## Log

- 2026-12-24: `heather build` pays this twice for each build with the new compiler: a file with one definition that imports `lib/native` (599 modules, all in the cache)
  takes 2.1 seconds, against 0.2 when it is in the cache itself. `--timings` gives 2.85 CPU seconds to "read cache" and 2.74 to "plan imports". That is
  4 of the 7 seconds that a build of `sum`, `memchr`, `memcmp` and `lower_bound` takes. It is also most of the time of `crates/k1-cli/tests/objects.rs`, about a
  minute with the test profile.
- 2026-12-24: The part for opening modules is repaired. `heather run main::sum 10,20,12` opened 640 modules in 1.9 of its 3.3 seconds, and does it in 0.65 of 1.8 now.
  Callgrind showed three things that were done for every module over all names behind it: sets of names as hash tables (now one bit for each name),
  a new hash of everything that a module offers (now taken from its receipt), and hashes of all instances of all classes (now of the classes that the module looks at).
  A check of one changed file with those imports went from 2.7 to 0.7 CPU seconds in "plan imports", and one where nothing changed from 0.19 to 0.09 seconds.
  What is left is about even: 0.9 CPU seconds in "read cache", 0.6 in "plan imports" and 0.5 in "parse".
  - An error still costs a second pass over all imports, now the largest part by far. `heather run other::twice 2`, which is refused since `twice` is on `Nat`, takes 5.7 seconds,
    against 1.7 for a function that compiles. It is `compile_full` in `Client::compile` and in `build_one`, which elaborates all imported files again to see
    whether it was the loading on demand that failed. Loading on demand has found every module of the library correct so far without this (no "start over with all imports" in `--timings` of a cold check),
    and the editor has no second pass. So either its errors can be believed, or the ones that can't need a kind of their own.
  - `with_client` parses all imported files a second time, 0.1 seconds. `Unit` borrows the text, so `Build` can't keep it.
