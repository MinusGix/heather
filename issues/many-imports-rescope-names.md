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
(`crates/elab-v2-arena/src/names.rs`), called for every imported module. Each call walked all names
known so far, so the cost was modules times names.

Skipping the call for modules that are linked as terms, and need no name lookup, was tried on
2026-12-22. It gained nothing measurable (2.0 s before and after): most modules have at least one
declaration that is elaborated again.

Since 2026-12-24 no import is elaborated again, so nothing switches modules any more, and nor does
an error cost a second pass ([[loading-on-demand-misses-facts]]). What is left is the time for reading and parsing, in the log below.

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
  - An error cost a second pass over all imports, the largest part by far: `heather run other::twice 2` was refused after 5.7 seconds. It takes 0.85 now.
- 2026-12-24: Opening 758 modules for `heather run` took 0.8 seconds, and takes 0.6: a build that is asked questions keeps the parsed texts (`Opened`), so nothing is parsed twice.
  Three things that grew with modules times names are gone: a tree of names to put the imports of each module in order, a list with each instance inserted in the middle, and a hash table of all names.
  What is left there, in CPU seconds over four cores: 0.7 in "read cache", 0.8 in "plan imports", 0.4 in "parse". A quarter of all instructions is SHA-256, without the instructions
  that the processor has for it. These need one `unsafe` call, and `crates/elab-v2-arena` forbids that.
