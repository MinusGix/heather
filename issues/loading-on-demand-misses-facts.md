---
title: Loading imports on demand reports errors that aren't there
status: closed
labels: [bug,modules,editor]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A module is first checked with only those declarations of its imports that it asks for. If that fails, it is checked again with all of them ("start over with all imports" in `--timings`).
The second pass is for real errors, but four correct modules need it as well:

| Module of `std::memory` | What the first pass says |
| --- | --- |
| `marked` | at byte 1551: omega: counterexample to `i < len(s.slots.slots)`, with `len(s.slots.slots) = 0, n = 1, i = 0` |
| `probing` | at byte 10855: nothing here shows that this position is in range: counterexample to `i < Buffer::len(s.marks)` |
| `table`, `moving` | in `probing`, at byte 17385: this needs `Condition::right` from `std::core::condition`. Add `import std::core;` |

In the first two, a fact about the length seems to be missing: nobody asks for it by name, so it isn't loaded. In the other two, a declaration of `probing` is elaborated again in a module that imports it, and
needs a name that the importing module didn't load. Neither has been looked into further.

**Why it matters**

- The second pass hides this in `heather check`, for twice the time. The editor has no second pass, so it can show these errors in correct files. That isn't tested.
- With no such cases, the second pass can go, and `heather run` on a refused function takes 1.7 seconds and not 5.7: [[many-imports-rescope-names]].

**To reproduce** (seen at cbb78ec7d): print the error of `index.compile` in `crates/k1-modules/src/lib.rs`, where the code falls through to `restarts = 1`, and check `lib/std/memory/moving.hthr` with an empty cache.

**What goes wrong in the second pass** (found on 2026-12-24, by importing all 490 modules of `lib/std` into a file with one mistake, in three orders)

On 056263f41 each order ends in "import changed during replay" for a correct module, such as `UnionFind::walk_steps` or `List::nth_append_last`, and not in the mistake. There are two causes:

1. The pass elaborates each import again, and let it use the instances and operators of everything that was loaded, not only of its own imports. This is also the cause of
   `replay-finds-an-instance-the-import-could-not-see`, an issue on the branch of the maps. It is repaired together with [[private-instances-reach-importers]]: `replay_imports` in `crates/k1-modules/src/lib.rs`
   gives each module what it had. `instances_come_from_the_imports_only` in `crates/k1-cli/tests/meanings.rs` is the test. The declarations that the first pass elaborates again (`import_source` in `lazy.rs`) had the same fault.
2. After that, two of the three orders end in "import width". `std::tactic::names::tests` has 21 rows, of which 12 are the helpers `#order/…` that `linarith` brings along. In the second pass it makes only 9, so nobody installs the
   helpers there. Why they are missing isn't known. This is not repaired, and it goes away with the second pass.

Related: [[lazy-import-restarts]].

**Done when** a check of all of `lib/` from an empty cache never starts over, and a test says so.

## Log

- 2026-12-24: Done. There were six such modules of `std::memory` by then: `hash_map` and `examples` also import `probing`. Three causes:

  - The registration of an `omega` fact has the names in its term, and a field that no name was made for was written as `#3364`. No importer finds that. It now has the name of the structure, which brings the field along.
  - A declaration with a loop and an implicit parameter is elaborated again from its source in each module that imports it. What it then asked for led to an error, and now to another start with that loaded, as for the module's own declarations. A loop took "no kernel context yet" for "nothing shows that this loop ends", and now passes it on.
  - While it was elaborated again, it also asked for instances that are declared after it, which it can't mean. These requests are ignored now.

  `scripts/test` fails if a module of `lib/` starts over, and says which. `unnamed_needs_are_loaded` has a small case for each of the first two. The third shows only in the library.
