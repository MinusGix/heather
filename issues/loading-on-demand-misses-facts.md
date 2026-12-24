---
title: Loading imports on demand reports errors that aren't there
status: open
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

Related: [[lazy-import-restarts]].

**Done when** a check of all of `lib/` from an empty cache never starts over, and a test says so.
