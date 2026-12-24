---
title: An error is hidden if a second loading of an import finds another instance
status: open
labels: [modules,elaborator,cli]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

A file with a mistake doesn't always say what the mistake is:

```heather
// m.hthr
import std::data::map::listed;
import std::finite::map;
```

```heather
// a.hthr
import self::m;
theorem t: 0 = 1 { Refl() }
```

`heather check a.hthr` prints, without a place in the file:

    error: cannot build module: ("import changed during replay", Symbol { module: "std::finite::set", name: "FinSet::find" })

Each of the two imports alone gives the real error, and so do both of them written into `a.hthr`. Files without a mistake check.

## Cause

After an error, an importer loads its imports a second time. `compare` in `crates/k1-modules/src/lib.rs` found the same universes and the same type for `FinSet::find`, and another body.
Its `if h: s.any(…) = true` needs `Decide` for an equation in `Bool`. The second time that is found through `Compare<Bool>`. `std/finite/set.hthr` doesn't import that instance, so the first time
it was another one. The second loading seems to look among the instances of everything that is loaded, and not only of what the module imports.

It isn't [[import-fails-if-a-proof-fixes-a-universe]], which ends in the same message and is repaired.

## How often

A sweep over the 503 modules of `lib/std` on 2026-12-24, each imported by a file with a mistake, found 4: `std::data::map::trie_map`, and `prefix`, `examples` and `tier2`, which import it.

## Done when

The example prints the error of `t`, and a second loading takes only the instances that the module imports.
