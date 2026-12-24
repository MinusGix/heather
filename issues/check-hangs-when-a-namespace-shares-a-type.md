---
title: "`check` can hang when theorems of a namespace share an inferred type"
status: closed
labels: [cli,modules]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

`heather check` can wait forever, with no processor time used, when a file takes long enough for a second worker to join
(`crates/k1-modules/src/together.rs`). It showed in `lib/std/finite/examples.hthr` at commit `900b842d9` with the search tree added:
7 of 8 fresh checks hung. With `V: Type` written out in one `namespace` line, 0 of 8 did.

```heather
namespace Tree<K: Compare, V> {
    theorem get_eq(t: Tree<K, V>, a: K): …        // `V: Sort(u)`: its proof leaves the universe open
    theorem map_insert(t: Tree<K, V>, …): …       // `V: Type`: `FinMap` in its proof narrows it
}
```

In a stack trace, one worker has finished its walk and waits in `together::run`. The other waits in `Walker::statement` for a theorem that the
first one claimed and never published.

It happened again in `lib/std/finite/sum.hthr` (2 of 5, and 3 of 8 checks) and `map.hthr`, with `namespace List<A>` and `namespace FinMap<K: Compare, V>`.

**Another sign of the same thing** is an error about an import. `lib/std/finite/entries.hthr` had a theorem of its own with `V: Type`, `FinMap::tabulate` used it, and `namespace FinMap`
leaves `V` open. Then a file that imports the map, and has any error of its own, says

    error: cannot build module: ("import changed during replay", Symbol { module: "std::finite::map", name: "FinMap::empty" })

and not what the error is. With `V` open in both, the real message came back. The checker takes the statements of the imports one by one and writes into the same node there.

## Cause

All theorems of a namespace shared the syntax node for the type of `V`. `pass` asks `infers_universe(&ast, id)` when it comes to a theorem, to know
whether it has to publish the statement, or wait for it. But `state` wrote `Sort(None)` into that node, when a statement that it takes over has a small universe. From then
on this worker thought that no theorem of the namespace is open. It didn't publish the ones that it claimed, and the other worker waited for them.

## Repair

`state` gives the theorem that it changes a syntax node of its own, and leaves the shared one alone.

The first idea was to ask `infers_universe` for all theorems before the loop. That ends the waiting. But a theorem that this worker proves later still got `V: Type`, so the workers disagreed about what it states,
and the whole module was checked again: in the test, 20 times out of 20. And the error about an import would have stayed. With a node of its own, neither happens.

## Log

- 2026-12-24: repaired. `walkers_find_what_one_finds` in `crates/k1-modules/src/lazy.rs` has such a namespace. It fails after a minute if a worker waits forever, and also if the module had to be checked again.
  `a_narrow_theorem_leaves_its_namespace_alone` in `tests/project.rs` is the error about an import, in five lines. `lib/std/finite` says `V` and `A` again, and 12 of 12 checks from an empty cache finish.
- 2026-12-24: One case is still checked again: `theorem bounded<α: Plain>(…)`, if its proof only fits a small `α`. The other workers can't know that without waiting for the proof, and waiting at every theorem
  with a class parameter would cost more. It doesn't happen in any of the 1086 modules of the library. The test has this case too, and there only the result has to be the same.
