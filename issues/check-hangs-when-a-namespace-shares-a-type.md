---
title: "`check` can hang when theorems of a namespace share an inferred type"
status: open
labels: [cli,modules]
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

## Cause

All theorems of a namespace share the syntax node for the type of `V`. `pass` asks `infers_universe(&ast, id)` when it comes to a theorem, to know
whether it has to publish the statement, or wait for it. But `state` writes `Sort(None)` into that node, when a statement that it takes over has a small universe. From then
on this worker thinks that no theorem of the namespace is open. It doesn't publish the ones that it claims, and the other worker waits for them.

## Repair

Ask the question for all roots before the loop in `pass`, while the syntax is as it was parsed:

```rust
let inferred: Vec<_> = ast.roots.iter().map(|&root| infers_universe(&ast, leaf(&ast, root).1)).collect();
```

and use `inferred[i]` for `open`. Tried in a separate build, without committing it: 0 of 8 fresh checks of the same file hung.

A file of 300 short theorems, by turns with `V: Type` and `V: Sort(u)`, didn't hang in 6 checks, so the example needs a proof that decides on the universe, or a slower file.

## Done when

`namespace Tree` in `lib/std/finite/examples.hthr` says `V` again, and a test of `together` has two theorems that share such a parameter.
