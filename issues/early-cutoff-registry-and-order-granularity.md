---
title: A new theorem shouldn't make every importer be checked again
status: closed
labels: [tooling, caching, performance, lost-in-cutover]
area: infrastructure
created: 2026-10-24
updated: 2026-12-24
milestone: [none]
---

Three files that import `a.hthr` and use only `f` from it:

```heather
// a.hthr
fn f(n: Nat) -> Nat { n + 1 }
theorem one: f(0) = 1 { Refl() }
```

Add `theorem two: f(3) = 4 { Refl() }` to it, which nobody uses. `heather check` then checks all four files again
(`cache: 0 hits, 4 misses`, tried on 2026-12-24). Changing a comment or a proof checks only `a.hthr`. For the standard library,
one new theorem in the file that everything imports costs as much as an empty cache (`edit the
core` in `perf/history.jsonl`: 3.5 s of 3.4 s, and half a minute of CPU time). Adding lemmas low down is the most usual edit in a library.

The receipt of a module holds one hash of all that its imports offer (`Offer` in
`crates/k1-modules/src/receipt.rs`). The old cache recorded which names a module had looked up, and which
it had looked for and not found, and a new theorem elsewhere left its importers alone.

## Wanted

- A module records what it asked its imports: names, also the ones that gave nothing or became ambiguous,
  instances of a class, operators, registered rules and tactics. It is checked again only if one of
  those answers would differ.
- The segment keeps its numbering of slots valid, or finds slots again by name.
- `grind` and other tactics that look at a whole table record the table.

The old one still observed every registry whole, so one new inductive type rebuilt everything after it.
Recording which class and which type were asked for avoids that. Also there, a changed order of imports refused
all reuse. Design of the old one: `docs/infrastructure/module-interface-cutoff-design.md`.

## Done when

In the example only `a.hthr` is checked again, and a theorem that makes a name ambiguous for an importer still
gets that importer checked.

The text before the move to K1: `git show legacy-final-2026-12:issues/early-cutoff-registry-and-order-granularity.md`.

## Log

- 2026-12-24: Built, see "What a module saw" in `crates/k1-modules/README.md`. A new theorem in `data/list/list.hthr` has 2 of 1,220 modules
  checked again, where it was 1,048 (54 s before, 2.1 s now). In `num/nat.hthr` it is 4, from 1,159. With new names in 40 modules at once, all 2,639 files that a check
  from an empty cache writes were the same. Random edits (`a_module_that_sees_the_same_is_the_same`) and direct cases
  (`a_new_name_reaches_who_asked_for_it`) compare with an empty cache too. Of five mistakes that I put in on purpose, those two tests find each one.
  What still has more checked than needed: a module that uses `grind` or a tactic written in Heather depends on all that its
  imports offer, and a module that imports one more changes the key of all that come after it.
  Those and the opening itself are in [[importers-open-to-see-that-nothing-changed]].
