---
title: A type that a statement leaves out is still open when its proof is checked
status: closed
labels: [diagnostics,classes]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num;
import std::cost::merge_sort;
import std::cost::operation;

struct Item<A> { cost: ℕ, value: A }

fn less<A> → Plain<Pair<Item<A>, Item<A>>, Bool> { Plain { does: λ p => leb(Succ(p.fst.cost), p.snd.cost) } }

theorem alone: len(merge_sort(less(), [Item::mk(3, 4)]).fst) = 1 { Refl() }
```

    error: `Refl()` proves an equality only when both sides compute to the same value
     goal: len(merge_sort(less::<?4>, [Item::mk(3, 4)]).fst) == 1

Both sides do compute to `1`. But the type for `less()` isn't filled in yet when the proof is checked, though the list beside it says that it is `ℕ`. With `less::<ℕ>()` the theorem holds, and with a
hole in place of the proof, `{ ?later }`, the goal shows `less<Nat>`. So the search for the instance `Operation<Plain<…>, …>`, which connects the two, comes only after the proof.

The message has no word about `?4`, so one looks for a mistake in the numbers.

Seen in `towns_cost` in [lib/std/cost/kruskal.hthr](../lib/std/cost/kruskal.hthr), which writes `Link::cheaper::<ℕ>()` for this reason.

## Done when

`alone` holds as written: a statement is complete before its proof starts. If something in it stays open, the error is about the statement.

## Log

- 2026-12-24: Checks since instances are looked for before a proof starts. I didn't look for the commit. `towns_cost` doesn't lend anything any more, so it has no such place.
