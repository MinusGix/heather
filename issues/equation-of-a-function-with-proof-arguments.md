---
title: A function that takes proofs can fail at the equation that Heather writes for it
status: open
labels: [language,decreases]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::memory::moving;

axiom slot_fits<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat, fits: t.count + List::used(drop(slots.list(), i)) <= room): t.count + List::used([(Marked::take(slots, i)).fst]) <= room;

axiom rest_fits<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat, fits: t.count + List::used(drop(slots.list(), i)) <= room):
    (t.with_slot((Marked::take(slots, i)).fst, slot_fits(t, slots, i, fits))).count + List::used(drop((Marked::take(slots, i)).snd.list(), i + 1)) <= room;

fn pour<K: Hash + Compare, V, homes: Nat, room: Nat, n: Nat>(t: Table<K, V, homes, room>, slots: Marked<Pair<Pair<Nat, K>, V>, n>, i: Nat, fits: t.count + List::used(drop(slots.list(), i)) <= room) → Table<K, V, homes, room> decreases n - i {
    if i < n { pour(t.with_slot((Marked::take(slots, i)).fst, slot_fits(t, slots, i, fits)), (Marked::take(slots, i)).snd, i + 1, rest_fits(t, slots, i, fits)) } else { t }
}
// error: cannot prove pour_eq: tactic kernel: ran out of steps before deciding the goal
```

The function itself is accepted. What fails is `pour_eq`, the equation that unfolds it once. Its proof compares the two sides, and seems to go into the proofs `slot_fits(…)` and `rest_fits(…)`, whose types mention the whole step.
Smaller functions with proof arguments are fine.

Around it: count down with `match k { 0 => …, j + 1 => … }` in place of `decreases`, as `Table::pour` in [moving.hthr](../lib/std/memory/moving.hthr) does. Then no equation is needed.

## Done when

This checks. Two proofs of the same statement never have to be compared by what is in them.
