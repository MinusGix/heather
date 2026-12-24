---
title: "Let an inductive type have a `List` of itself as a field"
status: open
labels: [frontend, elaboration, inductives, surface, lost-in-cutover]
area: language
created: 2026-07-26
updated: 2026-12-24
---

A tree whose children are a list is the usual way to write syntax, JSON or a directory:

```heather
inductive Json { Num(n: Nat), Arr(items: List<Json>) }
```

    unknown name `Json`

The type's own name isn't known inside `List<…>`, `Option<…>` or a pair. The old checker had a form for this, a field `kids: [Json; len]` with its length beside it, and derived proofs for it. That form is gone too. Today there are two ways round:

- a function of positions, `kids: Fin(len) → Json`, which checks but has no literals and no list functions;
- a second type in the same group:

```heather
mutual {
    inductive Json { Num(n: Nat), Arr(items: Jsons) }
    inductive Jsons { JNil, JCons(head: Json, tail: Jsons) }
}
```

Then nothing about lists applies to `Jsons`, and a `match` on it needs the arms of `Json` as well ([[mutual-recursion-measure-synthesis]]).

## What should happen

`List<Json>` is accepted as a field. The checker makes the group above from it, together with the two maps between `Jsons` and `List<Json>` and the proofs that they undo each other, and shows only the list. Lean does it this way. What to watch, from the old work: `match Arr(xs) { Arr(ys) => ys }` has to compute to `xs` for an unknown `xs`. If the constructor converts the list to an inner type, it computes only to a round trip through that type, which isn't the same for the checker. A rule in the kernel for `List<Json>` avoids that and is more to trust.

Recursion has to work through list functions: `Arr(items) => sum(map(items, size))`.

## Done when

`Json` checks, `size` on it is written with the list's own functions, and a theorem about it is proved by induction with a hypothesis for each member.

The text before the move to K1: `git show legacy-final-2026-12:issues/nested-inductives-container-fields.md`.
