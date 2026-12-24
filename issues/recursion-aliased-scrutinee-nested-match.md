---
title: Nested match can capture the outer argument of an aliased recursive type
status: closed
labels: [recursion,elaboration,correctness]
area: language
created: 2026-12-17
updated: 2026-12-24
---

Reproduced on master `e10c20cf98cd` while optimizing the bytes-level
planner. Both `heather check` and `heather check --meaning-check` accept
this file in separate fresh caches. `heather eval` also returns `[1]`.

```heather
import list;
fn Items() → Type { List<Nat> }
fn drain(xs: Items(), i: Nat) → Items() {
    match xs {
        Nil => xs,
        Cons(_, tail) => match i { Zero => [], Succ(j) => drain(tail, j) },
    }
}
theorem wrong(): drain([1], 1) = [1] { refl }
```

The self-call is `drain([], 0)`. Reading `xs` in the `Nil` arm should
therefore yield `[]`. Writing `List<Nat>` directly in the signature gives
the expected answer. Keeping the alias and replacing the nested match
with `drain(tail, i + 1)` gives the expected diagnostic about reading
`xs` inside its own recursive match. The kernel checks the term the
elaborator produced, so the source meaning is the part at risk.

The original case used `Reads() = NatMap<Nat>`. In a structural update
on `k: Reads()`, `MEmpty => nat_map_set(k, id, 1)` splices the original
map into an empty child. Inserting keys 0, 3, 8, 2, 1, 3 and reading
0, 1, 2, 3, 4, 8 gave counts 1, 2, 2, 2, 1, 1. Writing `MEmpty` in
place of `k` or spelling the input type `NatMap<Nat>` gave 1, 1, 1, 2, 0, 1.

Investigate how `Declarations::top_wf` recognizes a written inductive
name and which recursive match `recursion::plan` chooses when both
parameters descend. See [[recursion-at-top-wf]],
[[recursive-arm-reads-outer-scrutinee]] and [[recursion-meaning-check]].

## Acceptance

Refuse the wrong equation above with and without `--meaning-check`.
Either lower the alias case like the directly spelled list and accept
`drain([1], 1) = []` by `refl`, or diagnose the unsupported function
at declaration. Retain the two-child map case as a test of a nested
match where a later argument changes to a computed value.

## Log

- 2026-12-24: Closed: done. The recursion now means what is written. Program checked 2026-12-24: the function of the issue gives `[]` by `Refl()`, and the wrong value `[1]` is refused
