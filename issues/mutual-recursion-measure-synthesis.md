---
title: Functions and proofs that call each other
status: closed
labels: [frontend, elaboration, design, lost-in-cutover]
area: language
created: 2026-09-05
updated: 2026-12-24
---

Two functions that call each other, each on something smaller, can't be written:

```heather
fn even2(n: Nat) → Bool decreases n { match n { Zero => true, Succ(k) => odd2(k) } }
fn odd2(n: Nat) → Bool decreases n { match n { Zero => false, Succ(k) => even2(k) } }
```

    unknown name `odd2`

`mutual { fn … fn … }` says "expected inductive declaration, found `fn`". The old checker took the two functions as they stand, with no extra word: neighbours that call each other and have a `decreases` made a group. Parsers are the usual case: an expression calls a factor, a factor calls an expression.

A `match` on a member of a `mutual` group is hard to use as well. It has to have the arms of all members of the group at once:

```heather
mutual { inductive Rose { Node(label: Nat, kids: Roses) } inductive Roses { RNil, RCons(head: Rose, tail: Roses) } }
fn size(r: Rose) → Nat {
    match r { Node(l, k) with (inkids) => Succ(inkids), RNil => 0, RCons(h, t) with (a, b) => a + b }
}
```

That checks. Without the last two arms, or with only the arms of `Roses` for a value of `Roses`, the message is "missing arm", though every arm that a reader expects is there.

## What should happen

- A `match` on a value of a group needs only the arms of its own type.
- Functions that call each other are accepted side by side. If each call is on a part of the parameter, no `decreases` is needed. With `decreases`, all of them share one measure (the old design: one recursion on a bound, with the function as a case).
- The same for theorems, so that a proof about `even2` can use one about `odd2`.
- Each function has its own equation, `even2_eq`.

Forward calls between functions that aren't neighbours could stay refused, with a message that says so. The old design is `git show legacy-final-2026-12:docs/language/recursion/mutual-recursion-design.md`, the note on doing it today `docs/kernel/k1-decreases-acc-design.md`.

## Done when

`even2`/`odd2` check, `size` and a `count` for `Roses` are two functions with the arms of their own types, and a small expression parser with three functions checks.

The text before the move to K1: `git show legacy-final-2026-12:issues/mutual-recursion-measure-synthesis.md`.

## Log

- 2026-12-24: Done. Neighbours that call each other are found in `crates/syntax-v2/src/together.rs` and compiled by `crates/elab-v2-arena/src/decreases/group.rs`, functions and theorems alike. A `match` has the arms of its own type. `even`/`odd`, `size`/`count` and a parser with three functions are in `crates/k1-cli/tests/together.hthr`. What was left: [[groups-compute-on-open-arguments]] (done the same day), [[machine-code-for-functions-that-call-each-other]]. A group whose functions give back values in different universes is refused with a message of its own, since nobody has needed one.
