---
title: Prove that a step keeps an invariant, and that a loop does
status: open
labels: [tactics, proofs, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

A proof about an algorithm says: this holds at the start, every step keeps it, and at
the end it gives the answer. The previous toolchain had tactics that did the middle
part. On six proofs about a hash table and binary search they cut 426 lines to 102.
They are gone, and `by ground` does part of their work:

```heather
struct Inv(i, s, n: Nat) { below: i <= n, sum: s <= i + i, some: 0 < n }
theorem a(i, s, n: Nat, h: Inv(i, s, n), g: i < n): Inv(i + 1, s + 2, n) { by ground }   // checks
```

It stops when a list is written to, although `nth_update_here` and `nth_update_other` are in
the library:

```heather
struct Inv(xs: List<Nat>, i: Nat) { below: i <= len(xs), zero: (j: Nat) → j < i → nth(xs, j) = Some(0) }
theorem b(xs: List<Nat>, i: Nat, h: Inv(xs, i), g: i < len(xs)):
    Inv(update(xs, i, |x: Nat| 0), i + 1) { by ground }                                  // can't prove
```

It also stops when a recursive call changes another argument, so that the
invariant has to be stated for every value of it:

```heather
fn drain(n: Nat) → Nat → Nat { match n { Zero => |acc| acc, Succ(k) with (ih) => |acc| ih(acc + 1) } }
theorem c(n, acc, cap: Nat, bound: acc + n <= cap): drain(n)(acc) <= cap { by ground }    // can't prove
```

## What is needed

1. **Reads after a write.** Laws of a container (`get` after `set`, for the same and
   for another key) that are marked once, beside the law, and that `ground` then uses.
   Splitting on "same key or not" comes with it.
2. **Loops.** Induction along the calls of a function, with the premises about its
   changing arguments made general. `induct f(x)` is planned with verified programs.
3. **Existing facts.** After a step, most of an invariant is the old fact with one
   part changed. Take it from there, and show the user only what is left.
4. A failure names the field of the invariant and the branch, not the state of a search.

## Done when

The two refused theorems check with one word. The six old proofs are the measure:
`git show legacy-final-2026-12:docs/tactics/algorithm-proofs.md` has the table and the
design of each step.

## Worth reusing

In `git show legacy-final-2026-12:lib/std/tactic/…`: `solver_push_inv.hthr` (a step),
`solver_loop.hthr` (a loop), `solver_write.hthr` (reads after a write), `solver_frame.hthr`
(what stays), `solver_laws.hthr` (how a type registers its laws).

A `while` loop that states its invariant is [[loop-invariant-in-source-k1]]. Marking laws
for tactics is [[automation-lemma-registries]].
