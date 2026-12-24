---
title: In an arm, a new fact about a call no longer fits the goal, which has taken its step
status: closed
labels: [elaborator,match,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Since an `if` makes the goal take its step ([[match-arm-equation-k1]]), a fact that arrives inside the arm can be of no use for the goal:

```heather
import std::core::condition;
fn place(s, b: ℕ) → ℕ { if b = s { 0 } else { b + 1 } }
theorem later(s, a, b: ℕ, h: ¬(b = s) → a < place(s, b)): b = s ∨ a < place(s, b) {
    if first: b = s { Inl(first) } else { Inr(h(first)) }
}
```

    error: type mismatch
    expected: b == s ∨ a < b + 1
       found: ?6 ∨ a < place(s, b)

The goal's `place(s, b)` has become `b + 1`. `h(first)` still says `place(s, b)`, because it only comes from a lemma that asks for
the case. The two don't compute to the same thing without `first`, so a proof of the very goal that the theorem states is refused in
this arm. Before the change, this checked.

## Where it was found

`ParentTable::above_place` in `lib/std/graph/dominator_tree.hthr`. In the `else` arm,

```heather
by ground(ih, (h.parent(c, first)).earlier)
```

was the whole proof. The goal ends in `Succ(match g.rest { … })` now, and `earlier` in `g.place(c)`. `ground` finds nothing, also with
`V.eq_bit(c, g.start)` or with the equation for `g.place(c)`. What works is to prove the old goal, and to give that the step by hand:

```heather
have less: a = c ∨ g.place(a) < g.place(c) := by ground(ih, (h.parent(c, first)).earlier);
have place: g.place(c) = Succ(g.rest.place(c)) := Condition::skipped(first);
rw(place) in less;
less
```

The other arm got shorter: `by ground(ih, first, top)` instead of three lines.

## Done when

The example checks, and `above_place` needs one line for each arm.

## Log

- 2026-12-24: The other half, a fact that is there before the `if`. In a `match` it takes the step, and in an `if` only the goal does:

  ```heather
  import std::core;
  import std::num;
  fn small(n: ℕ) → ℕ { if n < 5 { 0 } else { n } }
  theorem t(n, m: ℕ, h: small(n) = m): 0 = m ∨ n = m { if n < 5 { Inl(h) } else { Inr(h) } }
  ```

  `Inl(h)` is a type mismatch, because `h` still says `small(n) = m`. Found with the proofs about UTF-8, where `h` says what bytes a character has.
- 2026-12-24: In an arm, if two types do not fit, both take the steps that the arm allows, and are compared again (`crates/elab-v2-arena/src/arms.rs`). `Refl()`, `omega` and the other tactics do the same for the goal and for what is in scope, and `ground` for the facts it gets. An arm of a `match` in a proof knows the value also without `match h:`. `above_place` has one line for each arm. Tests in `crates/k1-cli/tests/matches.hthr`. `std` with `k1`, and `native`, take the same time as before. The example about a fact that is there before the `if` checks too.
