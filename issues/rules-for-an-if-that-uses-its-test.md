---
title: An `if` inside an `if` doesn't take its step when its test uses the first one
status: open
labels: [library,language]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Inside `if low: i < count { … }`, the same `if` in the goal takes its step. That made most of the rules in [lib/std/memory/lists.hthr](../lib/std/memory/lists.hthr) unnecessary. One case is left:

```heather
fn pick(count: u64, word: (i: u64) → i < count → u64, i: u64) → Nat {
    if low: i < count {
        if word(i, low) == 0 { 1 } else { 2 }
    } else { 3 }
}

theorem some_pick(count: u64, word: (i: u64) → i < count → u64, i: u64): 1 <= pick(count, word, i) {
    if low: i < count {
        if word(i, low) == 0 { by omega } else { by omega }
    } else { by omega }
}
```

> omega: counterexample to 1 <= (if word(i, Condition::yes(Nat::le_decide, @4)) == 0 { 1 } else { 2 })

After the first step the goal has a proof of its own for `i < count`, and not `low`. So the second `if` is about another word, and doesn't fit. A rewrite with a theorem about `word(i, low)` doesn't find it either; with `word(i, _)` it does.

**What works today:** a theorem about the inner `if` for every `low`, and `inner(count, word, i, _)` in the branch. Or the rules in `lists.hthr`: `one_round` in [bits.hthr](../lib/std/memory/heap/bits.hthr) still uses them. `Condition::if_rule` is in [std::core::loop](../lib/std/core/loop.hthr) since 2026-12-24, beside `choose_is`. The others are still in `lists.hthr`. They have nothing to do with memory, and `std::core::condition` is where one looks.

## After a round of a loop

The same happens to the state after a round, which is a pair of parts of one `if`:

```heather
struct Good(a, b: u64) { ok: a = a }
theorem plain(x, y, a, b: u64): Good((if x < y { (a, b) } else { (b, a) }).fst, b) { if on: x < y { ?a } else { ?b } }
theorem parts(x, y, a, b: u64): Good((((if x < y { (a, b) } else { (b, a) }).fst, b): Pair<u64, u64>).fst, b) { if on: x < y { ?a } else { ?b } }
```

In `plain` the goal of `?a` is `Good(a, b)`. In `parts` it is still `Good((if x < y { (a, b) } else { (b, a) }).fst, b)`. So no `if` in a loop with two variables takes its step.
And in binary search, `if on: xs[m] < c` doesn't fit even without that: the proof that `m` is in range is found from other facts than in the program. The test should come from the goal, `if on: _`
([question 424](../docs/tactics/proofs-that-follow-the-program-design.md#10-questions)). `Bool::either` in [loops.hthr](../examples/loops-sketch/loops.hthr) does it by hand.

## What is there since 2026-12-24

- The goal has `low` where the program has it, so `some_pick` checks as it is (`named_facts` in `crates/elab-v2-arena/src/condition.rs`).
- `if low: _ { … } else { … }` takes the test from the goal. `low` says it in the words of the program, `xs[m] < key`, and the goal has taken its step in each branch, also in the parts of a pair.
- `omega` reads `¬(P ∧ Q)`, `¬(P ∨ Q)` and `¬¬P`, for what is known at the end of `while a && b`.

**Left** are the rules in `lists.hthr` and `Condition::either` in `bits.hthr`, which could go now.

## Done when

The goal has `low` where the program has it, and `some_pick` checks as it is. Then the rules in `lists.hthr` and `Condition::either` in `bits.hthr` can go, if nothing else needs them.
