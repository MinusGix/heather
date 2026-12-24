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

## Done when

The goal has `low` where the program has it, and `some_pick` checks as it is. Then the rules in `lists.hthr` and `Condition::either` in `bits.hthr` can go, if nothing else needs them.
