---
title: A recursive function whose proof parameter changes runs out of steps
status: open
labels: [elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A recursive function on words that hands a new proof to its own call isn't accepted. The proof is a theorem, and its size doesn't matter:

```heather
import std::word;
import std::tactic::bv_decide;
theorem less(n: u64, small: n < 3, h: ¬(n < 2)): n - 1 < 3 { by bv_decide }
fn down(n: u64, small: n < 3) → u64 decreases n.toNat() { if h: n < 2 { n } else { down(n - 1, less(n, small, h)) } }
```

```text
cannot prove down_eq: tactic kernel: ran out of steps before deciding the goal
```

With `30` in place of `3`, or with `less` behind a second theorem, it says the same. A proof that stays the same for all calls is fine: `fn f(n, one: u64, h: one == 1) → u64 decreases n.toNat() { … f(n - 1, one, h) … }`.

Not looked into: whether comparing two proofs of `n - 1 < 3` unfolds the comparison of words, or the theorem's proof.

Found while writing tests for preconditions of exported functions (`crates/k1-cli/tests/objects.rs`), which now use the second form.

## Log

- 2026-12-24: Another one: the walk to the root of a union-find, `find(k, &mut p, x, h: x.toNat() < k)`, that calls itself with the parent of `x` and the proof that the parent is below `k` too. "cannot prove find_eq: … ran out of steps".
  As a loop it checks, with the proof in a struct beside the node ([[loop-over-a-word-in-a-struct]]).
