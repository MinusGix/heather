---
title: `by omega` fails in a declaration that also has `by linarith` on `ℕ`
status: open
labels: [tactics,linarith,omega,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

On `ℕ`, a declaration that uses `by linarith` can't use `by omega` as well. It is `omega` that fails, with a message
that has nothing to do with the cause:

```heather
import std::num;
import std::algebra;

theorem both(a, b, c: ℕ, h: a <= b, g: c <= 0): a <= b ∧ c = 0 {
    have x: a <= b := by linarith(h);
    ⟨x, by omega⟩
}
```

```
error: expected a theorem about numbers: `<`, `<=`, `==`, `¬`, `And` and `Or` of them
    ⟨x, by omega⟩
        ^^^^^^^^
```

Each of the two alone is fine. `linarith` has an order of `ℕ` that computes, and the retry of the declaration
(`retry_tactics`) picks that one for all of it ([[proofs-with-tactics-start-twice]]). `omega` then doesn't
know `<=`, not in its goal and not in the theorems that are registered for it.

Which place is blamed depends on the rest of the declaration. In `Nat::sum_div_le_width` (lib/std/cost/sums.hthr) it was the
`have` of another arm of the `match`, far from the `linarith`. A related message exists, "incompatible Nat order: linarith_chain
uses computational <= and <, omega expects sealed order relations", and it comes only where `linarith` finds out first.

Wanted: both in one declaration. Proofs about sums need `linarith` for the products and `omega` for the `n - p`. Until then, the
message of the second kind at the first `by omega`.
