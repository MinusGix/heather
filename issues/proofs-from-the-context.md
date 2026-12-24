---
title: Theorems that find their arguments and proofs in the context
status: open
labels: [k1, elaborator, design, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

Minus would like theorems to infer the right variables and proofs from what is in
scope. In `lib/std/algebra/field.hthr`, `K.half_pos(hx)` could then be `K.half_pos`,
because `hx: 0 < x` is there.

A parameter could say how to find its proof when a call leaves it out:

```
theorem half_pos({ x: K }, h: 0 < x := by linarith): 0 < half(x)
```

`by linarith` already uses everything in scope, so this also finds proofs that
nobody gave a name.

The previous toolchain had `h: P := infer` and `h: P := omega` for this, and
`docs/proof-guide.md` still describes them. K1 has neither.

**Built 2026-12-23:** [leaving out proofs that are in scope](../docs/language/proofs-from-scope-design.md).
It looks through the scope wherever a proof is left out, and `h: P := by omega` runs at
the call. It finds 406 of 420 hypotheses that the library passes by name, where matching
finds about 35.

- [x] Look in scope for proofs that are left out, with the messages.
- [x] `h: P := by omega` runs at each call that leaves it out.
- [x] `derivative.hthr` written this way, to read and judge.
- [ ] Decide whether the rest of the library is written this way.

## A test without a name isn't found (2026-12-24)

Inside `if 0 < n { … }`, the test is known to a tactic that is written there, and to nothing else:

```heather
fn need(n: Nat, h: 0 < n := by omega) → Nat { n }
fn e1(n: Nat) → Nat { if 0 < n { need(n, by omega) } else { 1 } }   // checks
fn e2(n: Nat) → Nat { if 0 < n { need(n) } else { 1 } }             // refused
```

    `need` needs `0 < n`. Nothing in scope proves it, nor does `by omega`:
    omega: counterexample to 0 < n [n = 0]

The message is wrong for the reader: `omega` does prove it. `need(n, _)` isn't found either. With `if h: 0 < n` all of them check.
The old checker had the word `known` for such a fact, and its searches used it. The search and the default tactic should see the tests around a call, also in the body of a loop.

- [ ] `e2` checks, and so does `need(n, _)`.

Tracked in `docs/library/surface-plan.md`.
