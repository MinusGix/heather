---
title: "One way to decide a statement: Decide, with no public nat_le_dec"
status: open
labels: [design,frontend,traits,stdlib,ergonomics]
area: language
created: 2026-08-20
updated: 2026-12-24
milestone: [none]
---

Whether `n <= m` holds is answered by the class `Decide`. A client writes `if h: n <= m`. The library also has
the functions that do the work, under names of their own, and proofs call them: `nat_le_dec(n, m)`, `le_decb`, and
`eq_dec` in `lib/std/num/nat.hthr`. So there are three answers to one question, and `nat_le_dec` gives an
`Or` in place of a `Decide`.

- `if h: P` and `decide<P>()` everywhere outside the file that makes the instance.
- One instance for each relation: `<=`, `<` and `=` on `Nat`, `Int`, `Rat` and words.
- The function behind it is private, or its body moves into the instance. In the old checker an instance couldn't
  call itself, so a recursive function needed a name. Try this first.
- It must still compute: `decide<3 <= 5>()` is a proof by evaluation, so none of this may be opaque.

## Done when

No file outside `lib/std/num/nat.hthr` names `nat_le_dec`, `le_decb` or `eq_dec`.

The text before the move to K1: `git show legacy-final-2026-12:issues/instance-owned-decision-procedures.md`.
