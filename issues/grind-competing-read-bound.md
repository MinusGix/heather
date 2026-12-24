---
title: Two proofs of the same bound stop a proof
status: open
labels: [tactics,grind,proofs]
area: tactics
milestone: [tac-general]
created: 2026-12-12
updated: 2026-12-24
---

Reading a list takes a proof that the index is in range. Two proofs of the same bound give two different reads, as far as the checker is concerned:

```heather
theorem t(xs: List<Nat>, i, c: Nat, h, g: i < len(xs), hit: at(xs, i, h) = c): at(xs, i, g) = c { hit }
```

    error: type mismatch
      expected: at(xs, i, g) == c
         found: at(xs, i, h) == c

`by ground()` fails as well, also on `f(h) = f(g)`. This comes up when a second proof of the bound appears in scope, for example from an `omega` a few
lines up, and then a proof that worked stops working. The kernel can't treat the two as equal in general. But they are equal, by a theorem that
the library has (`le_unique` in `lib/std/num/nat.hthr`). For a bound in bars, `∥i < n∥`, the kernel does treat them as equal.

Wanted: `ground` (and `rw`, when only such a proof differs) uses `le_unique` by itself for `<=` and `<`, and in general the theorem
"any two proofs of `P` are equal" for each `P` that has a test. The message shows that only the proofs differ, since the two lines look the same
when proofs are hidden.

A better way out where it fits: a read that needs no proof, `nth(xs, i) = Some(c)`. `by ground(at_nth)` changes from one to the other.

The text before the move to K1: `git show legacy-final-2026-12:issues/grind-competing-read-bound.md`.
