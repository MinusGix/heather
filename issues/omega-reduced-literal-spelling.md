---
title: omega reads a closed literal left by a reduced motive
status: closed
labels: [omega,proof-ergonomics]
area: tactics
milestone: [none]
created: 2026-11-26
updated: 2026-12-06
---

`omega` reports "could not spell a natural expression: `1` has no source
spelling here; bind it with a `let` it can be named by" when the goal holds a
literal left by reducing a match's motive. In `Nat::count_away_eq`
(`lib/std/num/float/project.hthr`) the arm's goal was
`count_away(k, M, m) + (match Inl(le) { Inl(_) => 1, Inr(_) => 0 }) = …`
after reduction, and both arms needed a typed `let` restating the goal
before `omega` could close it.

The message names the workaround, but the literal is a closed numeral: omega
should read a closed `Nat` literal whatever term produced it (whnf the atom
before giving up on spelling it).

## Log

- 2026-12-06: 2026-12-06: Resolved. `nat_term_source` now reads, before giving up, (a) a `case` on a constructor (`match Inl(le) { Inl(_) => 1, … }`, what a reduced motive leaves) as the arm it computes to (`case_on_constructor`, a syntactic contraction, no unfolding), then (b) a closed `Nat` (the oracle's `nat_value` under the atom step budget). A whnf retry of every unspellable atom was tried first and dropped: it unfolded `CReal::mul_at` atoms in `creal.hthr` and left omega stuck there. Regressions in `lib/_tests/std/tactic/omega_tests.hthr` (`omega_motive_literal`, `omega_motive_decision_literal`, `omega_motive_application`, `omega_motive_if_application`, `omega_motive_fin_shape`, the last `fin_inj_surj`'s shape without its naming `let`s).
