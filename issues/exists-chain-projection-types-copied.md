---
title: A chain of ∃ choices still doubles per level: projection instance arguments are copied as trees
status: open
labels: [elaboration,performance,proofs]
area: language
created: 2026-12-01
updated: 2026-12-01
---

Residual of [[nested-exists-match-cost]]. A chain of `∃` choices where each
call takes the previous witness (`step(d_{k-1})`) still costs about twice
per level, by `let q = …; q.witness` and by `match` alike: on a synthetic
`step(n): ∃ m: Nat, m = n + 1` chain, sixteen levels took 6.4 s by
projections and 27 s by matches (debug build, 2026-12-01).

Where it goes: the named projection `Exists#proj(A, P, s)` spells the
record's instance arguments, and `P` mentions the previous witness as `s`
does, so `d_k`'s term holds `d_{k-1}` twice. As a DAG that is linear; the
elaborator's walks over an alias's type (`mentions_local`,
`Generalize::dependent_aliases`, substitution into a type whose payload has a
substitution tail) copy it as a tree. Measured in the depth-12 chain:
`ty.mentions_local(scrutinee)` on the newest proof alias alone took 15 ms.

Options: keep the projections' instance arguments shared through
substitution (the kernel's `subst.rs` note that a payload with a tail is
never skippable), or let a match whose motive is constant bind its fields
as locals behind one shared projection.
