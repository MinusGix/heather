---
title: grind: a caller's tactic for premises nothing else proves (grind_by)
status: closed
labels: [tactics,metaprogramming]
area: tactics
milestone: [tac-general]
created: 2026-11-02
updated: 2026-12-01
---

[[grind-lemma-premises]] proves a premise by the graph, a local or a hint that
is no equation (`Defeq`), or `Synth` (docs/tactics/grind-design.md §11). Wanted: a
caller's tactic as the last resort, `grind_by(names, hints, t)`, run at the
premise's statement with the goal's locals (`focus`), its result checked
against the premise before it counts, so that a premise needing a derived
step (`apply(Nat::le_trans(…), assumption())`, `norm_num()`, later `omega`)
does not need its proof written as a hint.

A prototype (in the round's history, not shipped) did this with `attempt`
and `focus`. It passes a probe whose premise `apply` closes, but on
`commit_chain`'s first branch (lib/std/parser/parser_diagnostics.hthr) with
`t = apply(Nat::le_trans, assumption())` (no arguments, so `apply` leaves
`le_trans`'s middle point a hole) it changed which instances were added:
`commit_later`'s instance at `Lt(a, b)` was no longer added although the
local `first: a.Lt(b)` is tried before the tactic, and two
`commit_not_later` instances were added instead. With `assumption()` as `t`,
or `apply` given every argument, the instances are the expected ones.

First step: find what the hole-leaving `apply` run changes (a hole solved
by a successful run that a later `Defeq` reads, or a proof with a hole left
in it that the `infer`+`Defeq` check passes and that then merges two
classes), and reject a premise proof that still has holes. Done when
`grind_by` closes `commit_chain`'s branches with one tactic and no hint.

## Log

- 2026-12-01: Landed (docs/tactics/grind-design.md §11.6): `grind_by(names, hints, t)` runs `t` at a premise the graph, locals/hints, disequalities and `Synth` do not prove. A result counts only if it mentions no unsolved hole (new request `Closed(e)`, `tactic::hole_free`, `Host::closed_request`) and is of the premise's type; otherwise the holes' solutions are restored to before the run. `complete(t)` in tactic.hthr is the same test as a combinator for `first_of`. Done-when met in lib/_tests/std/tactic/grind_premise_tests.hthr: all three of `commit_chain`'s branches by one tactic and no hint, with a no-tactic control and a bare-hole control (mutation-checked). Two spellings the tactic needed are limits of `apply` (premises left to right) and `assumption` (no unfolding against a premise holding a hole), recorded in §11.6; parser_diagnostics keeps its hints, which are shorter.
