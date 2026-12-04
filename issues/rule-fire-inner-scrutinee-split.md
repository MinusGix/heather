---
title: cs_grind: split the scrutinee a registered rewrite exposes, not the outer call
status: open
labels: [tactics,cs_grind]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-04
---

`rule_fire` (lib/std/tactic/solver_rules.hthr) rewrites a goal by a registered
`Rewrite` rule under `match`es, but the rewritten goal usually still needs a
case split on the operation's *inner* scrutinee. Example: after
`Heap::take_renames` rewrites `renamed.load_ref(loc.rename(r))` to
`match m.take(loc, 8).map(rename) { None => None, Some(p) => p.referent() }`,
the proof needs `cases(m.take(loc, 8))` on both sides; `adt_invert`'s
`goal_blocker` instead picks the right side's outer call
(`m.load_ref(loc).map(…)` peeks only through combinators, stopping at
`m.load_ref(loc)`), splits the wrong expression, and the run exhausts the
10 000-request tactic budget.

Effect: `Heap::take_renames`, `Heap::load_ref_renames`, `Heap::copy_renames`
(lib/native/bytes_level/bytes_memory.hthr) keep their term proofs, while
`read_bytes_renames` / `load_renames` close by `cs_grind()`.

Directions:
- prefer a blocker scrutinee that occurs on *both* sides of an equation goal
  (after unfolding each side's head a step), so both sides reduce together;
- or have `rule_fire` propose `SSplit` on the scrutinee its rewrite exposed.

Related: a rule premise that is itself a `match` (`inb` of
`env_get_set_same` in lib/lang/ownership/sound_write.hthr) is beyond
`rl_premise`'s closers, which blocks `env_lvl_set_same` / `renv_lvl_set_same`.
