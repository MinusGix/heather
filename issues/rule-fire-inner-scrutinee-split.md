---
title: cs_grind: split the scrutinee a registered rewrite exposes, not the outer call
status: closed
labels: [tactics,cs_grind]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-11
---

The native core (`crates/elab/src/blackboard.rs`, `Congruence`) now rewrites
a scrutinee whose class has a constructor before it splits anything, and when
it must split prefers a scrutinee both sides of an equation share (after a
one-step unfolding, by class, or one side's class mentioning the other's
term). Triggered `FrameRule` / `EMatch` / `Rewrite` rule lemmas are handed to
it, and `rl_premise` falls back to it. With that, `Heap::take_renames`
(lib/native/bytes_level/bytes_memory.hthr) closes by `cs_grind()`.

Still open:

- `Heap::load_ref_renames`, `Heap::copy_renames` keep their term proofs. With
  `by cs_grind()` the core splits `fits(renamed, rename(loc, r), 8)` and the
  `Some` branch `referent(piece(renamed, …)) = match referent(piece(m, …)) {…}`
  does not close: it needs `Piece::rename_referent` instantiated at a
  `piece(m, …).rename(r)` node the graph never spells (`take_renames` relates
  `take`s, not the `piece`s inside them). The search then thrashes through
  `referent`'s well-founded encoding and runs past 400 CPU-s. A direction:
  split `m.take(loc, 8)` (the scrutinee the `take_renames` rewrite exposes)
  ahead of `fits`, or instantiate `Rewrite` rules at the scrutinee they
  rewrite.
- `env_lvl_set_same` / `env_lvl_set_other` / `env_ws_set_other` /
  `renv_lvl_set_same` / `renv_lvl_set_other`
  (lib/lang/ownership/sound_write.hthr) hit the 10 000-request budget. Even
  the core with the lemmas named (`renv_lvl_of_var`, `renv_get_set_same`,
  `renv_set_lens`, `cst_lvl_inv`) cannot prove `renv_lvl_of_var`'s premise
  `len(set(…).locs) = s.nd`: `renv_set_lens` is an `∧` of two equations,
  which the core's lemma instantiation does not read; and `inb` (a
  `match x { Arg(i) => i < …, Loc(k) => k < … }` premise) needs a split on `x`
  inside the premise, from `s.lvl(x) = Some(l)`.
- `list_filter_map_back*` were not attempted.

## Log

- 2026-12-04: Core now rewrites before splitting and prefers shared scrutinees; take_renames converted. load_ref_renames/copy_renames and the sound_write lemmas still blocked (details above).
- 2026-12-11: Closed all open targets:
  - `Heap::load_ref_renames` and `Heap::copy_renames` (`lib/native/bytes_level/bytes_memory.hthr`) now close by one-line `by cs_grind()` via modulo-CC inner-scrutinee unwrapping, named-predicate preservation, CC prop-goal rewriting, type-aware snapshot interning / nullary polymorphic ctor hidden args, and `contract_projections` in `unfold_request`.
  - `env_lvl_set_same`, `env_lvl_set_other`, `env_ws_set_other`, `renv_lvl_set_same`, and `renv_lvl_set_other` (`lib/lang/ownership/sound_write.hthr`) all now close in one line via `by hgrind_with(…)` using recursive conjunctive (`∧`) rule decomposition, modulo-CC `HMatch` premise discharge, inversion-premise triggers, and contrapositive injectivity discharge in `try_contra_inj_neq`.
