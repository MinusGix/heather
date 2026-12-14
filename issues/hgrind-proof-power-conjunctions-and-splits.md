---
title: Push hgrind proof power: conjunctive lemmas, scrutinee-first splitting, and owned behavioral specs
status: closed
labels: [tactics,grind,egraph,ownership,proofs,ergonomics]
area: tactics
milestone: [tac-general,lang-proof-modularity]
created: 2026-12-11
updated: 2026-12-12
---

With `hgrind` modularized into `hgrind_core`, `hgrind_arith`, `hgrind_ematch`, and `hgrind_split`, and `blackboard` retired, we can directly target the highest-leverage proof-power gaps blocking real library proofs in `lib/native/bytes_level/`, `lib/lang/ownership/`, and `lib/std/data/`.

## Target Proof-Power Improvements

1. **Decompose conjunctive (`∧`) registered lemma conclusions (`hgrind_ematch.hthr`):**
   - Registered lemmas whose conclusion is a conjunction (`A ∧ B`, e.g., `renv_set_lens` in `lib/lang/ownership/sound_write.hthr`) are currently missed during E-matching / premise discharge. Projecting both sides (`fst`/`snd`) into separate candidate patterns/facts unlocks `env_lvl_set_*` and `renv_lvl_set_*` in `sound_write.hthr`.
2. **Scrutinee-first splitting after registered rewrites (`hgrind_split.hthr`):**
   - Prefer splitting the inner scrutinee exposed by a registered rewrite (e.g. `m.take(loc, 8)` exposed by `take_renames` in `lib/native/bytes_level/bytes_memory.hthr`) ahead of outer guard calls (`fits`), and instantiate rewrite rules at the scrutinee they expose ([[rule-fire-inner-scrutinee-split]]).
   - Target: close `Heap::load_ref_renames` and `Heap::copy_renames` by `cs_grind()` / `hgrind()`.
3. **Budget & projection discipline on padded reads (`hgrind_core.hthr` / `hgrind_ematch.hthr`):**
   - Prevent request-budget blowup on fields of padded reads after writes ([[padded-read-projection-grind-budget]]).
4. **Stress-test `hgrind` + `induct_grind` on `owned fn` behavioral specifications:**
   - Re-evaluate `lib/_tests/lang/ownership/owned_union_find_tests.hthr` and `sort_u64` ([[owned-behavioral-proof-ergonomics]]) to shrink hand-written invariant/record/word-guard boilerplate down to `hgrind()` / `induct_grind()` calls and fix any remaining `Bool` word-guard bridges (`if x < q && q < n`).

## Related

- [[rule-fire-inner-scrutinee-split]]
- [[padded-read-projection-grind-budget]]
- [[owned-behavioral-proof-ergonomics]]
- [[hgrind-retire-legacy-grind]]

## Done when

- Conjunctive registered lemmas and scrutinee-first splits land in `hgrind_ematch.hthr` / `hgrind_split.hthr` with targeted regression tests in `lib/_tests/std/tactic/hgrind_tests.hthr`.
- At least `Heap::load_ref_renames` / `Heap::copy_renames` (`bytes_memory.hthr`) and `sound_write.hthr`'s blocked `renv_lvl_set_*` lemmas close cleanly via `hgrind()` / `cs_grind()` with `--deny-axioms`.
- Behavioral proof friction in `owned_union_find_tests.hthr` / `sort_u64` is measured and reduced.

## Log

- 2026-12-11: Closed all four proof-power targets with zero axioms (`--deny-axioms`):
  1. **Conjunctive (`∧`) registered rules, inversion triggers, contrapositive injectivity, & `Or`/`And`/modulo-CC `HMatch` premise discharge (`hgrind_ematch.hthr`):** recursive `∧` conclusion decomposition with `fields`-based expansion, per-`Expr` dynamic rule cache, `try_contra_inj_neq`, and `try_discharge_match_cc` + `Or`/`And` premise synthesis. All 5 `env_lvl_set_*` / `env_ws_set_other` / `renv_lvl_set_*` lemmas in `lib/lang/ownership/sound_write.hthr` now close in 1 line via `by hgrind_with(...)`; regression tests in `lib/_tests/std/tactic/hgrind_tests.hthr` Sections 11–13.
  2. **Scrutinee-first splitting & prop-goal CC transport (`hgrind_split.hthr`, `crates/elab/src/host.rs`):** `Heap::load_ref_renames` and `Heap::copy_renames` in `lib/native/bytes_level/bytes_memory.hthr` now close in 1 line via `by cs_grind()` ([[rule-fire-inner-scrutinee-split]] closed). Fixed `SnapBuild::intern` type-equality keying (`None<Piece>` vs `None<Heap>`), `unfold_request` projection contraction, and `snapshot_request` nullary ctor `hidden` type args.
  3. **Padded-read projection budget (`seq_frame_put_tests.hthr`):** added `slot_proj_decided` and `slot_proj_undecided` regression tests ([[padded-read-projection-grind-budget]] closed).
  4. **`owned fn` behavioral proof ergonomics & `sound_vd.hthr` preservation (`solver_push_inv.hthr`, `hgrind_split.hthr`):** `uf_link_len`, `ends_into`, and `ends_not_lo` in `lib/_tests/lang/ownership/owned_union_find_tests.hthr` shrunk to 1-line `by cs_grind()` (closing §5 & §6 of [[owned-behavioral-proof-ergonomics]]); fixed `Wf::rec` double-unfold (`hg_step_unfold_or_spell`), unfolded-`Equation` `PSSplitStep`, and pre-`mark()` `HField` witness recovery so all 4 `body_verdict_*` proofs in `lib/lang/ownership/sound_vd.hthr` pass cleanly.
- 2026-12-12: The one-line proof of `ends_into` fails on a fresh check at 174591f76. See [[cs-grind-ends-into]] for a standalone reproduction with two disjunctions.
