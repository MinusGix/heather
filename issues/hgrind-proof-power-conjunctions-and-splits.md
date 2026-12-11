---
title: Push hgrind proof power: conjunctive lemmas, scrutinee-first splitting, and owned behavioral specs
status: open
labels: [tactics,grind,egraph,ownership,proofs,ergonomics]
area: tactics
milestone: [tac-general,lang-proof-modularity]
created: 2026-12-11
updated: 2026-12-11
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
