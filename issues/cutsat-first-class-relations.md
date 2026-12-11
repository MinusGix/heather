---
title: Reflect disequality and divisibility directly into CutSat
status: closed
labels: [proofs,elaboration,arithmetic,solver]
area: tactics
milestone: [tac-arith]
created: 2026-08-27
updated: 2026-12-11
closed: 2026-12-11
---

Make integer disequality and divisibility first-class reflected inputs instead
of obtaining them mainly through logical splitting or internal Cooper state.
Preserve written source evidence and deterministic atom sharing, then pass the
typed constraints directly to CutSat with structured model validation and
kernel reconstruction.

## Acceptance

- Ordinary source propositions for `≠` and divisibility reflect without an
  eager two-way logical split when CutSat supports them directly.
- Candidate models validate every reflected relation.
- Contradictions reconstruct through explicit witness/exclusion lemmas, with
  satisfiable mutations and unsupported forms returning structured state.

## What it assumes from elsewhere

- **[[cutsat-linear-integer-arithmetic]]** owns CutSat constraint semantics.
- **[[cutsat-reconstruction-completeness]]** owns proof replay for the resulting
  derivations.

## Log

- 2026-10-28: `≠` half landed: Omega's frontend reflects a context `x ≠ y` at Int (and Nat via `Int::ofnat_ne`) as `Relation::Ne` with evidence `omega::normalized_ne_value`, CutSat reads it via `assume_ne`, and the eager two-way split is skipped once CutSat has a model. Eight disequalities on one variable used to be 2⁸ Omega runs. Refusals print CutSat's integer model. Left: written divisibility `d ∣ e` and `¬(d ∣ e)` still go through the remainder (`mod`) reflection and the split; reflecting them as CutSat divisibility (`assume_dvd`) is what remains here.
- 2026-11-08: Related reader gap: [[omega-reads-min-max]] (max/min read as atoms).
- 2026-12-11: Completed first-class divisibility and congruence reflection (`Nat::Divides`, `Int::Divides`, `Nat::ModEq`, `Int::ModEq` — hypotheses, negations, and goals) directly in Heather `cutsat` (`lib/std/tactic/cutsat_cert.hthr`, `cutsat_refs.hthr`, `cutsat_reify.hthr`, `cutsat_solver.hthr`, `cutsat.hthr`). Added `SDvdShrink`, modular congruence deduplication (`has_dvd_poly_mod`), `find_dvd_clash`, negated-equality `find_ne_clash`, and witness-checked `SDvdCutW`/`SDvdEq0`/`SSubstDvd` certificate steps with zero axioms. Verified via `cutsat_tests.hthr` (Sections 22–25, 64 declarations + 10 expected refusals, `--deny-axioms`), `hgrind_tests.hthr`, `grind_tests.hthr`, `tactics_tests.hthr`, `bytes_memory.hthr`, `heather-elab-unit` (305/305), and `tactic_snapshot`/`tactic_host` (32/32).
