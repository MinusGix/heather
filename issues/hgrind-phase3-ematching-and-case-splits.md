---
title: HGrind Phase 3 — generation-bounded E-matching, decided/guided case splits, and cs_grind replacement
status: open
labels: [tactics,grind,egraph,cutsat]
area: tactics
milestone: [tac-general]
created: 2026-12-09
updated: 2026-12-09
---

HGrind Phases 1–2 (`lib/std/tactic/hgrind.hthr`, `lib/native/solver/cc_native.hthr`,
`lib/native/solver/cutsat_native.hthr`) give us certified native x86-64
proof-producing Congruence Closure + CutSat coupled by MBTC and congruence
modulo `∥P∥` over a single `goal_snapshot()` DAG.

Today `by hgrind()` is still **ground EUF + LIA only**, so it cannot yet replace
`by cs_grind()` / `blackboard.rs` on real data-structure or compiler proofs.
Phase 3 closes that gap:

1. **Generation-bounded E-matching over `registered(T)` + local `∀` hyps:**
   - Index `GrindRule` / `LensRule` (and local universally quantified hypotheses)
     by head symbol and pattern shape against the CC e-graph.
   - Track term generation (`gen = 0` for initial goal/hyp terms, `gen + 1` on
     rule instantiation) with a hard `max_gen` cap so E-matching is
     order-independent and never enters 3,000-request interpreter loops.
   - Replay only the rule instantiations actually referenced by the minimal
     Nieuwenhuis–Oliveras `explain` proof path.

2. **Decided branch rewrites & model-guided case splits:**
   - Query CutSat to directly decide `if` / `match` / `le_dec` / `lt_dec` /
     `Nat::same` / `BitVec::unsigned_lt_bit` scrutinees when constraints already
     imply one branch, rewriting without branching.
   - When a genuine split is required (e.g., `wrap_add` `head + offset < cap`,
     `put`/`get` index equality `i = j ∨ i ≠ j`), perform bounded case splits
     guided by active match/rule blockers rather than blind enumeration.

3. **Progressive `cs_grind` / `blackboard.rs` retirement & `heather probe` sweep:**
   - Wire `hgrind` (or a feature-flagged `HEATHER_SOLVER=hgrind` path) and sweep
     `lib/std/data/*` and `lib/native/bytes_level/*` to verify wall-time,
     memory, and proof-compression gains over the 10-solver interpreted
     `blackboard.hthr`.

## Related

- [[cutsat-bitvec-and-nat-sub-reification]]
- [[grind-port]]
- [[automation-lemma-registries]]
- [[tactics-differential-counterexample-diagnostics]]

## Done when

- `by hgrind()` handles `registered(GrindRule)` / `LensRule` E-matching with
  generation bounds and zero-axiom proof replay.
- `by hgrind()` decides implied `if`/`match`/`le_dec` branches via CutSat and
  handles bounded case splits on genuine branch blockers.
- `heather probe` demonstrates `hgrind` closing real theorems across
  `lib/std/data/*` faster and with fewer RPCs than `cs_grind`.
