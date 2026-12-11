---
title: HGrind Phase 3 — generation-bounded E-matching, decided/guided case splits, and cs_grind replacement
status: closed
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

## Progress (Phase 3b landed — `cf3e26b66`)

- **Phase 3a + 3b landed (58/58 tests in `hgrind_tests.hthr`, 0 warnings, 0 axioms):**
  - Top-level fast-close (`refl`/exact local in 4–6 reqs) + structural decomposition (`True`, `→`/`∀`/`¬`, `∧`, `↔`, `∥P∥`, `Exists`).
  - Generation-bounded modulo-CC E-matching (`max_gen := 3`, `inst_budget := 48`) over `registered(GrindRule)` / `FrameRule` / `LensRule` + local `∀` equalities/guarded equalities, feeding minimal justified edges into CC.
  - CutSat-decided branch rewrites (`Nat::same`, `Nat::leb`, `BitVec::eq_bit`, `BitVec::unsigned_lt_bit`/`le_bit`, `Bool`/`Nat::le_dec` matches) without splitting, nested `Bool` match congruence modulo CC, record field projection beta-reduction, `List::len_update`/`len_replicate` frames, hidden-arg canonicalization, and bounded case splits (`split_depth := 3`).
  - Demand-driven CutSat (`cut_refs_for_snap_ext` + pruned certs + persistent `RuleCache`/`CutCtx`/`HGRefs`) and linear `O(N)` serialization (`hg_rev` / `hg_cs_serialize_rows`, replacing naive `O(N²)` `List::rev` for a 10–30× speedup).
  - **`heather probe` sweep across 6 `lib/std/data/*` files** (`--min-lines 1 --max-depth 0 --timeout-ms 5000 --max-requests 2000 --cache`):
    - **4-file core (`ring_buffer`, `slot_map`, `sparse_set`, `swiss_table`):** **52 wins** vs `cs_grind`'s **42 (+10)** in **51.4s** failure wall vs `cs_grind`'s **101.6s** (**2.0× faster than `cs_grind`**, **8.1× faster than Phase 3a**).
    - **6-file total:** **67 wins**, **52.45s** failure wall (**2.1× faster than `cs_grind`**, **8.6× faster than Phase 3a**), **0 timeouts** across 264 probed theorems, all 14 Phase 3a coverage gaps closed.
- **Cutover & retirement landed (`e76ad5474`, `38679c714`, `e40c042ec`, plus `blackboard.rs` deletion):**
  - Modularized `cutsat.hthr` into 5 files (`cutsat_solver`, `cutsat_refs`, `cutsat_reify`, `cutsat_diag`, `cutsat` facade) and `hgrind.hthr` into 5 files (`hgrind_core`, `hgrind_arith`, `hgrind_ematch`, `hgrind_split`, `hgrind` 39-LOC facade, zero shadowing).
  - Exported `cutsat` and `hgrind` cleanly from `lib/std/tactic/tactics.hthr`; made `hgrind_core` / `hgrind_arith` 100% `import … for tactics;`-clean (emitting only prelude/`logic`/`bool`/`nat` combinators).
  - Cut `cs_grind`, `cs_grind_with`, `push_inv`, and `induct_grind` over onto `hgrind` + `solver_mem` across all 30/30 in-scope production & test files.
  - **Deleted 9 obsolete Heather modules (5,276 LOC):** `blackboard.hthr`, `solver_{adt,bool,bv,coll,inj,lens,rules,seq}.hthr`.
  - **Deleted Rust `crates/elab/src/blackboard.rs` (~3,290 LOC total across `blackboard.rs`, `host.rs`, `rewrite/squash.rs`, `tactic.hthr` tag 48).**
- *(Remaining separate work: migrating `lib/std/tactic/grind.hthr` (3.4k LOC) once `Req::RingEq`, lazy `CoTree::obs` WHNF, `Defeq`-modulo near-E-matching, and `grind_by`/`grind_report` are bridged — tracked under `issues/grind-port.md`.)*

## Done when

- `by hgrind()` handles `registered(GrindRule)` / `LensRule` E-matching with
  generation bounds and zero-axiom proof replay.
- `by hgrind()` decides implied `if`/`match`/`le_dec` branches via CutSat and
  handles bounded case splits on genuine branch blockers.
- `heather probe` demonstrates `hgrind` closing real theorems across
  `lib/std/data/*` faster and with fewer RPCs than `cs_grind`.
