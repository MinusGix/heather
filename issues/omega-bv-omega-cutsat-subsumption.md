---
title: Subsume bv_omega and heavy omega into Heather cutsat, shrinking Rust omega to a minimal bootstrap core
status: closed
labels: [tactics,arith,solver,bitvec,omega,performance,heather-in-heather]
area: tactics
milestone: [tac-arith,tac-general]
created: 2026-12-11
updated: 2026-12-24
---

`crates/elab/src/` currently carries **22,128 LOC** of Rust arithmetic tactics:

- `omega_cert.rs` (9,208 LOC) — still emits, re-parses, and re-elaborates **source text** (`CertBody::Expr`) for logical splits, Rust CutSat certificates, and quotation fallback.
- `bv_term.rs` (3,923 LOC) + `bv_omega.rs` (2,585 LOC) — `bv_omega.rs` is a source-text generator that spawns inner `omega` sub-calls per add/sub/bound and re-elaborates generated source.
- `cutsat.rs` (1,511 LOC) + `cutsat_cert.rs` (483 LOC) — a second, duplicate Rust CutSat backend living inside `omega`.
- `linarith.rs` (2,153 LOC), `omega.rs` (1,300 LOC), `omega_term.rs` (581 LOC), `arithmetic.rs` (384 LOC).

Meanwhile, our Heather-in-Heather `cutsat` (`lib/std/tactic/cutsat*.hthr` + verified native `crates/linked` `cutsat_solve`) already runs natively, emits **direct kernel proof terms** (`cutsat_cert.hthr`) with zero source-text generation or re-elaboration, handles `Nat`/`Int`/`BitVec(w)`/`div`/`mod`/`≠`/divisibility, and provides differential $\mathbb{Z}$ vs `BitVec(w)` overflow diagnostics.

Rather than rewriting `omega` or `bv_omega` in Rust, the target architecture is **subsumption into Heather `cutsat`** beside a **small, fast, direct-term Rust bootstrap core** for modules below `cutsat` in the import graph (`nat`, `bitvec`, `list`, `tactic`, etc., until [[theory-modules-after-their-tactics]] lowers that floor further).

## 3-Stage Subsumption Roadmap

### Stage 1: Close Heather `cutsat` feature gaps & evaluate Rust CutSat boundary (DONE 2026-12-11)
All three Heather additions benefit `hgrind` and `cs_grind` immediately as well:
1. **User word-definition unfolding (`Unfold`)** (DONE): snapshot-deduplicated wave BFS (`unfold_waves`), `SMatch` beta/iota unfolding via `unfold`, `bitvec_nat::word_of_nat` + small-literal `bv_toNat_ofNat_small` reflection, witness-checked `SDvdCutW` / fused `SDvdEq0` / `SSubstDvd` steps, strict-root `db_set`, and balanced `HypTree` (`refute_tree`) for $O(M \log M)$ large-proof checking. Proves 40-doubling `dec_raise` (`7.5s`) and `dec_line_state_start` (`10.4s`) plus `dec_times256` and `dec_place` branch splits with zero axioms.
2. **First-class divisibility reflection (`d ∣ e`)** (DONE — closed [[cutsat-first-class-relations]]): reflects `Nat::Divides`, `Int::Divides`, `Nat::ModEq`, `Int::ModEq` (hypotheses, negations, and goals) directly into CutSat `CDvd` rows with `SDvdShrink`, `has_dvd_poly_mod`, and `find_dvd_clash`.
3. **`Bool`-guard / `max` / `min` / `Int::div`/`mod` / `∨` / `∧` / `→` / `SMatch(Bool)` splitting** (DONE): full decomposition and case splitting in `cutsat.hthr` with `focus`-aware snapshotting, `under` scope threading, cross-scope `same_snap_node` atom unification, and `SnapBuild::intern` typing fix in `crates/elab/src/host.rs`.
4. **Rust `crates/elab/src/cutsat.rs` deduplication boundary (DEFERRED to Stage 3)**: audit showed `crates/elab/src/cutsat.rs` has only two callers — `omega_cert.rs:6137` (requires `Contradiction` including Cooper splits + `Model`) and `counterexample.rs:979` (requires `Outcome::Model`). Since `heather_linked::cutsat::solve_buffer` currently returns only `Option<CutSatOut>` (no SAT model or Cooper splits), retiring Rust `cutsat.rs` is cleanest in Stage 3 alongside the Rust `omega` shrink (or once `cutsat_native` exports a SAT model).

### Stage 2: Subsume `bv_omega` (~6,500 LOC Rust retired)
Almost every `bv_omega` caller sits above `bitvec` and `tactic`.
- Route `bv_omega` goals (above the `cutsat` floor) to Heather `cutsat` + native `cutsat_solve`.
- Verify against the `decimal_line` probe set ([[bv-omega-check-cost]]) and all `lib/_tests/` + `lib/native/` + `lib/std/` `bv_omega` suites (`--deny-axioms`).
- Brings differential $\mathbb{Z}$ vs `BitVec(w)` overflow diagnostics to `bv_omega` automatically ([[tactics-differential-counterexample-diagnostics]] §2).
- Delete `crates/elab/src/bv_omega.rs` (2,585 LOC) and `crates/elab/src/bv_term.rs` (3,923 LOC).

### Stage 3: Shrink Rust `omega` to a minimal direct-term bootstrap core (~7k+ LOC Rust retired)
- Keep a small (~1.5k LOC), fast, direct-term (`CertBody::Direct`) Rust `omega` for modules below `cutsat` in the import graph and sub-millisecond `:= omega` default proof obligations.
- Route heavy/splitting `omega` goals above the floor through Heather `cutsat`, retiring `CertBody::Expr` source-text generation and the bulk of `crates/elab/src/omega_cert.rs`.
- Fix remaining bootstrap-core cliffs such as [[arith-default-reelaborates-atoms]].

## Related

- [[bv-omega-check-cost]]
- [[cutsat-first-class-relations]]
- [[tactics-differential-counterexample-diagnostics]]
- [[theory-modules-after-their-tactics]]
- [[certificates-as-terms]]
- [[arith-default-reelaborates-atoms]]
- [[perform-call-heaviest-declaration]]

## Done when

- Duplicate Rust `crates/elab/src/cutsat.rs` is deleted in favor of `crates/linked`'s `cutsat_solve`.
- `bv_omega.rs` and `bv_term.rs` are subsumed by Heather `cutsat` and deleted.
- Rust `omega` is reduced to a clean, zero-source-text direct-term bootstrap core, with all complex linear integer/BitVec arithmetic handled by Heather `cutsat`.

## Log

- 2026-12-12: Stage 2 routes bv_omega through the Heather CutSat tactic. Removed bv_omega.rs and bv_term.rs. The host retains the checking-position syntax, branch equations, memoization and diagnostics. The solver now preserves focused branches while gathering record facts, recognizes convertible nested calls, and avoids chasing upper bounds around strict cycles after eliminating modular rows. The arithmetic family passed 253 tests with one ignored. The decimal-line fixture, positive and negative overflow controls, and union-find proofs check. Stage 3 remains open for the ordinary omega bootstrap.
- 2026-12-12: All 73 files mentioning bv_omega under lib/_tests, lib/native and lib/std passed across the cached check runs with --expectations --deny-axioms and targeted reruns. The decimal-line probe passed. WordMap deletion now reuses slot and counter bounds explicitly. Runtime ports remains expensive, especially Bytes::port_count_clear_word (156 s on a cold declaration check).
- 2026-12-24: Closed: merged into [[omega-dark-grey-shadows]]. The Rust code it wanted to delete is gone; what is left is to connect the proved CutSat.
