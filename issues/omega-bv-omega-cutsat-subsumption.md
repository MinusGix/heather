---
title: Subsume bv_omega and heavy omega into Heather cutsat, shrinking Rust omega to a minimal bootstrap core
status: open
labels: [tactics,arith,solver,bitvec,omega,performance,heather-in-heather]
area: tactics
milestone: [tac-arith,tac-general]
created: 2026-12-11
updated: 2026-12-11
---

`crates/elab/src/` currently carries **22,128 LOC** of Rust arithmetic tactics:

- `omega_cert.rs` (9,208 LOC) — still emits, re-parses, and re-elaborates **source text** (`CertBody::Expr`) for logical splits, Rust CutSat certificates, and quotation fallback.
- `bv_term.rs` (3,923 LOC) + `bv_omega.rs` (2,585 LOC) — `bv_omega.rs` is a source-text generator that spawns inner `omega` sub-calls per add/sub/bound and re-elaborates generated source.
- `cutsat.rs` (1,511 LOC) + `cutsat_cert.rs` (483 LOC) — a second, duplicate Rust CutSat backend living inside `omega`.
- `linarith.rs` (2,153 LOC), `omega.rs` (1,300 LOC), `omega_term.rs` (581 LOC), `arithmetic.rs` (384 LOC).

Meanwhile, our Heather-in-Heather `cutsat` (`lib/std/tactic/cutsat*.hthr` + verified native `crates/linked` `cutsat_solve`) already runs natively, emits **direct kernel proof terms** (`cutsat_cert.hthr`) with zero source-text generation or re-elaboration, handles `Nat`/`Int`/`BitVec(w)`/`div`/`mod`/`≠`/divisibility, and provides differential $\mathbb{Z}$ vs `BitVec(w)` overflow diagnostics.

Rather than rewriting `omega` or `bv_omega` in Rust, the target architecture is **subsumption into Heather `cutsat`** beside a **small, fast, direct-term Rust bootstrap core** for modules below `cutsat` in the import graph (`nat`, `bitvec`, `list`, `tactic`, etc., until [[theory-modules-after-their-tactics]] lowers that floor further).

## 3-Stage Subsumption Roadmap

### Stage 1: Close Heather `cutsat` feature gaps & deduplicate Rust CutSat
All three additions benefit `hgrind` and `cs_grind` immediately as well:
1. **User word-definition unfolding (`Unfold`)**: let `cutsat_reify.hthr` unfold user `fn`s returning `BitVec(w)` (the `times256` / `raise` / `place` pattern in `decimal_line.hthr`) into `toNat` normal forms.
2. **First-class divisibility reflection (`d ∣ e`)**: reflect `d ∣ e` and `¬(d ∣ e)` directly into CutSat divisibility constraints ([[cutsat-first-class-relations]]).
3. **`Bool`-guard / `max` / `min` / `∨` splitting**: support local `Bool` guard unfolding and arithmetic case splits (`GuardRound`) cleanly inside `cutsat` (sharing the split discipline with `hgrind_split.hthr`).
4. **Delete duplicate Rust `crates/elab/src/cutsat.rs`**: route Rust `omega`'s CutSat fallback through `crates/linked`'s verified native `cutsat_solve` (retiring ~1,500 LOC of duplicate Rust solver).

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
