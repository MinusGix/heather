# Tactics Architecture (Heather vs Rust)

Last updated **2026-12-12**.

For *how to use* tactics when writing proofs, read [`docs/proof-guide.md`](../proof-guide.md).
This page maps the **implementation architecture** across `lib/std/tactic/`
(~28k lines of Heather) and `crates/elab/src/`.

---

## 1. Execution Model: Untrusted Tactics, Kernel-Checked Proofs

Every tactic — whether written in Heather (`Tac<A>`) or backed by a Rust fast
path — is **completely untrusted**: it produces a candidate proof term (`Expr`)
that the kernel checks against the goal.

- **Protocol (`lib/std/tactic/tactic.hthr`, `docs/metaprogramming/host-elaboration-interface-design.md`):**
  A Heather tactic is a request tree `Tac<A>` over run-scoped opaque handles
  (`Handle`, `LocalRef`, `GlobalRef`) interpreted by `crates/elab/src/host.rs`.
- **Registries (`docs/metaprogramming/registered-values-design.md`):**
  `register def x: T = e;` + `registered(T)` lets libraries extend tactics
  (`mono` via `MonoEntry`, `cs_grind` via `FrameRule`/`GrindRule`/`LensRule`)
  without modifying tactic source.

---

## 2. What Lives Where Today

| Tactic / Family | Heather (`lib/std/tactic/`) | Rust Fast-Path (`crates/elab/src/`) | Key Design Doc |
|---|---|---|---|
| **Scoped tactic quotation** | `quotation` matches scoped handles and snapshots | `registered/tactic_quote.rs` lowers `quote_pat` and `quote_term` | [Syntax and examples](compositional-automation.md#scoped-tactic-quotation) |
| **Pure snapshot planning** | `snapshot_query`, `solver_transition` | `host.rs` supplies scoped snapshots and calls the linked `snapshot_order` traversal | [Planning from one snapshot](compositional-automation.md#planning-from-one-snapshot) |
| **Local invariant preservation** | `proof_context`, `solver_transition`, `solver_frame`, `solver_push_inv` | Existing tactic request protocol | [Compositional automation](compositional-automation.md) |
| **Blackboard & `cs_grind` / `induct_grind`** | `blackboard.hthr` + 10 micro-solvers (`solver_adt`, `solver_bool`, `solver_bv`, `solver_coll`, `solver_induct`, `solver_inj`, `solver_laws`, `solver_lens`, `solver_mem`, `solver_push_inv`, `solver_rules`, `solver_seq`) | `blackboard.rs` (`Congruence` native E-graph + rewrite/split fast path), `function_induction.rs` | `blackboard-solvers-design.md`, `functional-induction-design.md` |
| **Congruence & E-matching (`grind`)** | `grind.hthr` (~3.3k LOC; `EGraph::add_den`/`ematch_at` zero-axiom proved) | `blackboard.rs` | `grind-design.md` |
| **Reflection & Batched Snapshot (`reflect_kit`, `bool_taut`)** | `tactic.hthr` (`Snapshot`), `reflect_kit.hthr` (`AtomTable`, `Decider`, `reflect_close`), `bool_taut.hthr` | `host.rs` (`SnapBuild::intern`) | `tactic-reflection-and-snapshot-design.md` |
| **Bitvector SAT (`bv_decide`)** | `bv_decide.hthr` (reads bare `borrow_sub_bit` & x86 `sub_flags`), `bitblast.hthr`, `bv_normalize.hthr`, `lrat.hthr` | `host/sat.rs` (SAT oracle returning LRAT certificates), `counterexample.rs` | `bv-decide-design.md` |
| **Linear & Word Arith (`omega`, `bv_omega`, `linarith`)** | `omega.hthr`, `bitvec_omega.hthr`, `linarith.hthr` | `omega.rs`, `cutsat.rs`, `cutsat_cert.rs`, `bv_omega.rs`, `linarith.rs`, `omega_cert.rs` | `bv-omega-design.md`, `certifying-arithmetic-substrate-design.md`, `linarith-design.md` |
| **Algebraic & Order (`ring`, `mono`, `norm_num`, `cast`, `interval`)** | `ring.hthr`, `mono.hthr`, `norm_num.hthr`, `norm_num_real.hthr`, `cast.hthr`, `interval_tactic.hthr` | `ring.rs` | `ring-normalization-design.md`, `monotonicity-tactic-design.md`, `numeral-normalisation-design.md` |
| **Rewriting & Structural (`simp`, `rewrite`, `cases h`, `calc`, `wlog`, `derive`)** | `simp.hthr`, `simp_laws.hthr`, `wlog.hthr`, `derive.hthr`, `set_tactic.hthr` | `rewrite.rs`, `hypothesis_cases.rs`, `goal_combinators.rs` | `simp-design.md`, `equation-rewrite-design.md`, `goal-combinators.md` |

---

## 3. Active Direction (`tactic-reflection-and-snapshot-design.md`)

1. **Batched `Snapshot` & `reflect_kit` (first slice landed, PR #926):** single-call hash-consed post-order DAG `Snapshot`, `AtomTable`, `Decider` proof-by-reflection, and `by bool_taut()`. Next: migrate `blackboard.hthr`/`grind` initial goal reads onto `Snapshot` and build reflected congruence/linear/`Wp` deciders (`issues/certificates-as-terms.md`).
3. **Compiling proved Heather tactic cores into `crates/linked`:** move hot
   solver cores (`EGraph`, `CutSat`, `SimpMatcher`, `Wp`) into proved Heather
   and compile them natively through `bytes_level` + our proved optimizer,
   dogfooding Heather's compiler on real solver workloads.
