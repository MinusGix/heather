# Tactic Framing, Reflection, and Compiled Heather Solvers

Status: **direction agreed by Minus 2026-12-05**. Extends
[`docs/metaprogramming/host-elaboration-interface-design.md`](../metaprogramming/host-elaboration-interface-design.md)
and [`docs/tactics/blackboard-solvers-design.md`](blackboard-solvers-design.md)
with the next layer of tactic ergonomics, proof-by-reflection, and native
dogfooding.

---

## 1. Where `Tac<A>` Stands Today

`lib/std/tactic/` already holds ~28k lines of Heather tactics (`grind.hthr`,
`omega.hthr`, `bv_decide.hthr`, `bitblast.hthr`, `ring.hthr`, `cast.hthr`,
`mono.hthr`, `blackboard.hthr`, `solver_*.hthr`, `lrat.hthr`), all running
safely over `Tac<A>` (`lib/std/tactic/tactic.hthr`) with zero TCB expansion.

What works well in `Tac<A>`:
- Opaque, scope-checked handles (`Handle`, `LocalRef`, `GlobalRef`);
- Rich reflection (`View`, `Spine`, `MatchInfo`, `Arms`, `Ctors`, `Fields`,
  `Cases`/`Close`, `Open`, `Assume`, `Defeq`, `Whnf`, `Lookup`);
- First-class structured failure notes (`Note`: `Tried`, `Under`, `At`);
- Testable inside Heather itself via pure request-tree interpreters (`refl`).

Four concrete bottlenecks remain when writing powerful, general decision
procedures in Heather:

1. **Chatty one-layer-at-a-time inspection (`View`).** Reading a 50-node
   formula pays 50+ Heather↔Rust host round-trips — the exact reason
   `crates/elab/src/blackboard.rs` had to drop into Rust for `Congruence`.
2. **Low-level `Expr` representation leaks into every tactic.** Every decision
   procedure currently has to cope with `View` vs `Spine` implicit-argument
   differences, `HField` vs projection `HGlobal`, manual binder scoping under
   `Open`/`Cases`, `let`-sharing, and spelling differences (`u64` vs
   `BitVec(64)`, `<=` vs `Nat::leb`).
3. **Proof-term construction vs proof-by-reflection.** Building large raw
   `App(Global(trans), …)` proof trees in Heather is tedious to write and
   expensive for the elaborator/kernel to re-check.
4. **Execution speed & `AsSource` escape hatches.** Pure-Heather tactics run
   in the interpreter today, and multi-declaration generators still fall back
   to `AsSource(text)` strings (`issues/generate-group-internal-references.md`,
   `issues/certificates-as-terms.md`).

---

## 2. The Four-Part Architecture Going Forward

### 2.1 Batched Goal `Snapshot` Request in `Tac`
Add a batched read request to `Tac` that returns a **hash-consed DAG snapshot**
of the goal and its locals (resolved `GlobalRef`s, types, normalized head forms,
and child node indices) in a **single host call**.
- Eliminates per-node round-trip overhead for Heather-native `blackboard`,
  `grind`, `simp`, `omega`, and `Wp` tactics.
- Keeps `Tac` completely sound and pure: handles inside the snapshot stay
  run-scoped and validated on re-entry.

### 2.2 Shared Reflection & `AtomTable` Kit (`lib/std/tactic/`)
Build one clean, reusable reification layer on top of `Snapshot` so authors of
decision procedures never wrestle with raw `Expr` or variable-representation
edge cases:
- **Canonical `AtomTable` (`AtomId = Nat`):** maps arbitrary Heather subterms
  (carrying implicits, typeclass dictionaries, local binders, record fields) to
  dense numbered atoms alongside an environment `env : Nat → T`.
- **Clean domain ASTs:** arithmetic (`LinExpr`), bitvectors (`BvExpr`),
  congruence/equality (`EqProblem`), byte spans (`SpanExpr`), and x86 weakest
  preconditions (`WpGoal`) are written over plain `AtomId`s — zero binder
  hygiene or `HField`/`HGlobal` branching inside the solver itself.
- **Registry integration (`registered(T)`):** finish wiring `registered(T)`
  across remaining tactics (`norm_num`, `cast`, `interval`, `simp`,
  `grind_using`; `issues/automation-lemma-registries.md`) so new user types
  extend automation without touching tactic internals.

### 2.3 Proof-by-Reflection & Compact Witnesses
Rather than synthesizing giant raw proof trees:
- A Heather decision procedure is **proved sound once**:
  `decide_sound : ∀ env ast, decide(ast) = True → denote(env, ast)`
  (or checks a compact certificate such as LRAT, CutSat, or a proof forest:
  `check_sound : ∀ env ast cert, check(ast, cert) = True → denote(env, ast)`).
- Closing a goal emits **one small proof term** applying `decide_sound` /
  `check_sound` over the reified AST — simultaneously giving **proved tactic
  correctness**, **dramatically simpler tactic code**, and **fast kernel
  checking** (pairing with `issues/certificates-as-terms.md`).

### 2.4 Compiling Heather Tactics Natively (The Dogfooding Flywheel)
The long-term target is to move core tactic engines (`grind`/`EGraph`, `simp`,
`omega`/CutSat, `bv_decide`/bit-blasting, `Wp`) **into Heather** — even if
initially slower in the interpreter — so we can:
1. **Prove properties of the tactics themselves** (soundness, termination,
   completeness on their fragment, valid counterexample extraction).
2. **Compile their hot data structures natively through Heather's own
   `bytes_level` compiler + optimizer into `crates/linked`** (following the
   same pattern already proven by `uf_find`/`uf_union`, `sha256_*`, and
   `scan_token*`), dogfooding Heather's compiler and optimizer on real
   high-performance solver workloads until compiled Heather tactics rival or
   beat hand-written Rust/LLVM.

#### Bootstrap & Dependency Ordering
Compiling tactics that are used to build the compiler creates an apparent
bootstrap cycle, which resolves cleanly the same way `crates/linked` already
handles the lexer and SHA-256:
- **Stage A (Bootstrap / Interpreter):** Every Heather tactic runs directly via
  `crates/run` (or falls back to an existing Rust fast-path oracle when
  available) with zero dependency on `crates/linked`.
- **Stage B (Native Drop-in Replacement):** Once a solver core (e.g.
  `EGraph` — whose soundness `add_den`/`ematch_at` is already zero-axiom proved
  in Heather — or `CutSat` / `LRAT`) is compiled via `owned fn` → `bytes_level`
  → `crates/linked/generated/*.s` with its `EndToEnd` certificate, the host
  dispatches to the linked native binary behind the exact same pure-Heather
  interface.
- **Stage C (Re-generation):** `scripts/linked` regenerates the checked-in `.s`
  artifacts using the previous working binary (bootstrap), keeping the kernel
  check 100% independent of how fast the tactic ran.
