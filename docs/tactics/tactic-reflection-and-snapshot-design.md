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

---

## 3. What Landed (First Slice, 2026-12-05)

### 3.1 `Snapshot` (`lib/std/tactic/tactic.hthr`, `crates/elab/src/host.rs`)
`Snapshot(roots: List<Handle>, depth: Nat, budget: Nat)` answers
`Checked<SnapInfo>`: the goal's statement, its locals (as `Goal` lists them,
each with its type's node), the requested roots, and the nodes. The host
reads the DAG with its own `View` (and, for a call, `Spine`) in a loop on
its side of the protocol, so the tactic pays one request, not one per node
(`goal_snapshot()` is the default read).

- **Hash-consed by meaning.** Every handle met is interned by the scope and
  the term (or type) it stands for, compared with the kernel's α-equality
  (`SnapBuild::intern`, bucketed by a few layers of syntax shape). One term is
  one node wherever it occurs (the goal and a hypothesis stating it; a
  subterm under both sides), and two terms that differ only in an implicit
  argument are two nodes.
- **Normalised heads (`SHead`).** `View`'s `Head`, with a field read
  `SField(name)` (record first) whether the record registers a projection
  definition (`HGlobal` of `R::f`) or the read is inline (`HField`). A node
  past the depth or budget is `SCut`; one `View` declines on is `SOpaque`.
- **Explicit vs. implicit.** `args` are the children `View` lists (a call's
  written arguments); `hidden` are the spine's other arguments (type
  arguments, dictionaries), matched in order.
- **Children first.** Nodes are numbered in post-order, so every child's
  number is below its parent's: a reader can fold over `nodes` in order.
- **Sound by construction.** Each node carries its run-scoped `Handle`, which
  the host validates like any other on re-entry (`View`/`Spine` of an `SCut`
  node works); a generator's run, which has no goal, is refused.
- Tests: `crates/elab/tests/tactic_snapshot.rs` (fidelity against `View`,
  sharing, hidden arguments, field normalisation, budgets, one-request reads,
  the interpreted path, generator refusal) and
  `lib/_tests/std/tactic/reflect_kit_tests.hthr`.

### 3.2 The reflection kit (`lib/std/tactic/reflect_kit.hthr`)
- **Reading:** `SnapInfo::node`/`head_of`/`args_of`/`handle_of`,
  `SHead::is(g)`/`is_ctor(ty, c)` against `GlobalRef`s fetched once
  (`lookup_refs`), `one_arg`/`two_args`.
- **`AtomTable`:** dense `AtomId = Nat` by snapshot node (so by term), with
  each atom's handle; `env_expr` writes the atoms as the list `xs` of the
  environment `env_at(xs, d, i)`.
- **Proof by reflection:** `Decider<S, T>` (`denote`, `decide`, `sound`) and
  `Decider::close`; `reflect_close(kit, sound, args)` writes the one proof
  term `sound(args…, rfl)` whose last premise the kernel evaluates. A
  decider's `decide` may take the environment but must compute with the atoms
  neutral — it reads only atoms it fixed itself.

### 3.3 `by bool_taut()` (`lib/std/tactic/bool_taut.hthr`)
The first decider on the kit: an equation at `Bool` whose sides are built
from `&&`, `||`, `!`, `xor`, `same` and the constructors over atoms (any
other `Bool` subterm: calls with implicits, `Nat` tests, locals' applications,
terms under binders). `BExpr::check(n, env, l, r)` compares both sides at
all `2ⁿ` valuations of the atoms below `n`, overriding each atom it reads,
and `BExpr::check_sound` / `BExpr::sound` are proved with no axiom
(`eval_ext`, `set_agree`, `check_pick`). Before writing the proof the tactic
runs `BExpr::refute` itself and, for a non-tautology, fails with the
falsifying valuation as one note per atom. At most `bool_taut_atoms` (12)
atoms. Tests: `lib/_tests/std/tactic/bool_taut_tests.hthr`,
`bool_taut_import_tests.hthr` (through `import tactics;`).

### Native snapshot ordering

[The traversal](../../lib/native/solver/snapshot_native.hthr) is an
`owned fn` compiled and linked on x86-64 Linux. The host still interns
terms by scoped structural equality. It passes a flat graph of child
offsets to Heather with a virtual root for the target, locals and extra
roots. Each step consumes an edge or finishes a node. A parent link in
each visited header doubles as the traversal stack. The program emits a
postorder, visiting visible children before hidden ones, and uses fuel
equal to the number of nodes plus edges including the virtual root.

The [wrapper](../../crates/linked/src/snapshot.rs) checks the result
is a permutation. The portable traversal remains available on other
targets or if the native result is incomplete. `scripts/linked
--owned=snapshot_order --check` recompiles that export when its inputs
change and checks the generated wrappers. The compiler certificate
covers the emitted program and `SpecTotal` covers the preconditions.
[Independent tests](../../crates/linked/tests/snapshot_order.rs) compare
order with a recursive reference on every directed graph on three nodes,
including back edges, plus an iterative 65,536-node chain test.
The traversal is outside the trusted kernel.

[Pure snapshot queries](compositional-automation.md#planning-from-one-snapshot)
operate on the resulting graph. `SnapshotAt(target, roots, depth, budget)`
reads exactly those roots in the target scope. It returns the target and
root indices without attaching the outer goal's locals. The library
reconstructs the caller's local references with their weakened types.

### 3.4 Not yet
- `blackboard.hthr` and `grind` still read goals with per-node `View`;
  moving their initial read onto `Snapshot` + `AtomTable` is the next step,
  then a reflected linear or congruence decider written against the kit.
- `Snapshot` reads no binder bodies (a `Pi`'s or `λ`'s node lists its
  domain only); a tactic `Open`s one and snapshots the body as a root.
- `Expr` still has no constructor-as-term form, so the kit writes syntax
  through ordinary builder functions (`bx_atom`, `env_cons`, …).
