# Core kernel and iterative verified bootstrap

Status: **design and tracking doc, 2026-12-05** (read on `ff887a5b0`).
Owner issue: `issues/core-kernel-bootstrap.md`.

## 0. Goal and problem

Heather's main gap is **trust**. `crates/kernel/src/` is ~51.9k LOC of Rust
carrying both a rich theory (4-layer DeLaM, a 65-branch mutual code recursor,
inductives and codata, strict equality) and heavy operational acceleration
(environment machine, `NatRun` + probe classification, `BitRun` + bit
transducers, δ-lazy conversion with `Passed` spines, `ClosedPairs`, `lockstep`
spellings, `bounds` memo, deep-term worklists, compact vector spellings).
`heather-coq` was meant to cover metatheory, but it drifted from the actual
structure and was never a match for the optimized implementation.

This document tracks an **iterative, multi-root bootstrap architecture** that
replaces "audit 52k LOC of optimized Rust" with a chain of small, verifiable
steps:

1. Start from a **tiny, layer-free core kernel `K0`** (in Rust, with a twin
   or re-verification path in Lean/Rocq).
2. Separate **metatheory** (consistency of a small declarative specification
   `Spec`) from **implementation soundness** (an executable fast checker only
   accepts `Spec`-derivable declarations).
3. Climb via a **minimal verified x86-64 bootstrap compiler `C0`** and a small
   first native checker `K0.5` until we have a fast, verified native checker
   able to check the full optimizing `lib/native/` compiler (~148k LOC) and the
   full Heather-in-Heather kernel `K_full`.

---

## 1. Settled decisions (2026-12-05)

- **Fragment of `K0`: Option A — layer-free MLTT + `Wf` (no modal layers).**
  `K0` omits `□`, `box`, `letbox`, `CtxPi`, `TyPi`, `ΠΠ`, and the 65-branch
  code recursor (`rec.rs`), as well as all operational accelerations.
  - Why: keeps `K0` small (~1.5k–2.5k LOC), aligns 1-to-1 with `crates/export/`
    so Lean 4 and Rocq can independently recheck everything `K0` checks, and
    covers what the bootstrap proofs actually use (neither `lib/kernel_model/`
    nor `lib/native/` uses modal code recursion).
- **Starting point: `K0` first, with a Lean counterpart in view.**
  Build `K0` as a minimal, standalone checker (and explore a Lean
  implementation / metatheory alongside `crates/export/`), then climb upward.

---

## 2. Separating the two trust questions

Real soundness bugs in proof assistants overwhelmingly live in implementation
machinery (de Bruijn shifts, cache invalidation, acceleration classifiers, η
shortcuts), not in the core declarative typing rules. Splitting the problem
cleanly avoids both drift and Gödelian roadblocks:

1. **Implementation soundness (provable inside `K0` / Lean without a universe
   bump):**
   State the declarative typing and conversion rules of Heather as a small,
   human-auditable inductive predicate `Derivable_Spec(Ψ, d)`. Prove for an
   executable checker `check_fast`:
   $$\forall d,\; \mathsf{check\_fast}(d) = \mathsf{true} \implies \mathsf{Derivable\_Spec}(d)$$
   Because this is relative to `Derivable_Spec` (not `Con(Spec)`), it is not
   blocked by Gödel's second incompleteness theorem. This generalizes the
   pattern already started in `docs/kernel/kernel-model-design.md` (and
   `issues/definitional-inversion-domain-model.md` for inversion/subject
   reduction without normalization).
2. **Theory soundness and conservativity (against `Spec` only):**
   Metatheory (consistency, normalization, logical relations in Lean or
   `heather-coq`) targets the small declarative `Spec`, never the optimized
   checker. Adding optimizations to `K_full` does not touch `Spec` or its
   metatheory.

### Classification of Heather's features relative to `K0`

| Kind | Features in `crates/kernel` | Strength vs. `K0` | How justified in the climb |
|---|---|---|---|
| Purely operational | `Eval`/`Val`, `NatRun`, probe classifier, `ContextProgram`, `BitRun`, transducers, δ-lazy, `Passed`, `eta_before_unfolding`, `ClosedPairs`, `lockstep`, `bounds.rs`, deep worklists, lazy global offsets, typed congruence | None (same theory) | Soundness theorem `check_fast(d) = true → Derivable_Spec(d)` |
| Syntactic spellings / macros | `NatLit`, `VecLit`, `VecItems`, checked spellings (`app@`, `pair@`, `fst@`, `snd@`, …) | None | Desugar (`⌊·⌋` / chain unfolding) before or inside `K0` |
| Conservative / definable formers | `Vec`, `Fin`, `DVec`, `sEq` (no `transp`), `sEmpty`, layer-indexed global defs δ | None | Syntactic translation / conservativity proof into core rules |
| Standard inductive / coinductive | `Wf`, `IWf`, `M` (indexed codata) | Standard predicative inductive/coinductive | `Wf` in `K0` (or translated via `W` / native inductives in Lean); `IWf`/`M` in `Spec` with standard models |
| Modal DeLaM | 4 layers `v < c < p < m`, `CtxPi`, `TyPi`, `□`/`box`/`letbox`, `ΠΠ`, 65-branch code recursor | Heather-specific | Declarative rules in `Spec` (checkable by `K0.5`/`K_full` via soundness w.r.t. `Spec`); metatheory via logical-relations model on `Spec` |

---

## 3. The bootstrap ladder

| Rung | Artifact | Trusted / checked by | Role |
|---|---|---|---|
| **0** | **`K0` (Rust)** + **Lean checker / `crates/export/`** | Human audit (~1.5k–2.5k LOC) + cross-checking across independent implementations/languages (Rust, Lean, Rocq) | Tiny, naive checker for the layer-free core fragment. No accelerations, no modal layer. |
| **0b** | **Declarative `Spec`** (in layer-free Heather and/or Lean) | Checked by `K0` + Lean | Clean inductive specification of Heather's typing & conversion judgments (first layer-free, then full DeLaM). |
| **1** | **Micro-compiler `C0`** + **First fast checker `K0.5`** (both written in layer-free Heather) | Proofs checked by `K0` + Lean (`crates/export/`) | `C0` compiles a tiny first-order IR to a ~15–20 instruction x86-64 subset (no regalloc, no ITrees/codata, flat bump memory). `K0.5` is a small environment-machine + sharing checker in `C0`'s IR, proved sound w.r.t. `Spec`. |
| **1→2** | **Verified native binary of `K0.5`** | `K0` (and Lean) checks `C0(K0.5) = bytes` (per-function, using binary words) | Bridges logic to x86-64 execution without trusting `crates/kernel` or `lib/native/`. Only the tiny ~20-instruction x86-64 spec is added to the TCB. |
| **2** | **Full Heather-in-Heather kernel `K_full`** + **Full `lib/native/` compiler** | Checked by native `K0.5` (fast enough for real workloads) | `K_full` implements full DeLaM + 65-branch rec + `NatRun` + `BitRun` + transducers, proved sound w.r.t. `Spec`, and compiled to optimized x86-64 by `lib/native/`. |
| **3** | **Self-check & cross-check** | `K_full` checks itself; outputs compared against `K0.5` and Rust `crates/kernel` | Diverse verification / double-checking loop; optimizations in `K_full` are promoted from tested to proven. |

---

## 4. `K0` design and implementation (`crates/core-kernel`)

Status: **implemented and sweeping real library modules (2026-12-05)** on branch
`core-kernel-bootstrap` (`crates/core-kernel`, ~2,620 LOC pure `std` Rust,
**zero runtime dependencies**, `#![forbid(unsafe_code)]`).

### 4.1 Fragment and simplifications

`K0` collapses Heather's layer-free Tarski calculus into one Russell-style
`Expr` sort with closed `u64` levels (`Sort(l) : Sort(l + 1)`, non-cumulative)
and absolute constant indices (`Const(u32)` — always closed, never shifted):

- **Core**: `Var`, `Const`, `Sort`, `Pi`/`Lam`/`App` (β, η),
  `Sigma`/`Pair`/`Fst`/`Snd` (β, η), `Unit^l`/`Triv^l` (η),
  `Empty^l`/`ElimEmpty`, `Sum`/`Inl`/`Inr`/`Case`,
  `Nat`/`Zero`/`NatLit(u64)`/`Succ`/`ElimNat`, `Id`/`Refl`/`J` (no K),
  `W`/`Sup`/`ElimW`, `Wf^l`/`Supf^l`/`ElimWf`.
- **Irrelevant / strict formers**: `SEq`/`SRefl` (no eliminator),
  `SEmpty^l`/`ElimSEmpty`, `Squash`/`MkSquash`/`ElimSquash`/`UnsquashEmpty`.
- **Derived, not primitive**: `Vec`, `Fin`, and `nth` are NOT primitives in
  `K0` — they are pure `ElimNat` helpers (`expr::mk_vec`, `expr::mk_fin`,
  `expr::mk_nth`). Because `Sort(l)` is a term in Russell style, `ElimNat` into
  `Sort(l)` reproduces `Vec(T; 0) ⇝ Unit^l`, `Vec(T; S k) ⇝ Σ(_:T). Vec(T; k)`,
  and neutral comparison at open `k` verbatim.
- **Minimal syntactic sugar**: `Node::NatLit(u64)` (~30 lines total across the
  crate: O(1) comparison of two literals, 1-step peel under `ElimNat` and
  against `Succ`) avoids unary expansion of Heather's 32-bit nominal type tags
  `Tag_D = sEq(Nat; hash; hash)`. Checked spellings (`PairAt`/`InlAt`/`InrAt`,
  `VecLit`, `VecItems`) are erased by the untrusted bridge before reaching `K0`.
- **Zero accelerations**: plain substitution `whnf` (iterative outer loop),
  plain type-directed `is_def_eq` with a ~25-line δ-lazy same-head rendezvous
  (unfolding higher-index / newer `Const` first). No `NatRun`, `BitRun`,
  transducers, environment machines, closure memos, or `bounds` caches.

### 4.2 Wire format (`.k0`), hash-consing, cone pruning, and CLI

`crates/core-kernel/src/wire.rs` defines a line-oriented acyclic DAG format
parsed identically by Rust `K0`, Lean 4 `K0`, and future `K0.5`:

```text
k0 1
n <tag> <args...>          # node 0, 1, 2, ... (children must be < current id)
...
d <name> <ty_id> <body_id|->
```

- **Untrusted structural hash-consing in `wire::encode`**: deduplicates
  identical bottom-up node lines across all declarations, shrinking `.k0`
  certificates ~5× (`std_list.k0`: 3.1 MB → 632 KB) and maximizing `Rc::ptr_eq`
  hits after `decode` at zero TCB cost.
- **Untrusted cone pruning (`wire::prune`)**: restricts a declaration sequence
  to the transitive dependency cone of target theorems, renumbering `Const`
  indices densely (`kernel_model.k0`: 4,441 decls / 41.2 MB → 242 decls /
  431 KB).
- **Hardening**: `decode` enforces `MAX_WIRE_DEPTH = 2048` before building deep
  `Rc<Node>` trees (preventing `Drop` stack overflow on adversarial `.k0`
  files), and `Budget` enforces `DEFAULT_MAX_DEPTH = 1024` across `whnf`,
  `conv`, and `infer`. `subst.rs` preserves DAG sharing via
  `map_children_if_changed`, cutting `kernel_model.k0` check time from 0.65s to
  0.24s.
- **Standalone CLI**: `crates/core-kernel/src/bin/k0_check.rs` (zero
  dependencies) checks `.k0` files directly (`--fuel`, `--strict`,
  `--print-verified`).

### 4.3 Sound fuel-skipping and Rust vs. Lean 4 cross-check results

`check_env` checks declarations `0..N` in order with a per-declaration step
budget (`CheckConfig { fuel_per_decl, allow_axioms }`, default
`allow_axioms = false`):

- A declaration exceeding `fuel_per_decl` is marked `SkippedFuel` and its slot
  stays `None` (never admitted as an axiom).
- Any later declaration transitively mentioning a skipped/rejected slot is
  marked `SkippedDependsOn(...)` and never checked.
- `crates/core-kernel/tests/core_tests.rs` (9 tests) pins substitution laws,
  β/ι/η, `Wf` open-tuple children η, `Sigma` δ-head chasing before η,
  wire/runtime depth limits, structural hash-consing, cone pruning,
  fuel-skipping poison propagation, and 7 negative soundness controls.

Real Heather certificates round-tripped through `.k0` and verified with
`allow_axioms = false` by **both** Rust `k0_check` and Lean 4 `k0_lean`
(100% identical `--print-verified` output on all seven `--strict` certificates):

| Certificate | Source / formers exercised | Decls | Wire | Rust `k0_check` | Lean 4 `k0_lean` |
|---|---|---:|---:|---|---|
| `std_list.k0` | `lib/std/data/list.hthr` (full closure: `Nat`, `Bool`, `Option`, `Pair`, `List`/`Wf`, `SEq`) | 870 | 632 KB | **870/870** (0.14s) | **870/870** (0.21s) |
| `kernel_model.k0` | `lib/kernel_model/kernel_runs.hthr` pruned to all 5 headline theorems | 242 | 431 KB | **242/242** (0.13s) | **242/242** (0.63s) |
| `std_itree.k0` | `lib/std/itree/itree.hthr` pruned to `bind_ret_r`, `bind_assoc`, `map_id` (tier-2 `W`) | 15 | 141 KB | **15/15** (4.37s) | **15/15** (1.16s) |
| `std_world.k0` | `lib/std/core/world.hthr` pruned to `Squash::exit`, `Trunc::exit_dec` (`Squash`, `UnsquashEmpty`) | 18 | 2.7 KB | **18/18** (0.01s) | **18/18** (0.01s) |
| `std_semiring.k0` | `lib/std/algebra/semiring.hthr` pruned to `Semiring::mul_sum_l`, `Ring::neg_mul_neg`, `Ring::int_cast_mul` | 37 | 46 KB | **37/37** (0.10s) | **37/37** (0.06s) |
| `std_utf8.k0` | `lib/std/text/utf8.hthr` pruned to `decode_step`, `encode_2_of` (bitvectors + `2^11 = 2048` iterative `Nat` conv) | 155 | 55 KB | **155/155** (0.02s) | **155/155** (0.05s) |
| `std_x86_64_asm_runs.k0` | `lib/std/arch/x86_64/x86_64_asm_runs.hthr` pruned to `Site::runs_jump`, `Test::jcc_reads`, `ConditionCode::negate_holds` | 851 | 391 KB | **851/851** (0.11s) | **851/851** (0.28s) |
| `std_itree` (unpruned, 500k fuel) | Full `itree.hthr` closure | 3,415 | 3.0 MB | 3,361 ok, 0 rej (18.3s) | 3,356 ok, 0 rej (8.2s) |
| `std_creal` (unpruned, 200k fuel) | Full `creal.hthr` real-number tower (`SEmpty`, `Squash`, `Rat`, `CReal`) | 6,449 | 5.9 MB | **5,600 ok**, 0 rej (10.9s) | **5,600 ok**, 0 rej (77.4s) |

**Real bugs/gaps caught by cross-checking:**
1. Running `K0` with `allow_axioms = false` immediately caught that
   `crates/elab/src/declarations.rs` (`lift_proved`) was discarding the proof
   bodies of 39 anonymous lifted sub-proofs (`aux`) even when
   `keep_proofs_for_export` was enabled, causing `crates/export` to emit them
   as axioms. Fixed in `1a9555379`.
2. Sweeping `lib/std/text/utf8.hthr` caught that `encode_2_of` (`2^11 = 2048`)
   and `encode_3_of` (`2^16 = 65536`) hit Rust `K0`'s `DEFAULT_MAX_DEPTH = 1024`
   while `k0_lean` verified them cleanly, because `conv.rs` and `check.rs`
   recursed one stack frame per `Succ` peel. Making `Node::Nat` conversion in
   `conv.rs` and `Node::Succ` inference in `check.rs` tail-iterative resolved
   both in O(1) stack depth and restored exact parity (`250/266` at 5M fuel,
   `258/266` at 50M fuel, 0 rejected, with only `decode_char_encode_width`
   soundly fuel-skipped on `0x110000`).

### 4.4 Lean 4 `K0` twin (`crates/core-kernel/lean/`)

Implemented a complete Lean 4 twin of `K0` (~1,609 LOC total, zero external
dependencies, compiles to native `k0_lean` via `lake build`):

- **100% total (`termination_by fuel`, zero `partial`, zero `sorry`)**:
  `whnf`, `infer`, `inferSort`, `check`, `isDefEqTy`, `isDefEq`,
  `tryMeetBeforeEta`, `reduceForEq`, and `eqNeutral` thread linear fuel via
  `FuelRes α fuel := Except Error (α × { r : Nat // r ≤ fuel })` where the
  `r ≤ fuel` `Prop` erases completely at runtime.
- Reads the exact same `.k0` wire format (`CoreKernel/Wire.lean`, enforcing
  `maxWireDepth = 2048`) and matches Rust `k0_check` declaration-for-declaration
  across `std_list.k0`, `kernel_model.k0`, `std_itree.k0`, and `std_world.k0`.
- Because every checker function is total in Lean's logic, declarative `Spec`
  and soundness proofs (`checkEnv` verified ⇒ `HasType` in `Spec`) can target
  `CoreKernel` directly with no rewrite.

### 4.5 Known issues and sharp edges (tracked)

- **Resolved (2026-12-05) — Unmetered DAG-to-tree expansion in `subst`/`lift`**:
  Previously, unpruned `std_creal.k0` (6,449 decls, 200k fuel) blew past 120s
  in Rust `k0_check` due to unmetered `subst`/`lift` walks over shared proof
  DAGs. Fixed by:
  1. Carrying an O(1) `loose_bvars: u32` strict upper bound on `Expr` (proved
     sound by `CoreKernel.Spec.lift_noop` / `substAt_noop` in Lean), skipping
     closed and untouched sub-DAGs in O(1);
  2. Adding a dedicated `Budget.subst_fuel = fuel * 64` open-node visit budget
     in `lift_b`/`subst_at_b` (using 8-byte niche-optimized `Option<Expr>`
     recursion so `subst` stays fast while keeping total CPU strictly
     `O(fuel)` even on adversarial 40-deep diamond DAGs, covered by
     `metered_subst_prevents_dag_blowup_and_wf_guards_u64_max`);
  3. Adding O(1) `same_leaf` short-circuits in `conv.rs` matching `Check.lean`.
  Result on release `k0_check`: unpruned `std_creal.k0` (200k fuel) drops from
  >120s (killed) to **10.94s** (5,600 verified, 0 rejected — exact verified
  count match with `k0_lean` at 7.1× its speed); unpruned `std_itree.k0` (500k
  fuel) drops from 26.6s (3,352 verified) to **18.26s** (3,361 verified);
  `std_list.k0` (0.25s, 870/870), `kernel_model.k0` (0.23s, 242/242),
  `std_world.k0` (0.007s, 18/18), pruned `std_itree.k0` (2.78s, 15/15).
- **`infer` inside `eq_neutral` for irrelevant eliminators**: `ElimSEmpty`,
  `ElimSquash`, and `UnsquashEmpty` call `infer` on their scrutinees during
  neutral congruence to recover their type/level. Sound, but could re-walk
  large proof terms if they appear hot in neutral positions.
- **`NatLit` width cap**: `K0` caps `NatLit` at `u64` to avoid pulling
  arbitrary-precision arithmetic into the TCB. Any layer-free module using
  literals > `u64::MAX` is safely refused at the bridge.
- **No pointer-equality shortcut in Lean 4 `K0` yet**: `CoreKernel/Check.lean`
  uses `sameLeaf` (O(1) leaf equality) rather than `withPtrEq`.

### 4.6 Mechanized `Spec`, confluence, conservativity, metatheory, and checker soundness (`CoreKernel/Spec/`)

Added a 9,679-LOC mechanized specification, confluence, conservativity,
metatheory, and checker soundness suite in
`crates/core-kernel/lean/CoreKernel/Spec/` targeting the exact executable Lean 4
`K0` twin — **zero `sorry`, zero warnings, zero extra axioms** (audited via
`#print axioms`: all 26 headline theorems depend only on Lean's standard
`[propext, Classical.choice, Quot.sound]`):

| Module | LOC | What it proves |
|---|---:|---|
| `CoreKernel/Spec/Reduction.lean` | 468 | Declarative `Step` / `Reduces`; unconditional `unfoldHeadOnce_sound` and `whnf_sound` (all 11 redex rules); derived `Vec`/`Fin` reduction laws (`mkVec_zero_reduces`, `mkFin_zero_reduces`, `mkFin_succ_reduces`). |
| `CoreKernel/Spec/NatLitConservativity.lean` | 289 | Syntactic desugaring `desugar : Expr → Expr` (`natLit n ↦ succ^n zero`); proves `desugar_natLitFree`, commutation with `lift`/`subst`/`subst2`/`subst3`/`mkVec`/`mkFin`/`mkNth`, `desugar_step`, `desugar_reduces`, and `desugar_whnf_sound`. |
| `CoreKernel/Spec/Declarative.lean` | 638 | Human-auditable mutual inductive `HasType` (all 38 AST forms) and `DefEq` (β/ι/δ, `natLit` equations, `Unit`/`Pi`/`Sigma` η, `SEq`/`SEmpty`/`Squash` irrelevance, full congruences); proves `reduces_to_defEq`, full typing & conversion conservativity `desugar_hasType` / `desugar_defEq`, and `natLit_empty_conservative` (`NatLit` adds zero logical strength). |
| `CoreKernel/Spec/DeBruijn.lean` | 840 | `looseBvars : Expr → Nat` (mirror of Rust's `node_loose_bvars`) and `EnvClosed`; unconditional `lift_noop` / `substAt_noop` (formally proving Rust's O(1) `loose_bvars` short-circuit sound); full unconditional `lift`/`substAt` algebra (`lift_lift`, `lift_lift_comm`, `lift_substAt_le`/`ge`, `substAt_lift_same`/`ge`/`var`, `substAt_substAt`), discharging all 5 de Bruijn laws (`etaCancel`, `substLift3Var2`, `liftComposeW`, `liftComposeWf`, `substLift1`); derived-former (`mkVec`/`mkFin`/`mkNth`) and `Step`/`Reduces` equivariance under `EnvClosed`. |
| `CoreKernel/Spec/Metatheory.lean` | 1,585 | Unconditional free-variable scoping (`hasType_looseBvars`); generalized weakening & lift-congruence (`weaken_hasType`, `weaken_defEq`, discharging `weaken`, `weakenUnder1`, `liftCong`, `liftUnder1Cong`); context conversion (`ctxConv_hasType`, `ctxConv_defEq`); generalized substitution typing & fixed-value body-congruence (`substAt_hasType`, `substAt_defEq`, `subst3_hasType`); `extCtx_empty`; `EnvWellTyped` and `EnvWellTyped.envClosed`. |
| `CoreKernel/Spec/Confluence.lean` | 1,077 | Full unconditional βιδ Church-Rosser confluence for `K0` via parallel reduction (`ParRed`, all 38 constructors + all β/ι/δ/`natLit` redexes) and Takahashi's complete development (`dev`): proves `parRed_lift`, `parRed_substAt`, `parRed_triangle`, `parRed_diamond`, `parRedStar_confluence`, `convPar_churchRosser`, `reduces_confluence`, head-preservation for every type former, and unconditional βιδ type-former injectivity & disjointness (`convPar_sort_inj`..`convPar_wf_inj`, `convPar_sort_ne_pi`). |
| `CoreKernel/Spec/Soundness.lean` | 4,196 | **Part 1 (unconditional, zero hypotheses)**: `checkEnv_sizes`, `checkEnv_non_accepted_absent` (sound fuel-skipping), `checkEnv_no_axioms`, and `checkEnv_accepted_verified`. **Part 2 (relative to minimal 13-field semantic `SoundnessMeta env`)**: full 38-constructor unconditional `HasType` inversion (`hasType_inv`), proved `envClosed`, `typeUniqueness`, `subjectReduction_step` (all 26 `Step` rules including `iotaW`/`iotaWf`) and `subjectReduction`, mechanized typing of all three derived formers (`hasType_mkVec`, `hasType_mkFin`, `hasType_mkNth`), `subst2Cong`, strong-induction soundness of all 10 mutually recursive functions in `Check.lean` (`isDefEqTy_sound`, `isDefEq_sound`, `eqNeutral_sound`, `inferSort_sound`, `check_sound`, `infer_sound`, `checkDecl_sound`), `checkDecl_closed`, and `infer_desugar_sound` / `checkDecl_desugar_sound`. |
| `CoreKernel/Spec/SEqConservativity.lean` | 586 | Unconditional syntactic conservativity of `SEq` / `SRefl` / `sEqIrr` via `elimSEq` (`SEq T a b ↦ Squash (Id T a b)`, `SRefl T a ↦ MkSquash (Id T a a) (Refl T a)`, `sEqIrr ↦ squashIrr`) with **zero `SoundnessMeta` hypotheses**: proves `elimSEq_hasType`, `elimSEq_defEq`, `sEq_empty_conservative`, combined `NatLit`+`SEq` conservativity (`pureExpr := elimSEq ∘ desugar`, `natLit_sEq_conservative`), and end-to-end `checkDecl_pure_sound`. |

**Two subtle edge cases caught by the proofs:**
1. Proving `hasType_mkVec` caught that `Wf(u64::MAX, ...)` synthesized
   `mkVec(u64::MAX, ...)` whose `ElimNat` motive `Sort(u64::MAX)` has no
   successor sort under 64-bit levels. Added the `l == u64::MAX` /
   `LevelOverflow` guard in both `crates/core-kernel/src/check.rs` and
   `CoreKernel/Check.lean` (plus `HasType.wf`/`HasType.supf`).
2. Discharging the de Bruijn and weakening laws surfaced that `UInt32`-wrapping
   `lift`/`substAt` in `CoreKernel/Subst.lean` could wrap on terms with binder
   nesting $\ge 2^{32}$, making unrestricted weakening mathematically false for
   `UInt32` indices. Switched `CoreKernel.Expr.var`, `lift`, and `substAt` in
   Lean to `Nat` (retaining `parseU32` validation in `Wire.lean` for identical
   wire acceptance; Lean small `Nat`s remain unboxed immediates), eliminating
   wraparound and making all de Bruijn algebra and structural metatheory
   unconditional.

**Minimal semantic `SoundnessMeta env` (shrunk from 27 → 14 → 13 fields)**:
All 15 structural/syntactic premises, `envClosed`, `typeUniqueness`, and
`subjectReduction` are now mechanized theorems. `SoundnessMeta env` isolates
only the 13 genuine semantic metatheory premises: `envWellTyped` (maintained
inductively by `checkDecl_sound`), `validity`, single-argument `substValCong`,
and the 10 type-former injectivities under full typed `DefEq` (including η and
proof-irrelevance: `sortInj`, `piInj`..`sEmptyInj`), whose untyped βιδ
counterparts are proved unconditionally in `Confluence.lean`.

---

## 5. `C0` micro-compiler sketch (for Rung 1, kept intentionally tiny)

To avoid needing `lib/native/`'s ~148k LOC just to get the first trusted x86-64
binary, `C0` trades all code quality for proof simplicity:

- **Source IR**: minimal first-order structured language over 64-bit words + a
  single flat pre-allocated byte/word array (bump allocation in `.bss` / one
  fixed `mmap`, no GC).
- **Codegen**: zero register allocation — every local variable lives at a fixed
  stack slot `[rbp - 8*i]`, expressions use 2–3 fixed scratch registers (`rax`,
  `rcx`, `rdx`). The state invariant between IR and x86-64 is essentially
  `mem[rbp - 8*(i+1)] = locals[i]` plus heap agreement.
- **Target x86-64 subset**: ~15–20 instructions (`mov`, `add`, `sub`, `and`,
  `or`, `xor`, `shl`, `shr`, `cmp`, `jcc`, `jmp`, `call`, `ret`, `push`, `pop`,
  `syscall` for `read`/`write`/`exit`) + a fixed ~120-byte static ELF64 header.
- **Per-function compilation + tiny verified linker**: compiles each function of
  `K0.5` independently so `K0` never reduces a huge whole-program term at once.
  Target size: ~2k–4k LOC of layer-free Heather including soundness proof.

---

## 6. What already exists in the repo

- **Kernel model in Heather (`lib/kernel_model/`)**:
  `docs/kernel/kernel-model-design.md`, `issues/kernel-model.md`. Already proves
  probe soundness (`hih-km-probe`) and affine/synchronous `NatRun` fold adequacy
  (`hih-km-runs`), and exports cleanly to Lean.
- **Layer-free export to Lean & Rocq (`crates/export/`)**:
  `docs/library/export-fragment-design.md`, `issues/heather-proof-export.md`.
  Exports layer-free Ψ declarations (including `Wf` as native Lean/Rocq
  inductives) and rechecks them via `scripts/export-recheck`.
- **Reference substitution rewriter (`crates/kernel/src/reduce.rs`)** and
  **differential conversion oracle (`conv::oracle`)**: already serves as the
  in-tree reference semantics for `crates/kernel`.
- **Definitional inversion without normalization**:
  `issues/definitional-inversion-domain-model.md` (`docs/surveys/definitional-inversion-survey.md`),
  showing how former injectivity and subject reduction can be proved inside
  Heather without hitting the Gödel barrier.

---

## 7. Open questions and next steps

### Immediate next steps (Rung 0)

1. **Pin down `K0`'s exact former set and wire format**:
   - Measure what fraction of `lib/std/` and `lib/kernel_model/` checks under a
     minimal layer-free former set (`Π`, `Σ`, `Unit`, `Empty`, `+`, `Nat`, `Id`,
     `W`, `Vec`/`Fin`/`Wf`, `sEq`/`sEmpty`, `Ty`/`El`, δ) with fuel-skipping.
   - Design the small binary/S-expr declaration format shared between Rust `K0`,
     Lean `K0`, and future `K0.5`, emitted from Heather's Ψ (reusing `⌊·⌋` from
     `crates/export` / `crates/kernel`).
2. **Prototype Rust `K0`** (a small standalone crate, e.g. `crates/core-kernel`,
   with zero dependency on `crates/kernel`'s evaluator/conversion/caches):
   - Target ~1.5k–2.5k LOC, no `unsafe`, minimal dependencies.
   - Run it across `lib/std/` and `lib/kernel_model/` with fuel-skipping and
     measure pass rate, skipped-by-fuel declarations, and runtime.
3. **Survey & prototype Lean side**:
   - Check existing Lean formalizations of type checkers / metatheory
     (Lean4Lean, etc.) for reusable idioms (representation of binders, fuel vs.
     well-founded checking, conversion soundness).
   - Write a Lean twin of `K0` reading the same wire format and/or start
     formalizing `Spec` + conservativity lemmas for Heather's extra rules.

### Later milestones (tracked here until spun out)

- **Rung 0b**: Declarative `Spec` of layer-free (then full DeLaM) Heather, plus
  conservativity proofs for eliminable rules (`Vec`/`Fin`/`DVec`, `sEq`,
  `sEmpty`, checked spellings, δ).
- **Rung 1**: `C0` micro-compiler + 20-instruction x86-64 semantics + `K0.5`
  checker in layer-free Heather, checked by Rust `K0` and Lean.
- **Rung 2–3**: Native `K0.5` checking `lib/native/` and `K_full`; promotion of
  `crates/kernel`'s remaining accelerations (`BitRun`, transducers, δ-lazy)
  from nightly differential checks to proven theorems.

---

## 8. Log

- **2026-12-05**: Initial design and tracking doc created. Settled on Option A
  (layer-free `K0`, aligning with `crates/export/`) and starting with `K0` (Rust
  + Lean investigation) before climbing to `C0` / `K0.5` / `K_full`.
- **2026-12-05**: Implemented standalone `crates/core-kernel` (`K0`, ~2,620 LOC
  pure `std`, zero dependencies, Russell `Expr` sort, `Vec`/`Fin`/`nth` derived
  from `ElimNat`, `.k0` DAG wire format, sound fuel-skipping). Verified 870/870
  declarations in `lib/std/data/list.hthr` and 4,401/4,441 declarations in
  `lib/kernel_model/kernel_runs.hthr` (0 axioms, 0 rejected, all 5 headline
  kernel-model theorems verified). Caught and fixed an `elab` bug where 39
  anonymous lifted sub-proofs (`aux`) were omitted from `export_proofs`.
- **2026-12-05**: Hardened Rust `K0` (wire depth cap `MAX_WIRE_DEPTH = 2048`,
  runtime `Budget` depth limit, `Sigma`/`Pi` newer-head chase before η,
  sharing-preserving `subst.rs`, structural hash-consing + cone pruning in
  `wire.rs`, standalone `k0_check` CLI) and built a 100%-total Lean 4 `K0` twin
  (`crates/core-kernel/lean/`, 1,609 LOC, zero `partial`/`sorry`). Verified
  100% identical `--strict` output between Rust `k0_check` and Lean 4 `k0_lean`
  on `std_list.k0` (870/870), `kernel_model.k0` (242/242), `std_itree.k0`
  (15/15, tier-2 `W`), and `std_world.k0` (18/18, `Squash`/`UnsquashEmpty`);
  Lean 4 also checked 5,549/6,449 decls of unpruned `std_creal.k0` (0 rejected).
  Documented remaining sharp edges (§4.5).
- **2026-12-05**: Added declarative `Spec`, full `NatLit` conservativity, and
  mechanized soundness proofs in `crates/core-kernel/lean/CoreKernel/Spec/`
  (`Reduction.lean`, `NatLitConservativity.lean`, `Declarative.lean`,
  `Soundness.lean`; 4,612 LOC total, zero `sorry`, zero warnings, audited to
  depend only on `[propext, Classical.choice, Quot.sound]`). Proved
  unconditional `whnf_sound`, `unfoldHeadOnce_sound`, `desugar_hasType` /
  `desugar_defEq` / `natLit_empty_conservative`, unconditional `checkEnv`
  sound fuel-skipping & no-axiom invariants, and strong-induction soundness of
  all 10 checker functions in `Check.lean` relative to `SoundnessMeta`. Caught
  and fixed a `u64::MAX` level-overflow edge case in `Wf`/`Supf` across both
  Rust `K0` and Lean `K0` (`scripts/test -p heather-core-kernel` 13/13 green;
  `k0_lean --strict` verified on all 4 certificates).
- **2026-12-05**: Resolved the Rust `K0` shared-DAG perf cliff (`loose_bvars`
  O(1) short-circuit, separate `Budget.subst_fuel = fuel * 64` with 8-byte
  `Option<Expr>` recursion, `same_leaf` fast-paths in `conv.rs`): unpruned
  `std_creal.k0` (200k fuel) dropped from >120s (killed) to **10.94s** (5,600
  verified, matching `k0_lean` at 7.1× its speed) and 40-deep diamond DAG DoS
  tests halt in <1ms (`scripts/test -p heather-core-kernel` 14/14 green). In
  Lean 4, switched `Expr.var`/`lift`/`substAt` to `Nat` (eliminating `UInt32`
  wraparound while preserving `Wire.lean`'s `parseU32` validation), added
  `CoreKernel/Spec/{DeBruijn,Metatheory}.lean` (+2,378 LOC, total 7,348 LOC in
  `Spec/`), proved `hasType_mkFin`/`hasType_mkNth` and `checkDecl_closed`, and
  shrunk `SoundnessMeta` from **27 fields → 14 pure semantic fields** (44-job
  `lake build` green, zero `sorry`/warnings, `#print axioms` clean).
