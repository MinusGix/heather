# Core kernel and iterative verified bootstrap

Status: **design and tracking doc, 2026-12-05** (read on `ff887a5b0`).

This is the design log: entries record what was believed when they were written, and figures and "unconditional"/"0 axioms" wording in older entries are not current claims. Current claims, with their hypotheses, are in [`trust-claims.md`](trust-claims.md); the 2026-12 corrections are in [`trust-audit-2026-12.md`](trust-audit-2026-12.md).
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
- **No arithmetic or run accelerations** (true of this entry's checker; it has since gained memo tables for substitution, weak head normal forms and inference, and a parallel driver, all in `crates/core-kernel/src/`): plain substitution `whnf` (iterative outer loop),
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
- **Standalone CLIs**:
  - `crates/core-kernel/src/bin/k0_check.rs` (zero dependencies) checks `.k0`
    files directly (`--fuel`, `--strict`, `--print-verified`).
  - `heather export-k0` (`crates/cli/src/export_k0.rs`) promotes the untrusted
    Ψ→`K0` bridge into a first-class CLI subcommand (`-L`, `--cache`, `--root`,
    `-o`, `--check`, `--strict`, `--fuel`, `--allow-refused`) while keeping
    `crates/core-kernel` strictly zero-dependency.

### 4.3 Sound fuel-skipping and Rust vs. Lean 4 cross-check results

`check_env` checks declarations `0..N` in order with a per-declaration step
budget (`CheckConfig { fuel_per_decl, allow_axioms }`, default
`allow_axioms = false`):

- A declaration exceeding `fuel_per_decl` is marked `SkippedFuel` and its slot
  stays `None` (never admitted as an axiom).
- Any later declaration transitively mentioning a skipped/rejected slot is
  marked `SkippedDependsOn(...)` and never checked.
- `crates/core-kernel/tests/core_tests.rs` (10 tests) pins substitution laws,
  β/ι/η, `Wf` open-tuple children η, `Sigma` δ-head chasing before η,
  wire/runtime depth limits, structural hash-consing, cone pruning,
  fuel-skipping poison propagation, metered `subst`, and 7 negative soundness
  controls.

Real Heather certificates round-tripped through `.k0` and verified with
`allow_axioms = false` by **both** Rust `k0_check` and Lean 4 `k0_lean`
(**100% identical `--print-verified` output across all 17 `--strict`
certificates**, 5M fuel on stdlib / 20M fuel on `C0`/`K0.5` in Lean):

| Certificate | Source / formers exercised | Decls | Wire | Rust `k0_check` | Lean 4 `k0_lean` |
|---|---|---:|---:|---|---|
| `std_list.k0` | `lib/std/data/list.hthr` (full closure: `Nat`, `Bool`, `Option`, `Pair`, `List`/`Wf`, `SEq`) | 870 | 632 KB | **870/870** (0.14s) | **870/870** (0.19s) |
| `kernel_model.k0` | `lib/kernel_model/kernel_runs.hthr` pruned to all 5 headline theorems | 242 | 431 KB | **242/242** (0.12s) | **242/242** (0.46s) |
| `std_itree.k0` | `lib/std/itree/itree.hthr` pruned to `bind_ret_r`, `bind_assoc`, `map_id` (tier-2 `W`) | 15 | 141 KB | **15/15** (0.63s) | **15/15** (0.41s) |
| `std_world.k0` | `lib/std/core/world.hthr` pruned to `Squash::exit`, `Trunc::exit_dec` (`Squash`, `UnsquashEmpty`) | 18 | 2.7 KB | **18/18** (0.01s) | **18/18** (0.01s) |
| `std_semiring.k0` | `lib/std/algebra/semiring.hthr` pruned to `Semiring::mul_sum_l`, `Ring::neg_mul_neg`, `Ring::int_cast_mul` | 37 | 46 KB | **37/37** (0.10s) | **37/37** (0.05s) |
| `std_utf8.k0` | `lib/std/text/utf8.hthr` pruned to `decode_step`, `encode_2_of` (bitvectors + `2^11 = 2048` iterative `Nat` conv) | 155 | 55 KB | **155/155** (0.02s) | **155/155** (0.04s) |
| `x86_64_full_branch.k0` | `lib/std/arch/x86_64/x86_64_asm_runs.hthr` pruned to `Site::runs_block`, `Site::runs_jump`, `Site::runs_branch` | 915 | 558 KB | **915/915** (0.14s) | **915/915** (0.30s) |
| `c0.k0` | `lib/c0/c0.hthr` (`compile_prog_sound`, `sample_abs_diff_sound`, 46 B machine code) | 755 | 526 KB | **755/755** (0.28s) | **755/755** (0.47s) |
| `c0_asm.k0` | `lib/c0/c0_asm.hthr` (`if_nz`, `while_nz`, `sample_branch_prog_runs` 34 B, `sample_sum_prog_runs` 51 B) | 1,244 | 1.02 MB | **1,244/1,244** (1.06s) | **1,244/1,244** (3.79s) |
| `c0_mem.k0` | `lib/c0/c0_mem.hthr` (`Load64`/`Store64`, `site_moves_c0_while_nz`, `sample_mem_inc_runs` 21 B, `sample_mem_sum_runs` 73 B) | 1,387 | 1.13 MB | **1,387/1,387** (0.92s) | **1,387/1,387** (3.63s) |
| `c0_call.k0` | `lib/c0/c0_call.hthr` (`CallTo`/`Ret`, O(1) `near_forward_small`/`c0_pop_at`, `sample_call_prog_moves` 62 B) | 1,336 | 1.03 MB | **1,336/1,336** (0.79s) | **1,336/1,336** (2.05s) |
| `k0_5_dag.k0` | `lib/c0/k0_5_dag.hthr` (K0.5 `.k0` DAG acyclicity validator: arithmetic + `Select` + `while` + loads + `CALL`/`RET`, 301 B) | 1,456 | 1.23 MB | **1,456/1,456** (1.34s) | **1,456/1,456** (4.87s) |
| `c0_ir.k0` | `lib/c0/c0_ir.hthr` (structured 10-construct `Cmd` IR + `CIndexedLoad` + $2^{31}$ B near jumps + `compile_cmd_sound`, 155 B demo) | 1,497 | 1.37 MB | **1,497/1,497** | **1,497/1,497** (`diff=0`, 18.6s) |
| `c0_func.k0` | `lib/c0/c0_func.hthr` (`FCmd` locals/calls + SysV AMD64 ABI + 27 B internal `C0` ABI `compile_c0_fn` + compositional `prog_len`) | 1,652 | 1.88 MB | **1,652/1,652** | **1,652/1,652** (`diff=0`, 12.7s) |
| `k0_5_arena.k0` | `lib/c0/k0_5_arena.hthr` (64-byte `.k0` 40-tag arena validator + `MAX_WIRE_DEPTH` + exact `loose_bvars`, 2,846 B native SysV fn) | 1,654 | 1.90 MB | **1,654/1,654** | **1,654/1,654** (`diff=0`, 21.4s) |
| `k0_5_whnf.k0` | `lib/c0/k0_5_whnf.hthr` (standalone SysV iterative `lift`/`subst_at`/`subst2` + β/ι/δ `whnf`, 23,730 B) | 1,721 | 2.00 MB | **1,721/1,721** | **1,721/1,721** (`diff=0`, 23.3s) |
| `k0_5_core.k0` | `lib/c0/k0_5_core.hthr` (11 `FCall`-able core fns: full 11-redex `whnf`, `subst_lift`/`subst2`/`subst3`, `mk_vec`/`mk_fin`/`mk_nth`, `lctx_lookup`, 21,923 B) | 645 | 323 KB | **645/645** | **645/645** (`diff=0`, 1.5s) |
| `k0_5_conv.k0` | `lib/c0/k0_5_conv.hthr` (8 `FCall`-able conversion fns: `is_def_eq_ty`, `is_def_eq` with `Unit`/`SEq`/`SEmpty`/`Squash` irrel + `Pi`/`Sigma` η + iterative `Nat`, `eq_neutral`, 37,284 B) | 659 | 385 KB | **659/659** | **659/659** (`diff=0`) |
| `k0_5_check.k0` | `lib/c0/k0_5_check.hthr` (6 `FCall`-able checker fns: `infer_sort`, `check`, 40-tag `infer`/`infer_hi`, O(1)-epoch DAG `check_deps`, sound fuel-skipping `check_env`, 28,094 B) | 643 | 344 KB | **643/643** | **643/643** (`diff=0`) |
| `k0_5_elf.k0` | `lib/c0/k0_5_elf.hthr` (complete self-checking static Linux x86-64 ELF64 `./k0_5`: 232 B 3-PHDR header + 1,727 B `_start` + `arena` + `core` + `conv` + `check` = **92,106 B**) | 1,052 | 1.03 MB | **1,052/1,052** | **1,052/1,052** (`diff=0`) |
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
- **No pointer-equality or cached `looseBvars` shortcut in Lean 4 `K0` yet**:
  `CoreKernel/Check.lean` uses `sameLeaf` only (no `withPtrEq` and no cached
  `looseBvars` bound on `Expr`), so `k0_lean` uses ~2–4× more wall time and
  needed 10M fuel on `c0::compile_stmt_gprs_sound` vs 5M in Rust `k0_check`.
- **Resolved (2026-12-06) — Bounded-universe logical consistency (`Empty`/`SEmpty` uninhabitedness)**:
  Added `CoreKernel/Spec/Consistency.lean` (3,143 LOC, zero Mathlib, zero
  `sorry`, zero custom axioms) building a self-contained Aczel `ZFSet.{4}`
  well-founded set-theoretic model with 4 cumulative Grothendieck universes
  (`U0 ∈' U1 ∈' U2 ∈' U3`) where `Empty` and `SEmpty` interpret literally to `∅`
  (no $\bot$), proving `empty_uninhabited`, `sEmpty_uninhabited`,
  `nat_zero_ne_succ`, and `sort_levels_distinct` for all bounded-level
  derivations (`HasTypeLe`, embedding into `Declarative.HasType`).
- **Resolved (2026-12-06) — Concrete x86-64 byte certification inside `K0`**:
  All 7 `C0` / `K0.5` x86-64 machine-code outputs (46 B `sample_abs_diff`, 34 B
  `sample_branch`, 51 B `sample_sum`, 21 B `sample_mem_inc`, 73 B
  `sample_mem_sum`, 62 B `sample_call`, and 301 B `k05_dag_acyclic`) now have
  closed `*_bytes_eq` proofs verified strictly by both Rust `k0_check` and Lean
  4 `k0_lean` (using O(1) `HexByte` `byte_from_fields` + piecewise
  `asm_code_step_hex`), removing untrusted `heather eval` from byte extraction.
- **Resolved (2026-12-06) — Lean `Spec/` build coupling**:
  Split `Ctx` / `Ctx.lookup` out of `CoreKernel/Check.lean` into
  `CoreKernel/Ctx.lean`, decoupling `Declarative.lean` and `Metatheory.lean`
  from `Check.lean` so edits to the executable checker only rebuild `Check` +
  `Soundness` + `SEqConservativity`.
- **Remaining TCB outside `checkEnv_sound`**:
  `Declarative.lean` (1,074 LOC, human-audited), `Wire.lean` (225 LOC, `.k0`
  parser) + `Main.lean` (CLI), and for `C0`/`K0.5` the x86-64 ISA spec in
  `lib/std/arch/x86_64/`.
- **Resolved (2026-12-06) — Rung 2 `C0` ABI/locals/calls + `K0.5` arena validator, `whnf` engine, and standalone static Linux ELF64 `./k0_5`**:
  1. Extended `lib/c0/c0_ir.hthr` with `CIndexedLoad` (`[base + idx*8]`) and built
     `lib/c0/c0_func.hthr` (`FCmd` IR with compact 5-byte `FSpill`/`FReload`
     locals, structured `FCall`, full System V AMD64 ABI `compile_sysv_fn` /
     `compile_sysv_entry_returns`, and compositional O(N) `prog_len` theorems).
  2. Built `lib/c0/k0_5_arena.hthr` (2,846 B native SysV function validating all
     40 `K0` constructors in 64-byte nodes, `MAX_WIRE_DEPTH`, and exact
     `loose_bvars` table) and `lib/c0/k0_5_whnf.hthr` (23,730 B unified SysV
     function for iterative `lift`/`subst_at`/`subst2` + β/ι/δ `whnf` over a
     bump-allocated 64-byte arena and double-ended work stack).
  3. Packaged `_start` Linux `SYSCALL` driver + `k0_5_arena_validate` +
     `k0_5_whnf` into a 27,497-byte standalone static Linux x86-64 ELF64 binary
     `./k0_5` (`lib/c0/k0_5_elf.hthr`, 3 PHDRs, 16 MiB RW BSS, zero libc).
     Strictly verified by BOTH Rust `k0_check` and Lean 4 `k0_lean` (`diff = 0`)
     and executed directly on Linux (101,605-node self-validation in 34.0 ms,
     negative exit codes `1`/`2`/`3`, live β-reduction and `ElimNat`+`subst2`,
     and `OutOfFuel` exit `11`).
- **Remaining `K0.5` work (Rung 2b)**:
  1. Native `is_def_eq` (with δ-lazy same-head rendezvous + η) + `infer`/`check`
     + `check_env` loop over the 64-byte arena, proved sound w.r.t. a layer-free
     Heather transcription of `Declarative.lean`.
  2. End-to-end `./k0_5` self-checking its own `.k0` proof certificate directly
     from raw `.k0` wire text.

### 4.6 Mechanized `Spec`, Scott $D_\infty$ domain model, definitional inversion, **unconditional** checker soundness, and **logical consistency** (`CoreKernel/Spec/`)

Added a **43,982-LOC** mechanized specification, domain model, definitional
inversion, conservativity, metatheory, **zero-hypothesis** checker soundness,
and **Aczel `ZFSet.{4}` logical consistency** suite in
`crates/core-kernel/lean/CoreKernel/Spec/` targeting the exact executable Lean 4
`K0` twin — **zero `sorry`, zero warnings, zero extra axioms** (65-job
`lake build` green; audited via `#print axioms`: every headline theorem depends
only on Lean's standard `[propext, Classical.choice, Quot.sound]`):

| Module | LOC | What it proves |
|---|---:|---|
| `CoreKernel/Spec/Reduction.lean` | 468 | Declarative `Step` / `Reduces`; unconditional `unfoldHeadOnce_sound` and `whnf_sound` (all 11 redex rules); derived `Vec`/`Fin` reduction laws. |
| `CoreKernel/Spec/NatLitConservativity.lean` | 289 | Syntactic desugaring `desugar : Expr → Expr` (`natLit n ↦ succ^n zero`), commutation with `lift`/`subst`/`mkVec`/`mkFin`/`mkNth`, `desugar_whnf_sound`. |
| `CoreKernel/Spec/Declarative.lean` | 1,074 | Human-auditable mutual typed specification (`CtxWF`, `HasType`, `DefEqTy`, `DefEq`, all 38 AST forms, β/ι/δ, `natLit`, `Unit`/`Pi`/`Sigma` η, `SEq`/`SEmpty`/`Squash` irrelevance); full `desugar_*` conservativity (`natLit_empty_conservative`). |
| `CoreKernel/Spec/DeBruijn.lean` | 840 | `looseBvars : Expr → Nat` (mirror of Rust's `node_loose_bvars`) and `EnvClosed`; unconditional `lift_noop` / `substAt_noop`; full `lift`/`substAt` algebra and derived-former equivariance. |
| `CoreKernel/Spec/Metatheory.lean` | 3,550 | Unconditional free-variable scoping, weakening, context conversion, `DefEq` regularity, `HasType` inversions, `DefEqTy`↔`DefEq` at `Sort l`, and full `substValCong` / `substCong` under `EnvClosed`. |
| `CoreKernel/Spec/Confluence.lean` | 1,077 | Full unconditional βιδ Church-Rosser confluence (`ParRed`, Takahashi complete development `dev`, `convPar_churchRosser`, `reduces_confluence`). |
| `CoreKernel/Spec/DomainModel.lean` | 9,198 | Total Scott $D_\infty$ inverse-limit domain model (`DInf`, finite approximations `D n`, continuous operations, DAG environment unfolding `deltaInf`); semantic evaluation soundness (`eval_sound_*`), explicit **non-vacuity / consistency** (`not_defEqTy_sort0_sort1`, `not_defEq_zero_succ_zero`), and all level-indexed injectivities (`defEqTy_sort_inj`, `defEqTy_empty_inj`, `defEqTy_sEmpty_inj`, `defEqTy_unit_inj`, `defEqTy_wf_level_inj`). |
| `CoreKernel/Spec/Inversion.lean` | 8,333 | Carneiro et al. staged logical relation over $D_\infty$ (`RelTy`, `RelTm`, `RelSubst`, closure under reduction/conversion/weakening, semantic type formers, head-discrimination/extraction). |
| `CoreKernel/Spec/Fundamental.lean` | 10,187 | DAG-ordered well-typed environments `EnvWF`; 3-way mutual Fundamental Lemma (`fund_hasType`, `fund_defEqTy`, `fund_defEq`); discharges all 7 structural type-former injectivities under full typed `DefEqTy` (`defEqTy_pi_inj`, `defEqTy_sigma_inj`, `defEqTy_sum_inj`, `defEqTy_id_inj`, `defEqTy_squash_inj`, `defEqTy_w_inj`, `defEqTy_wf_inj`). |
| `CoreKernel/Spec/Soundness.lean` | 5,097 | **Zero semantic metatheory axioms** (`SoundnessMeta` shrunk 27 → 14 → 13 → 1 field `envWF`, with `soundnessMeta_empty` witness); derives `validity`, `typeUniqueness`, `subjectReduction`, and all 10 checker-function soundness proofs (including upgraded `tryMeetLoop`). **Unconditional end-to-end `checkEnv` soundness with ZERO hypotheses**: `checkEnv_sound (decls : Array Decl) (cfg : CheckConfig := {}) : Fundamental.EnvWF (checkEnv decls cfg).env` and `checkEnv_wellTyped`. |
| `CoreKernel/Spec/SEqConservativity.lean` | 726 | Unconditional syntactic conservativity of `SEq`/`SRefl`/`sEqIrr` into `Squash (Id ...)`, combined `NatLit`+`SEq` conservativity (`natLit_sEq_conservative`), and `checkDecl_pure_sound`. |
| `CoreKernel/Spec/Consistency.lean` | 3,143 | Self-contained (zero Mathlib) Aczel `ZFSet.{4}` well-founded set-theoretic model with 4 Grothendieck universes (`U0 ∈' U1 ∈' U2 ∈' U3`, `Empty`/`SEmpty ↦ ∅`); proves `empty_uninhabited`, `sEmpty_uninhabited`, `nat_zero_ne_succ`, and `sort_levels_distinct` on bounded-universe derivations (`HasTypeLe`, embedding into `Declarative.HasType`). |

**Subtle bugs and edge cases caught by the proofs:**
1. Proving `hasType_mkVec` caught that `Wf(u64::MAX, ...)` synthesized
   `mkVec(u64::MAX, ...)` whose `ElimNat` motive `Sort(u64::MAX)` has no
   successor sort under 64-bit levels. Fixed across both Rust `K0` and Lean `K0`.
2. Discharging de Bruijn weakening surfaced `UInt32`-wrapping indices on
   depth $\ge 2^{32}$ in Lean `Subst.lean`; switched `Expr.var`/`lift`/`substAt`
   to `Nat` while preserving `Wire.lean`'s `parseU32` validation.
3. Auditing `Declarative.lean` caught that an **untyped** `DefEq` judgment
   collapsed to the universal relation via 4 independent routes (`unitEta`+`piEta`+
   untyped `congApp`/`betaApp`, untyped `congElimSquash`, and `squashIrr`+
   `iotaSquash`/`iotaUnsquashEmpty`); refactored `Declarative.lean` to full
   typed conversion (`CtxWF`, `HasType`, `DefEqTy`, `DefEq`) matching executable
   `Check.lean` and proved explicit non-vacuity (`Sort 0 ≢ Sort 1`,
   `0 ≢ 1 : Nat`) via the Scott $D_\infty$ domain model.

---

## 5. Rung 1–2b `C0` micro-compiler and complete self-checking native `K0.5` engine (`lib/c0/`)

Status: **implemented, strictly verified by BOTH Rust `k0_check` and Lean 4
`k0_lean` (zero axioms, `diff = 0`), AND executed natively on bare-metal Linux
x86-64 hardware to type-check 17 real `.k0` proof certificates (`15,743/15,743`
declarations) including self-type-checking its own `1,052`-declaration
`k0_5_elf.k0` certificate (2026-12-06)** (`lib/c0/`, **13,335 LOC** of 100%
layer-free Heather across 13 modules):

| Module | LOC | Role & verified x86-64 artifacts | Strict `K0` (Rust / Lean) |
|---|---:|---|---|
| `lib/c0/c0.hthr` | 926 | Straight-line 64-bit word IR (`S0..S7 ↦ R8..R15`, `Add`/`Sub`/`And`/`Or`/`Xor`/`Mul`, branchless `SelectEq`/`SelectLt`), `compile_prog_sound` against `ExecuteBlock` + `CanonicalBlockDecodes` + ABI preservation, O(1) `HexByte` certified byte codec, closed `sample_abs_diff` (**46 B**, `sample_abs_diff_bytes_eq`). | **758/758** (diff=0) |
| `lib/c0/c0_asm.hthr` | 833 | Structured short-branch `if_nz` and `while_nz` loops over `x86_64_asm::Prog` / `Site::Runs`, O(1) `sign_extend_nonneg_toNat` & `short_back_neg`, piecewise `asm_code_step_hex`; closed `sample_branch_prog` (**34 B**, `sample_branch_bytes_eq`) & looping `sample_sum_prog` (**51 B**, `sample_sum_bytes_eq`). | **1,302/1,302** (diff=0) |
| `lib/c0/c0_mem.hthr` | 687 | Flat 64-bit word loads/stores (`MOV r64, [base]` / `MOV [base], r64`) + composable `Site::Moves` loop combinator (`site_moves_c0_while_nz`); closed `sample_mem_inc_prog` (**21 B**, `sample_mem_inc_bytes_eq`) & pointer-walking array-sum `sample_mem_sum_prog` (**73 B**, `sample_mem_sum_bytes_eq`). | **1,445/1,445** (diff=0) |
| `lib/c0/c0_call.hthr` | 572 | Near `CALL rel32`/`RET` subroutines over `Stack<M>` (`Site::Returns`, `Site::moves_call`), O(1) algebraic `near_forward_small` & `c0_pop_at`; closed two-call multi-function `sample_call_prog` (**62 B**, `sample_call_bytes_eq`). | **1,393/1,393** (diff=0) |
| `lib/c0/k0_5_dag.hthr` | 680 | **First verified `K0.5` x86-64 component**: `.k0` DAG acyclicity validator exercising all 4 `C0` layers together, emitting **301 B** (`k05_dag_acyclic_bytes_eq` strictly certified in `K0`!). Validated its own **65,578-node** `k0_5_dag.k0` certificate on bare-metal x86-64 (`1` valid, `0` on injected cycle). | **1,518/1,518** (diff=0) |
| `lib/c0/c0_ir.hthr` | 1,666 | **Rung 2 structured `Cmd` compiler**: 10-construct recursive IR (`CNop`/`CStmt`/`CShiftImm`/`CShift`/`CLoad`/`CIndexedLoad`/`CStore`/`CSeq`/`CIfNz`/`CWhileNz`), O(1) algebraic 32-bit near jumps up to $2^{31}$ B (`near_forward_any` / `near_back_any`), monotonic automatic label allocation (`compile_cmd`), interval-disjointness algebra (`Outside`/`Inside`), ONE unified recursive WP soundness theorem (`compile_cmd_sound`), and closed in-place conditional-shift loop demo (`sample_ir_prog_runs`, **155 B**, live x86-64 CPU verified). | **1,497/1,497** (diff=0) |
| `lib/c0/c0_func.hthr` | 2,167 | **Rung 2/2b `FCmd` + SysV AMD64 & Internal `C0` ABI compiler**: compact 5-byte stack locals (`FSpill`/`FReload`), structured `FCall`, full SysV ABI wrapper (`compile_sysv_fn` / `compile_sysv_entry_returns`), lightweight 27 B internal ABI (`compile_c0_fn`, `prog_len_compile_c0_fn_step`), fast `c0_fast_nats_slice` byte extractor, and live `ctypes`-verified **200 B** `sample_sysv_prog`. | **1,652/1,652** (diff=0) |
| `lib/c0/k0_5_arena.hthr` | 294 | **Rung 2 `K0.5` 64-byte `.k0` arena validator**: validates all 40 `K0` constructors (`[tag, aux, c0..c3, depth, loose_bvars]`), `MAX_WIRE_DEPTH`, and exact `loose_bvars` table; **2,846 B** SysV native function (`k0_5_arena_returns`). Self-validated its own 99,413-node `.k0` certificate in **2.62 ms** (~38M nodes/s) on live x86-64 hardware. | **1,654/1,654** (diff=0) |
| `lib/c0/k0_5_whnf.hthr` | 1,022 | **Rung 2 standalone SysV `K0.5` `whnf` engine**: iterative `lift`/`subst_at`/`subst2` + β/ι/δ `whnf` (**23,730 B**, `k0_5_whnf_returns`), live x86-64 tested across β/δ/Σ/Sum/Id/`ElimNat`+`subst2`/`OutOfFuel`. | **1,721/1,721** (diff=0) |
| `lib/c0/k0_5_core.hthr` | 1,233 | **Rung 2b shared native `K0.5` core runtime**: 20-word `ctx` layout + 11 `FCall`-able internal C0 functions (**21,923 B**): `load_arena`, `alloc_node` (exact 40-tag `loose_bvars`), metered `subst_lift`/`subst2`/`subst3`, `mk_vec`/`mk_fin`/`mk_nth`, full 11-redex `whnf` (incl. `ElimSquash`/`UnsquashEmpty`/`ElimW`/`ElimWf`), and `lctx_lookup`. | **645/645** (diff=0) |
| `lib/c0/k0_5_conv.hthr` | 1,624 | **Rung 2b type-directed conversion engine**: 8 `FCall`-able functions (**37,284 B**) mirroring `conv.rs` 1-to-1: `same_leaf`, `delta_head`, `unfold_once`, unified `reduce_eq`, `is_def_eq_ty`, `is_def_eq` (`Unit`/`SEq`/`SEmpty`/`Squash` irrelevance, `Pi`/`Sigma` η, iterative `Nat` peel), and full `eq_neutral`/`eq_neutral_hi`. | **659/659** (diff=0) |
| `lib/c0/k0_5_check.hthr` | 1,237 | **Rung 2b 40-tag type checker & `check_env`**: 6 `FCall`-able functions (**28,094 B**) mirroring `check.rs` 1-to-1: `infer_sort`, `check`, `infer`/`infer_hi` (all 40 tags, `u64::MAX` guards, iterative `Succ`), O(1)-epoch DAG `check_deps`, and sound fuel-skipping + poison-propagating `check_env` with per-decl scratch arena reset. | **643/643** (diff=0) |
| `lib/c0/k0_5_elf.hthr` | 394 | **Rung 2b complete self-checking static Linux x86-64 ELF64 binary `./k0_5`**: 232 B 3-PHDR header (up to 1 MiB RX + RW stack + 512 MiB demand-paged zero BSS) + 1,727 B `_start` `SYSCALL` driver + `arena` + `core` + `conv` + `check` = **92,106 B** (`k0_5_elf_file_fits_1m`, `k0_5_elf_exit_contract`). Executed directly on bare-metal Linux: verified **17/17 real `.k0` certificates (`15,743/15,743` decls, 0 axioms)** including **self-type-checking its own 45,410-node, 1,052-decl `k0_5_elf.k0` certificate in 1.84s**! | **1,052/1,052** (diff=0) |

**Key `K0` conversion improvement unlocked by `C0`:**
Checking `MachineState<M>` proofs (1,100-field `Sigma` records) exposed that
`try_meet_before_eta` fell through to `Sigma` η-expansion on identical neutral
`Case`/`ElimWf` terms. Extending `try_meet_before_eta` (in both Rust `conv.rs`
and Lean `Check.lean`, proved sound in `Soundness.lean`) to unfold same-head
and neutral-vs-defined heads and attempt `eq_neutral` on non-`Lam`/non-`Pair`
neutrals before η unlocked `x86_64_asm_runs` (`Site::runs_block`/`runs_jump`/
`runs_branch`, 915/915 in 138ms), all 5 `C0`/`K0.5` modules, and cut
`std_itree.k0` check time 3.4× (4.37s → 0.63s Rust, 1.16s → 0.41s Lean).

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

### High-leverage quick wins (Rung 0 → Rung 1 polish) — **DONE (2026-12-06)**

1. **DONE — Split `Ctx` out of `CoreKernel/Check.lean`** into `CoreKernel/Ctx.lean`.
2. **DONE — Certify concrete emitted x86-64 bytes inside `K0`**: all 7
   `*_bytes_eq` theorems (46 B, 34 B, 51 B, 21 B, 73 B, 62 B, 301 B) verified
   strictly by both Rust `k0_check` and Lean 4 `k0_lean` (`diff = 0`).
3. **DONE — Bounded logical consistency in Lean (`CoreKernel/Spec/Consistency.lean`)**:
   self-contained Aczel `ZFSet.{4}` set-theoretic model proving
   `empty_uninhabited`, `sEmpty_uninhabited`, `nat_zero_ne_succ`, and
   `sort_levels_distinct` with zero extra axioms.
4. **DONE — Automated `scripts/k0-crosscheck`** (Rust `k0_check` ↔ Lean 4
   `k0_lean` parity runner). Optional follow-up: Lean `looseBvars` caching.

### Rung 1 → Rung 2 (`C0` upgrade & `K0.5` native binary)

1. **DONE (2026-12-06) — Structured `C0` `Cmd` + `FCmd` SysV AMD64 ABI compiler (`lib/c0/c0_ir.hthr`, `lib/c0/c0_func.hthr`)**:
   - `CIndexedLoad` (`[base + idx*8]`), compact 5-byte stack locals (`FSpill`/`FReload`), structured `FCall`, full System V AMD64 ABI wrapper (`compile_sysv_fn` / `compile_sysv_entry_returns`), and compositional O(N) `prog_len` theorems (`1,497/1,497` & `1,646/1,646` Rust↔Lean `diff = 0`).
2. **DONE (2026-12-06) — `K0.5` 64-byte arena validator + iterative `lift`/`subst_at`/`subst2` + β/ι/δ `whnf` engine (`lib/c0/k0_5_arena.hthr`, `lib/c0/k0_5_whnf.hthr`)**:
   - All 40 `K0` constructors, `MAX_WIRE_DEPTH`, exact `loose_bvars` table (`2,846 B`, `1,654/1,654` `diff = 0`), and iterative double-ended-stack `subst`/`lift`/`whnf` (`23,730 B`, `1,721/1,721` `diff = 0`).
3. **DONE (2026-12-06) — Rung 2b complete self-checking static Linux x86-64 ELF64 executable `./k0_5` (`lib/c0/k0_5_core.hthr`, `lib/c0/k0_5_conv.hthr`, `lib/c0/k0_5_check.hthr`, `lib/c0/k0_5_elf.hthr`)**:
   - **92,106-byte** standalone zero-libc static Linux ELF64 binary (`1,052/1,052` Rust↔Lean `diff = 0`, zero axioms), with 232 B 3-PHDR header (up to 1 MiB RX + 512 MiB demand-paged zero BSS), 1,727 B `_start` driver (modes: strict `check_env`, validate-only, WHNF-only, permissive `check_env`), and all 26 verified native functions (`k0_5_arena_validate` + 11 `core` + 8 `conv` + 6 `check`).
   - Executed directly on bare-metal Linux: strictly type-checked **17/17 real `.k0` proof certificates (`15,743/15,743` decls, 0 axioms)** — including **self-type-checking its own `45,410`-node, `1,052`-declaration `k0_5_elf.k0` certificate in `1.84s`** — plus all 4 negative soundness controls (ill-typed decl rejected, bodyless axiom refused/allowed, `OutOfFuel` + `SkippedDependsOn` poison propagation, `Sort(u64::MAX)` overflow rejected).
4. **Next (Rung 3)**:
   - Prove `K0.5`'s functional soundness w.r.t. a layer-free Heather transcription of `Declarative.lean` (closing the semantic gap between `K0.5`'s verified x86-64 execution and `K0`'s declarative typing judgment).
   - Native `K0.5` checking `lib/native/` and `K_full`; promotion of `crates/kernel`'s remaining accelerations (`BitRun`, transducers, δ-lazy) from nightly differential checks to proven theorems.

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
- **2026-12-05**: Landed all three parallel tracks — **unconditional zero-axiom
  Lean soundness**, standalone **`heather export-k0` CLI**, and **Rung 1 `C0`
  micro-compiler + first `K0.5` x86-64 component**:
  - **Lean 4 unconditional soundness (40,839 LOC in `CoreKernel/Spec/`)**: fixed
    the untyped-`DefEq` spec collapse bug by refactoring `Declarative.lean` to
    mutual typed conversion (`CtxWF`/`HasType`/`DefEqTy`/`DefEq`); built a total
    Scott $D_\infty$ domain model (`DomainModel.lean`, 9,198 LOC) proving
    non-vacuity (`Sort 0 ≢ Sort 1`, `0 ≢ 1 : Nat`) and all level injectivities;
    built Carneiro et al.'s staged logical relation (`Inversion.lean`, 8,333
    LOC) + 3-way Fundamental Lemma (`Fundamental.lean`, 10,187 LOC) discharging
    all 7 structural type-former injectivities; collapsed `SoundnessMeta` to 0
    semantic axioms and proved **unconditional `checkEnv_sound` /
    `checkEnv_wellTyped` with ZERO hypotheses** (59-job `lake build` green,
    zero `sorry`/warnings, `#print axioms` clean).
  - **Standalone `heather export-k0` CLI (`crates/cli/src/export_k0.rs`)**:
    promoted the Ψ→`K0` bridge out of `tests/library_sweep.rs` into
    `heather export-k0` (27/27 unit + 5/5 integration tests) while keeping
    `crates/core-kernel` strictly zero-dependency.
  - **Rung 1 `C0` micro-compiler + `K0.5` DAG validator (`lib/c0/`, 3,101 LOC
    layer-free Heather)** + **`try_meet_before_eta` upgrade** (Rust `conv.rs` &
    Lean `Check.lean`/`Soundness.lean`): straight-line 64-bit arithmetic &
    branchless `SelectEq`/`SelectLt` (`c0.hthr`, 46 B), structured `if_nz` &
    `while_nz` loops (`c0_asm.hthr`, 34 B / 51 B), flat 64-bit word loads/stores
    & memory-walking loops (`c0_mem.hthr`, 21 B / 73 B), near `CALL`/`RET`
    subroutines (`c0_call.hthr`, 62 B), and `k0_5_dag.hthr` (301 B verified
    x86-64 `.k0` DAG acyclicity validator, self-checked on its own 65,578-node
    `k0_5_dag.k0` certificate on bare-metal x86-64). **100% `--strict
    --print-verified` parity** (diff = 0) between Rust `k0_check` and Lean 4
    `k0_lean` across all **12 strict certificates**.
- **2026-12-06**: Completed all 4 Rung 0→1 quick wins AND landed the core
  Rung 2 structured `Cmd` compiler (`lib/c0/c0_ir.hthr`):
  - **Lean `Ctx` split (`CoreKernel/Ctx.lean`)**: decoupled `Declarative.lean` /
    `Metatheory.lean` from `Check.lean`.
  - **Bounded-universe logical consistency (`CoreKernel/Spec/Consistency.lean`,
    3,143 LOC, zero Mathlib)**: self-contained Aczel `ZFSet.{4}` set-theoretic
    model with 4 cumulative Grothendieck universes (`Empty`/`SEmpty ↦ ∅`, no
    $\bot$) proving `empty_uninhabited`, `sEmpty_uninhabited`,
    `nat_zero_ne_succ`, and `sort_levels_distinct` (65-job `lake build` green,
    zero `sorry`/warnings, `#print axioms` clean).
  - **Closed in-`K0` concrete byte certification for all 7 `C0`/`K0.5`
    binaries**: added O(1) `HexByte` `byte_from_fields` + piecewise
    `asm_code_step_hex` and verified `sample_abs_diff_bytes_eq` (46 B),
    `sample_branch_bytes_eq` (34 B), `sample_sum_bytes_eq` (51 B),
    `sample_mem_inc_bytes_eq` (21 B), `sample_mem_sum_bytes_eq` (73 B),
    `sample_call_bytes_eq` (62 B), and `k05_dag_acyclic_bytes_eq` (301 B)
    strictly in both Rust `k0_check` and Lean 4 `k0_lean` (`diff = 0`).
  - **Automated parity CLI (`scripts/k0-crosscheck`)**.
  - **Rung 2 structured `Cmd` compiler (`lib/c0/c0_ir.hthr`)**: 10-construct
    recursive `Cmd` IR (`CNop`, `CStmt`, `CShiftImm`, `CShift`, `CLoad`,
    `CIndexedLoad`, `CStore`, `CSeq`, `CIfNz`, `CWhileNz`), O(1) algebraic 32-bit
    near jumps up to $2^{31}$ B (`near_forward_any` / `near_back_any`), monotonic
    automatic label allocation (`compile_cmd`), interval-disjointness algebra
    (`Outside`/`Inside`), ONE unified recursive soundness theorem
    (`compile_cmd_sound`), and a closed 155 B in-place conditional-shift loop
    demo (`sample_ir_prog_runs`) verified strictly by Rust `k0_check` and Lean 4
    `k0_lean` (1,497/1,497, `diff = 0`) and executed on live x86-64 hardware.
- **2026-12-06**: Completed Rung 2 `C0` SysV AMD64 ABI compiler + `K0.5` arena
  validator + iterative `subst`/`lift`/`whnf` engine + standalone static Linux
  ELF64 executable `./k0_5`:
  - **`lib/c0/c0_func.hthr` (2,106 LOC)**: `FCmd` IR with compact 5-byte stack
    locals (`FSpill`/`FReload`), structured `FCall`, full SysV AMD64 ABI wrapper
    (`compile_sysv_fn` / `compile_sysv_entry_returns`), compositional O(N)
    `prog_len` theorems, and fast `c0_fast_nats_slice` byte extractor
    (**1,646/1,646** Rust↔Lean `diff = 0`, live `ctypes`-verified 200 B demo).
  - **`lib/c0/k0_5_arena.hthr` (294 LOC)**: full 64-byte (`8 × u64`) `.k0` node
    arena validator covering all 40 `K0` constructors, `MAX_WIRE_DEPTH`, and
    exact `loose_bvars` table (**2,846 B**, **1,654/1,654** Rust↔Lean `diff = 0`;
    self-validated its own 99,413-node `.k0` certificate in **2.62 ms**).
  - **`lib/c0/k0_5_whnf.hthr` (1,022 LOC)**: unified iterative
    `lift`/`subst_at`/`subst2` + β/ι/δ `whnf` engine over the 64-byte arena and
    double-ended work stack with compositional per-helper `fcmd_len` proofs
    (**23,730 B**, **1,721/1,721** Rust↔Lean `diff = 0`; live x86-64 tested
    across β/δ/Σ/Sum/Id/`ElimNat`+`subst2`/`OutOfFuel`).
  - **`lib/c0/k0_5_elf.hthr` (275 LOC → upgraded to 394 LOC in Rung 2b)**: initially a 27,497 B Rung 2 validate+`whnf` static ELF64 binary (**869/869** `diff = 0`).
- **2026-12-06**: Completed **Rung 2b** — the complete, self-checking standalone static Linux x86-64 ELF64 `K0.5` type checker `./k0_5`:
  - **`lib/c0/c0_func.hthr` (+61 LOC)**: added lightweight 27 B internal C0 function calling convention (`compile_c0_fn`, `compile_c0_fn_fits`, `prog_len_compile_c0_fn_step`; **1,652/1,652** Rust↔Lean `diff = 0` in 12.7s), cutting code size and proof time by ~5× via `FCall` sharing.
  - **`lib/c0/k0_5_core.hthr` (1,233 LOC, 21,923 B)**: 20-word `ctx` runtime + 11 `FCall`-able internal functions covering all 11 `K0` redexes (`ElimSquash`, `UnsquashEmpty`, `ElimW`, `ElimWf`, `mk_vec`/`mk_fin`/`mk_nth`, metered `subst_lift`/`subst2`/`subst3`, `lctx_lookup`; **645/645** Rust↔Lean `diff = 0` in 1.5s).
  - **`lib/c0/k0_5_conv.hthr` (1,624 LOC, 37,284 B)**: 8 `FCall`-able type-directed conversion functions mirroring `conv.rs` 1-to-1 (**659/659** Rust↔Lean `diff = 0`).
  - **`lib/c0/k0_5_check.hthr` (1,237 LOC, 28,094 B)**: 6 `FCall`-able type-checking & environment-verification functions mirroring `check.rs` 1-to-1, with O(1)-epoch DAG dependency checking, sound fuel-skipping + poison propagation, and per-decl scratch arena reset (**643/643** Rust↔Lean `diff = 0`).
  - **`lib/c0/k0_5_elf.hthr` (394 LOC, 92,106 B ELF64)**: 232 B 3-PHDR header (up to 1 MiB RX at `0x400000`, 512 MiB demand-paged zero BSS at `0x500000..0x20500000`) + 1,727 B `_start` driver + all 26 verified native functions (**1,052/1,052** Rust↔Lean `diff = 0`).
  - **Bare-metal Linux self-verification milestone**: executed the extracted 92,106 B zero-libc static ELF64 `./k0_5` directly on Linux across **17 real `.k0` proof certificates (`15,743/15,743` decls verified, 0 axioms, 0 skipped, 0 rejected)** — including `std_world.k0` (18/18, 0.4 ms), `std_semiring.k0` (37/37, 235 ms), `std_utf8.k0` (155/155, 29 ms), `std_list.k0` (870/870, 238 ms), `kernel_model.k0` (242/242, 248 ms), `c0.k0` (758/758, 941 ms), `c0_ir.k0` (1,497/1,497, 3.05s), `c0_func.k0` (1,652/1,652, 4.73s), `k0_5_arena.k0` (1,654/1,654, 4.69s), `k0_5_whnf.k0` (1,721/1,721, 5.07s), `k0_5_core.k0` (645/645, 337 ms), `k0_5_conv.k0` (659/659, 738 ms), `k0_5_check.k0` (643/643, 381 ms), and **self-type-checking its own `45,410`-node, `1,052`-declaration `k0_5_elf.k0` proof certificate in `1.84s` (`1,052/1,052`, exit 0)** — plus all 4 negative soundness controls.
- **2026-12-06**: Completed **Zero-Python `K0.5` pipeline + `compile_c0_fn_returns` + Track A Verified Higher-Level `C0` IR (`lib/c0/c0_high.hthr`)**:
  - **Compositional internal-callee & arbitrary-prefix SysV soundness (`lib/c0/c0_func.hthr`)**: proved `compile_c0_fn_returns` and `compile_c0_fn_callee` (turning any 27 B `compile_c0_fn` into a first-class `C0Callee`), threaded caller frame depth `d: Nat` into `C0Callee.spec` for sound callee stack-frame isolation, and generalized `compile_sysv_fn_returns` to arbitrary helper prefixes `start: Prog` (entry `prog_len(start)`), strictly verified across Rust `k0_check` and Lean 4 `k0_lean` (**1,656/1,656**, `diff = 0`; `k0_5_arena` **1,654/1,654** and `k0_5_whnf` **1,721/1,721** `diff = 0`).
  - **Zero-Python `.k0b` binary export & in-process ELF64 emission**: added `wire::encode_bin` in `crates/core-kernel/src/wire.rs` (zero runtime dependencies, `#![forbid(unsafe_code)]`), `--emit-bin <file.k0b>` in `k0_check`, and `--bin` / `--emit-k0-5 <elf>` in `heather export-k0` (byte-for-byte identical to the 92,106 B `./k0_5` ELF64 via `cmp -l`, verified `./k0_5_rust < k0_5_elf.k0b` → `1052 0 0 0 0`).
  - **Track A Verified Higher-Level `C0` IR (`lib/c0/c0_high.hthr`, 2,566 LOC)**: structured imperative IR (`HExpr`, `HCmd`, `compile_hfn`, `compile_hsysv_fn`) eliminating manual `S0..S7` register allocation by construction:
    - Virtual local variables `0..locals-1` abstracted by `HFrameRel` and `StackAboveEq(stack, d + 8 * locals, m, m2)`.
    - Automatic zero-clobber register-stack expression compiler (`compile_hexpr_sound`) over `HConst`, `HVar`, `HBin`, `HShiftImm`, `HSelectEq`, `HSelectLt`, `HLoad`, `HIndexLoad`.
    - Structured commands (`HNop`, `HSet`, `HStore`, `HSeq`, `HIfNz`, `HWhileNz`, `HCall1`, `HCall2`, `HCall3`) proved sound via cumulative-fuel induction (`compile_hcmd_sound`) with automatic callee frame preservation.
    - End-to-end machine-code `Site::Returns` theorems (`compile_hfn2_callee`, `compile_hsysv2_returns`) automatically discharging `R12..R15` and `ret_addr` preservation with zero mention of registers or `SysVBodyPost` in `HSysV2Pre`.
    - **Multi-function bare-metal verified demo**: `demo_hash_array` (310 B SysV AMD64) calling `demo_mix_step` (96 B internal C0 ABI) via genuine `FCall(10)` + `demo_mix_is_callee` (zero `no_callees` cheat), strictly verified in Rust `k0_check` and Lean 4 `k0_lean` (**1,784/1,784**, 0 axioms, `diff = 0`) and executed live on bare-metal x86-64 via Python `ctypes` across all 7 test vectors (including 64-bit wraparound and 100-element arrays).
