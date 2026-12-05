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

### 4.2 Wire format (`.k0`)

`crates/core-kernel/src/wire.rs` defines a line-oriented acyclic DAG format
designed to be parsed identically in Rust `K0`, Lean `K0`, and future `K0.5`:

```text
k0 1
n <tag> <args...>          # node 0, 1, 2, ... (children must be < current id)
...
d <name> <ty_id> <body_id|->
```

Decoding is O(N) non-recursive and preserves full DAG sharing.

### 4.3 Sound fuel-skipping and first sweep results

`check_env` checks declarations `0..N` in order with a per-declaration step
budget (`CheckConfig { fuel_per_decl, allow_axioms }`). Default
`allow_axioms = false`:

- A declaration exceeding `fuel_per_decl` is marked `SkippedFuel` and its slot
  stays `None` (never admitted as an axiom).
- Any later declaration transitively mentioning a skipped/rejected slot is
  marked `SkippedDependsOn(...)` and never checked.
- `crates/core-kernel/tests/core_tests.rs` pins substitution laws, β/ι/η,
  `Wf` children η at open tuples, fuel-skipping poison propagation, wire
  round-tripping, and 7 negative soundness controls (no K/UIP on `Id`,
  non-cumulativity, `srefl` mismatch, disallowed axioms, self/forward refs,
  unbound vars, invalid `ElimSquash`).

Real Heather library sweeps (`crates/core-kernel/tests/library_sweep.rs`,
round-tripped through `.k0` wire encode/decode, `allow_axioms = false`,
`fuel_per_decl = 5_000_000`):

| Closure | Total decls | Verified | Axioms | Skipped (fuel) | Skipped (dep) | Rejected | Wire size |
|---|---:|---:|---:|---:|---:|---:|---:|
| `lib/std/data/list.hthr` | 870 | **870** | 0 | 0 | 0 | 0 | 3.1 MB |
| `lib/kernel_model/kernel_runs.hthr` | 4,441 | **4,401** | 0 | 24 | 16 | 0 | 41.2 MB |

In `kernel_runs.hthr`, all 24 fuel-skipped declarations are unrelated
tactic/mono definitions pulled in transitively (`mono_laws`, `tactic::*`,
`derive::*`); all five headline kernel-model theorems (`Tm::whnf_inst`,
`Tm::whnf_inst_settled`, `Tm::fold_affine`, `Tm::fold_affine_peeled`,
`Tm::fold_sync`) are **Verified with 0 axioms**.

**Real bug caught on day one:** running `K0` with `allow_axioms = false`
immediately caught that `crates/elab/src/declarations.rs` (`lift_proved`) was
discarding the proof bodies of 39 anonymous lifted sub-proofs (`aux`) even when
`keep_proofs_for_export` was enabled, causing `crates/export` to emit them as
axioms. Fixed in `crates/elab/src/declarations.rs` and `crates/elab/src/lib.rs`
so lifted opaque proofs are recorded in `export_proofs`.

### 4.4 Lean counterpart & existing Lean work

Two complementary roles for Lean at Rung 0:

1. **External rechecker via `crates/export/` (already working)**: `crates/export`
   exports layer-free Heather declarations (including `lib/kernel_model/`) to
   Lean 4 (`scripts/export-recheck`, `issues/heather-proof-export.md`). Staying
   in Option A means every Stage 1 proof gets a free independent check from
   Lean's kernel.
2. **Clean `K0` implementation & metatheory in Lean**:
   - Implementing `K0` directly in Lean reading the exact same `.k0` wire format
     gives a second minimal implementation to cross-check against Rust `K0` and
     a clean base for proving properties of `K0` / `Spec` directly in Lean.
   - Survey prior Lean work in this space (e.g. Lean4Lean, MetaCoq's PCUIC /
     SafeChecker, CakeML / Milawa / Candle bootstrap patterns, verified
     definitional-inversion domain models) before fixing `Spec`'s exact
     encoding.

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
