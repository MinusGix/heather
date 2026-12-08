# Lean 4 Kernel Implementations & Formalizing Lean in Heather

Status: **research survey**, 2026-12-08 (against `master` `2d528e6dd`).  
Complements [`docs/kernel/trust-and-bootstrap-status.md`](../kernel/trust-and-bootstrap-status.md)
(`K0` / `k0_lean` / `K0.5` trust & bootstrap status),
[`docs/kernel/type-theory-ledger.md`](../kernel/type-theory-ledger.md)
(Heather's kernel rules & formers), and
[`docs/research-tree-map.md`](../research-tree-map.md).

---

## 0. Motivation

Heather already has an independent minimal core kernel (`K0`, Rust + Lean 4
`k0_lean` with 44k LOC machine-checked metatheory and `ZFSet.{4}` consistency)
and a bare-metal native checker (`K0.5` ELF64). A natural companion question is
whether to **reformalize and implement a Lean 4 kernel inside Heather**.

Done well, this buys four distinct capabilities:
1. **An independent sanity verifier for Lean — verified *outside* Lean's own foundation.**
2. **Proved export (`Heather → Lean`):** instead of an untrusted translator that
   empirically passes Lean on lucky runs, a machine-checked theorem that
   Heather `K0`/`K1` derivations map to valid native Lean terms preserving
   statement meaning.
3. **Proved import (`Lean → Heather`):** a formally verified importer for a
   clean constructive/predicative (or explicitly axiom-parameterized) fragment
   of Lean proofs.
4. **A verified, zero-libc native Lean Kernel Arena entry** compiled directly
   by Heather's own verified x86-64 stack, doubling as a high-leverage
   Heather-in-Heather stress test.

---

## 1. Landscape of Current Lean 4 Kernel Implementations (Late 2026)

Over 2025–2026, Lean's external-checker ecosystem matured rapidly — driven by
large-scale AI-assisted formalizations, the **July 2026 nested-inductive
phantom-parameter soundness bug (`#14576` / CVE-2026-72844)**, the standardized
**`lean4export` NDJSON** stream format (`format_ndjson.md`, plus Rust
`olean-export` / `BLean`), multi-kernel gating (`comparator` /
`lake check --paranoid`), and the **Lean Kernel Arena**
(`arena.lean-lang.org`, benchmarking 25+ checkers on correctness, soundness,
speed, and memory against Core, Mathlib, and cslib).

### 1.1 Tier Summary

| Tier | Implementation | Language | Trust / Verification Story | Architecture & Tradeoffs |
|---|---|---|---|---|
| **Reference** | **Official C++ kernel** (`lean` / `lean4checker`) | C++ | Unverified reference | Full LeanTT: mutual & nested inductives, `Quot`, `Nat`/`String` literals, primitive `.proj`, `imax` universe polymorphism, definitional `Prop` proof irrelevance. |
| **Formally Verified** *(all verified inside Lean 4)* | **`con-leche`** (`leanprover/con-leche`, Joachim Breitner / Lean FRO) | Lean 4 | **Formally proved consistent** (`no_proof_of_False`) via a direct ZFC + $\omega$-inaccessibles set-theoretic model. | Locally nameless, consumes `lean4export` NDJSON, ships with `lake check --paranoid`, includes `--compare` for statement auditing. Checks full Mathlib (~3–17 min depending on core count, ~5 GB RSS). Simplifies/restricts some corners (e.g., quotients, deep nested inductives, native literals/opaques) to keep the semantic proof tractable. |
| | **`con-ron`** (`leanprover/con-ron`) | Rust | **Formally verified via Aeneas** to refine `con-leche`. | Removes Lean's compiler & runtime from the TCB (~7 min on 64 threads for Mathlib). |
| | **`con-agua`** (`leanprover/con-agua`) | x86-64 asm + ~200 LOC C harness | **Formally verified via Kraken** (`AeneasVerif/kraken` x86-64 semantics in Lean). | Removes both Lean and Rust compilers from the TCB. Trusts Kraken's x86-64 semantics, assembler/loader, and the small C NDJSON harness. *(Direct parallel to Heather's `K0.5` ELF64!)* |
| | **`Lean4Lean`** (Mario Carneiro) | Lean 4 | Syntactic + semantic metatheory formalization (`LeanTT`) in Lean 4. | Closely mirrors the C++ kernel (~1.2–1.5× C++ speed), covering more of full LeanTT's quirks than `con-leche`. |
| **Unverified Independent (Arena)** | **`nanoda`** (`ammkrn/nanoda_lib`), **`sokonanoda`**, **`mathgraph`** | Rust | Independent codebase, unverified | High performance (`sokonanoda` / `mathgraph` from U. Rochester beat C++ with multithreading and cache optimizations). Used widely in `comparator`. |
| | **`nanobruijn`**, **`kefir`** (`-wasm`), **`eink0rn`** (Haskell), **`rpylean`** (RPython JIT), **`tenet`** (Haskell/JVM), **`lazylean`** (C++), **`ind-models`**, **`pestka`**, **`nano-lean`**, etc. | Various | Independent codebases, unverified | Diverse strategies: `eink0rn` normalizes surface artifacts away cleanly; `ind-models` models inductives from first principles (influenced early `con-leche`); `kefir-wasm` targets portable WASM. |

### 1.2 Two Key Lessons from 2026

1. **Unverified "independent" checkers still share failure modes.**  
   In July 2026, an AI-generated sorry-free disproof of Collatz exploited
   `#14576` (phantom parameters vanishing during nested-inductive lowering in
   the C++ kernel) *and simultaneously* slipped past a pinned version of
   `nanoda` due to a separate projection type-name verification bug in
   `nanoda`. Independent reimplementation alone reduces correlated bugs, but
   **formal soundness proofs** are what close subtle edge cases around
   projections, nested inductives, and `addDecl`.
2. **Direct semantic/declarative soundness beats full syntactic metatheory as a first milestone.**  
   `con-leche` reached a verified Mathlib-capable checker quickly by proving
   checker soundness directly against a clean set-theoretic model rather than
   proving full syntactic subject reduction + confluence for every C++
   optimization. Heather's own `k0_lean` took an analogous route (Scott `D_∞`
   domain model for inversion + direct `checkEnv_sound` against
   `Declarative.lean` + bounded `ZFSet.{4}` consistency).

---

## 2. What Formalizing a Lean Kernel in Heather Uniquely Unlocks

### 2.1 First Formally Verified Lean Kernel *Outside* Lean's Foundation
Every formally verified Lean kernel today (`con-leche`, `con-ron`, `con-agua`,
`Lean4Lean`) has its soundness/consistency proof checked **inside Lean itself**
(classical, impredicative `Prop`, `propext`, `Quot.sound`, `Classical.choice`,
ZFC + inaccessibles). A Lean kernel verified in **Heather** would be proved
sound inside a genuinely distinct foundation: constructive, predicative,
intensional, no-UIP/no-K, zero-axiom DeLaM / `K0`.

### 2.2 Proved Export (`Heather → Lean`) Producing Native Lean Theorems
Today `k0_lean` verifies Heather's `.k0` files as *deeply embedded data* inside
Lean. Formalizing both `K0Spec` and `LeanSpec` inside Heather enables a
**proved-sound syntactic translation**:

```text
K0Spec.HasType(Γ, t, A)  ⟹  LeanSpec.HasType(⟦Γ⟧, ⟦t⟧, ⟦A⟧)
```

paired with a statement-preservation theorem on first-order / arithmetic /
`BitVec` / x86-64 / `EndToEnd` specifications. This yields **native Lean 4
theorems** (exported via NDJSON / `.olean`) that third-party Lean users can
import, audit, and compose directly — e.g., Verified Linux drop-in `.o`
equivalence proofs or `SwissTable` / float theorems — without trusting
Heather's Rust codebase or learning `.k0` syntax.

### 2.3 Proved Import (`Lean → Heather`)
With `LeanSpec` and `K0Spec` side by side, Heather can prove a verified
importer for a well-delimited fragment of Lean proofs (either purely
constructive/predicative, or explicitly parameterized over a
`[LeanAxioms]` record carrying `Classical.choice`/`propext`/`funext` so
Heather's `--deny-axioms` provenance remains strictly honest).

### 2.4 Additional Payoffs
- **Zero-libc bare-metal ELF64 Arena entry:** Unlike `con-agua` (which still
  relies on Kraken + an assembler + a ~200-line C harness), compiling a Heather
  Lean checker via `owned fn` → `bytes_level` (with proved plan-replayer
  optimizations) → standalone ELF64 yields an end-to-end verified machine-code
  Lean checker with no C harness, no Aeneas, and no LLVM/rustc in the loop.
- **Bidirectional cross-foundation trust:** Lean already proves Heather's `K0`
  sound and consistent (`crates/core-kernel/lean/CoreKernel/Spec/Soundness.lean`,
  `Consistency.lean`). Proving a Lean checker sound in Heather (and embedding a
  conservative fragment) establishes mutual verification across two independent
  type theories and compiler stacks.
- **Real systems dogfooding for Heather-in-Heather:** A Mathlib-capable NDJSON
  checker exercises `Fresh` growable arenas, 64-bit SWAR `SwissTable`
  (hash-consing and environment lookup), streaming parsing, and `bytes_level`
  optimization passes on a demanding compiler-class workload.
- **Direct reuse for Heather's own metatheory:** Binder algebra, fuel-indexed
  WHNF, memoized conversion soundness, and inductive-signature checking built
  for `LeanSpec` directly feed back into `K0Spec`, `K1`, and `K_full`.

---

## 3. Type-Theory Mapping & Transfer Asymmetry

Comparing Heather's kernel ([`type-theory-ledger.md`](../kernel/type-theory-ledger.md))
and `K0` ([`trust-and-bootstrap-status.md`](../kernel/trust-and-bootstrap-status.md))
against LeanTT reveals a sharp asymmetry between the two directions.

### 3.1 `K0 / Heather → LeanTT` (The Easy Direction: Weakening / Forgetting)

On the layer-free `K0` fragment, Heather is strictly weaker or more intensional
than Lean in almost every dimension, so derivations embed cleanly:

| Heather (`K0` / `Ψ`) | Lean 4 (`LeanTT`) | Soundness Notes |
|---|---|---|
| Predicative `Sort l` (`Ty l`) | `Type l` (`Sort (l + 1)`) | Non-cumulative → non-cumulative; exact match. |
| `Pi` (no η in `Ψ`; η in `K0`) | `Pi` (with definitional η) | Adding η is conservative for well-typedness: every Heather-convertible pair stays Lean-convertible. |
| `Id` (Paulin-Mohring `J`, no UIP/K) | `Eq` (with UIP/K) | Forgetting non-UIP is sound (every `J` derivation holds in Lean). |
| `SEq`, `SEmpty`, `Squash` (definitional irrelevance) | `Eq` in `Prop`, `False`, `Nonempty` | Lean's `Prop` has definitional proof irrelevance, strictly matching Heather's per-former irrelevance! |
| `Unit^l`, `Empty^l`, `Sigma`, `Sum`, `Nat`, `NatLit` | `PUnit.{l+1}`, `PEmpty.{l+1}`, `PSigma`, `PSum`, `Nat` | Direct standard-library inductive targets. |
| `W`, `Wf` (and `IWf` in `K1`) | Standard `WType` / indexed inductive | Clean inductive definitions in Lean's prelude. |
| **Out of fragment (`Ψ` only):** DeLaM 4 layers, modal `□`, `CtxPi`/`TyPi`, code recursor | No native Lean counterpart | Restrict proved export to the layer-free `K0`/`K1` fragment (already how `export-k0` works). |
| **Out of fragment (`Ψ` only):** `M` codata | No primitive coinductives in Lean | Must either compile `M` via `W` + quotients/choice (`PFunctor.M`) or stay in `K0`/`K1`. |

### 3.2 `LeanTT → K0 / Heather` (The Hard Direction: Strengthening / Compiling Away)

Lean's kernel includes four features Heather intentionally omits:

1. **Impredicative `Prop` + large subsingleton elimination (`Eq.rec`, `Acc.rec`, `False.rec`):**
   Heather has no impredicative `Prop` sort and deliberately omits `transp` on
   `SEq` and `Type`-targeting `ElimSquash` to preserve `no-uip-model.md`.
   *Consequence:* Impredicative `Prop` quantification and general `Prop → Type`
   subsingleton elimination cannot land directly in axiom-free `K0`/`Ψ`.
2. **`Quot` / `Quot.sound` + `propext` + `Classical.choice`:**
   Must either (a) restrict import to the constructive, quotient-free fragment,
   (b) apply a setoid/PER translation (changing types/equalities), or
   (c) abstract Lean's three axioms as an explicit parameter record
   `∀ (ax : LeanAxioms), ...` in Heather.
3. **General user-declared mutual & nested inductives + `imax`:**
   Must compile strictly positive inductives into Heather's fixed `Wf`/`IWf`/`W`
   formers. Clean for finitary/W-typeable inductives; nested inductives are the
   hardest part (and historically the buggiest part of Lean's own kernel).
4. **`Pi` η & primitive `.proj`:**
   Targeting **`K0`** gets `Pi` η and `NatLit` for free; targeting full `Ψ`
   (which omits `Pi` η) would require η-expansion or `funext`.

### 3.3 The Gödel Boundary: Checker Soundness vs. Logical Consistency

It is important to separate two theorems:
- **Checker soundness (`checkEnv_sound : checkEnv env = ok → LeanSpec.EnvWF env`):**
  Requires **no** extra proof-theoretic strength. Constructive predicative
  Heather can prove this unconditionally for full `LeanSpec`, ruling out all
  implementation bugs (like `#14576` and `nanoda`'s projection bug).
- **Logical consistency (`¬ LeanSpec.HasType ... False`):**
  Proving consistency of *all* of LeanTT (impredicative `Prop` + $\omega$
  universes) inside predicative Heather runs into Gödel's second incompleteness
  theorem. To prove consistency inside Heather, you either:
  1. Restrict to a **predicative, bounded-universe fragment** (which embeds
     directly into Heather via shallow interpretation — zero extra axioms!), or
  2. Parameterize the consistency theorem by an explicit set-theoretic universe
     assumption (`ZFC + n inaccessibles`), matching `con-leche`'s model.

---

## 4. Prerequisites Audit: What Is Missing vs. What Is *Not* Needed

### 4.1 What Is *Not* Needed
- **No formalized elaborator is needed.** By the de Bruijn criterion (exactly
  like `con-leche`, `Lean4Lean`, and `k0_lean`), elaborators are untrusted
  producers. All formal guarantees live strictly at the kernel-wire boundary
  (`.k0` ↔ `lean4export` NDJSON).

### 4.2 What *Is* Missing Today

| Needed Piece | Required For | Current Status in Repo |
|---|---|---|
| **`K0Spec` formalized in Heather** (`lib/c0/k0_spec.hthr`) | Proved `K0 ↔ LeanTT` transfer (NOT required for a standalone Lean checker!) | Already exists in Lean (`crates/core-kernel/lean/CoreKernel/Spec/Declarative.lean`); porting to Heather is **Horizon 1** of `trust-and-bootstrap-status.md`. |
| **`K0 → K1` coverage for `bytes_level`** (`IWf` audit) | Exporting Heather's production `owned fn` / `bytes_level` / drop-in `.o` proofs to Lean via `K0/K1 → LeanTT` | **Horizon 2** of `trust-and-bootstrap-status.md` (`export-k0` currently refuses `IWf` and `M`). |
| **Growable `Vec` over `Fresh` + streaming NDJSON parser** | Fast, Mathlib-scale *native* Lean Kernel Arena binary | `Fresh` Stage 5 (`EndToEndArena`) and 64-bit SWAR `SwissTable` are already landed; growable arena `Vec` is next in `research-tree-map.md`. |

---

## 5. Sequencing Against `K0` / `K0.5` Bootstrap Work

Should we finish `K0` / `K0.5` first, do Lean-in-Heather first, or interleave
them?

### Recommendation: Finish `K0` Horizon 1 (Core) First, Designing `K0Spec` for Reuse

Finishing the core `K0` / `K0.5` milestones before starting Lean-in-Heather
strictly dominates for four reasons:

1. **`K0Spec` in Heather is the shared keystone.**  
   Without `K0Spec` in Heather, you can write a standalone Lean checker, but
   you *cannot* state or prove the `K0 → LeanTT` export soundness theorem —
   which is the biggest trust payoff for Heather's own proofs. Writing
   `lib/c0/k0_spec.hthr` finishes Gap A1 (`K0.5` functional soundness) *and*
   immediately unlocks `K0 → LeanTT`.
2. **Low-hanging `K0` gaps take ~2 days and lock down Heather's own trust base:**
   - **Gap A3 (~1 day):** add `--max-level 3` to `CoreKernel/Check.lean` and
     connect `checkEnv_sound` directly to `Consistency.lean` (`HasTypeLe`),
     closing the sole formal seam in Lean's proof of `K0`'s consistency.
   - **`bytes_level` `export-k0` audit (~1 day):** measure the exact refusal
     histogram on `lib/native/bytes_level/` so we know whether `K0 → K1` needs
     `IWf` before we commit to a `K0 → LeanTT` translation target.
3. **Better proof-engineering ramp.**  
   Formalizing `K0Spec` + proving `K0.5` sound exercises de Bruijn algebra,
   fuel-indexed WHNF, conversion caching, and native binary soundness on a
   clean 40-constructor theory we already proved in Lean — before tackling
   LeanTT's messier corners (`imax`, nested inductives, `.proj`, `Prop`
   irrelevance).
4. **Clean, non-fragmented milestones.**  
   Leaving `K0.5` structurally verified but lacking `k0_5_elf_sound` leaves
   Heather's own bootstrap half-finished; closing `K0.5` first delivers a
   complete, self-verified bare-metal checkpoint before opening a new frontier.

### Suggested Phased Roadmap

1. **Now — Complete `K0` Horizon 1 (from `trust-and-bootstrap-status.md`):**
   - Close Gap A3 (`--max-level 3` bridge in `k0_lean`) + run the `bytes_level`
     `export-k0` audit.
   - Port `K0Spec` (`lib/c0/k0_spec.hthr`) with clean binder/level conventions
     reusable by `LeanSpec`.
   - Finish `K0.5` `.k0` text parser + 64 MiB BSS + `k0_5_elf_sound` in
     `c0_high` (true bootstrapped trust closure).
2. **Phase 1 (Lean-in-Heather) — `LeanSpec` + Pure Verified Checker:**
   - Formalize a `con-leche`-inspired declarative `LeanSpec` (starting with
     `Sort`/`Level`/`imax`, `Pi`/`Lam`/`App`, `Let`, `Const`, `Ind`/`Rec`,
     `.proj`, proof irrelevance; `Quot` and nested inductives staged cleanly)
     + executable checker + `checkEnv_sound` over `lean4export` NDJSON.
3. **Phase 2 — Proved `K0/K1 → LeanTT` Exporter:**
   - Prove `translate_sound : K0Spec.HasType ... → LeanSpec.HasType ...` and
     statement preservation; emit `.ndjson` accepted by `official`,
     `con-leche`, and `nanoda`, turning Heather's `K0`/`K1` theorems into
     verified native Lean 4 theorems.
4. **Phase 3 — Native Bare-Metal ELF64 Arena Checker (`owned fn` / `bytes_level`):**
   - Compile the Heather Lean checker using `Fresh` + `SwissTable` +
     `bytes_level` into a zero-libc ELF64 binary with `EndToEndArena`
     soundness, and run it against the Lean Kernel Arena suite.
5. **Phase 4 — Fragment-Restricted Proved `LeanTT → K0` Importer:**
   - Constructive/predicative fragment first (no `Quot`, no impredicative
     `Prop` large elimination, W-typeable inductives), then optionally
     `[LeanAxioms]`-parameterized classical import.
