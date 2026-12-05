# Type Theory Ledger: Kernel Rules, Formers, Subsumption & Open Extensions

Last updated: **2026-12-05** (against `crates/kernel/src/term.rs`).

Heather's kernel is **DeLaM** (Dependent Layered Modal Type Theory,
`docs/delam/04`) plus a small, audited set of fixed type formers — **no
general user-declared inductive datatype declarations in the kernel**. Surface
inductives, records, and codata are compiled down to these primitives by the
elaborator (`docs/inductives/`).

> **Maintenance rule:** Whenever a kernel type former, reduction rule, η rule,
> global binding form, or irrelevance rule is added, retired, or subsumed — or
> a new kernel-rule issue is opened — update this ledger in the same change.

---

## 1. Ambient Framework (DeLaM Core)

- **Layers:** `v < c < p < m` (`typeof(v) = typeof(c) = typeof(p) = p`,
  `typeof(m) = m`; computing layers `⊨ p comp`, `⊨ m comp`; all β/η/δ rules
  fire only at computing layers).
- **Universes:** Predicative Tarski hierarchy `Ty l : Ty (1 + l)` with level
  expressions `l ::= ℓ | 0 | 1 + l | l ⊔ l' | ω`. Every type has a unique
  level (level-indexed `Unit^l`, `Empty^l`, `SEmpty^l`).
- **Three variable namespaces:** local `Γ` (`LocalVar`), global `Ψ = Σ; Ψ'`
  (`GlobalVar`, with signature constants addressed from the start of `Σ` and
  variables by de Bruijn index), and universe `L` (`UnivVar`).
- **No UIP, no funext axiom:** `docs/kernel/no-uip-model.md` argues via a
  Hofmann–Streicher groupoid model (with key pieces mechanized in
  `heather-coq`) that `UIP₀` is not derivable under the current rule set
  (while Hedberg gives UIP on decidable first-order data like `Nat`).
  `Π` deliberately has **no definitional η** (unless reconsidered; see §4).
- **Zero-axiom provenance:** `GlobalBinding::Tm` with `body: None` (opaque
  axiom) is tracked transitively by `docs/kernel/axiom-provenance-design.md`
  and gated by `--deny-axioms`.

---

## 2. Complete Inventory of Current Kernel Formers (`crates/kernel/src/term.rs`)

All **25** `Type` variants currently in the kernel, grouped by provenance:

### 2.1 DeLaM ch. 04 Core (10 variants)

| Former | Role | β / η / Irrelevance | Code Recursor (`rec.rs`) | Spec & Metatheory |
|---|---|---|---|---|
| `Nat` | Primitive natural numbers (`Zero`, `Succ`, `ElimNat`) | β; no η | Yes | `docs/delam/04`–`08` (see `docs/delam/README.md` errata) |
| `Pi` | Dependent functions `Π^{l,l'}(x:S). T` | β; **no definitional η** | Yes | `docs/delam/04`–`08` |
| `Ty(l)` | Tarski universe at level `l` | — | Yes | `docs/delam/04`–`08` |
| `UPi` | Universe-polymorphic functions `ΠΠ ℓ⃗. T` (layer `m`, level `ω`) | β; no η | Yes | `docs/delam/04`–`08` |
| `El(l, t)` | Decode term-level type code `t : Ty l` | Decodes `Tm*` codes | Yes | `docs/delam/04`–`08` |
| `GlobalTy` | Global type variable `U^δ` | Substitutes at `σ` | Yes | `docs/delam/04`–`08` |
| `CtxPi` | Context-polymorphic functions `(g : Ctx) ⇒ T` (layer `m`) | β | Yes | `docs/delam/04`–`08` |
| `TyPi` | Type-polymorphic functions `(U : Typ_i(Δ, l)) ⇒ T` (layer `m`) | β | Yes | `docs/delam/04`–`08` |
| `CodeTy` | Contextual type code `□(Δ ⊢ Ty l)` (layer `m`, level `0`) | `letbox` + `elim^Typ` | Yes | `docs/delam/04`–`08` |
| `CodeTm` | Contextual term code `□(Δ ⊢ T @ l)` (layer `m`, level `0`) | `letbox` + `elim^Trm` | Yes | `docs/delam/04`–`08` |

### 2.2 MLTT Extensions (`docs/kernel/delam-extensions.md`, 6 variants + δ)

| Former | Role | β / η / Irrelevance | Code Recursor | Spec & Metatheory |
|---|---|---|---|---|
| `Id` | Intensional identity `Id^l(S; a; b)` (`Refl`, Paulin-Mohring `J`) | β on `Refl`; no UIP / no K | Yes | `delam-extensions.md` §4, `metatheory-ch07-extensions.md`, `no-uip-model.md` |
| `Sigma` | Dependent pairs `Σ^{l,l'}(x:S). T` (`Pair`, `Fst`, `Snd`) | β + **definitional η** (`p ≡ ⟨fst p, snd p⟩`) | Yes | `delam-extensions.md` §5 |
| `Unit` | Level-indexed unit `Unit^l` (`Triv`) | **Definitional η** (all inhabitants convertible) | Yes | `delam-extensions.md` §6, `unit-empty-level-indexing.md` |
| `Empty` | Level-indexed empty `Empty^l` (`ElimEmpty`) | **Definitional η** (vacuously irrelevant) | Yes | `delam-extensions.md` §7, `unit-empty-level-indexing.md` |
| `Sum` | Binary coproduct `A +^{l,l'} B` (`Inl`, `Inr`, `Case`) | β; positive (no η) | Yes | `delam-extensions.md` §8 |
| `W` | General well-founded trees `W^{l,l'}(x:S). T` (`Sup`, `ElimW`) | β; positive (no η) | Yes | `delam-extensions.md` §9; hosts `Acc` (`docs/inductives/acc-via-w.md`), tier-2 & infinitary indexed inductives (`iwf-infinitary-design.md`) |
| *δ-defs* | `GlobalBinding::Tm { body: Some(t) }` — layer-indexed definitions | δ at `p`/`m`, **opaque at `c`** | Blocked at `c` | `delam-extensions.md` §14 |

### 2.3 Strict Propositions / Irrelevance (`docs/kernel/sprop-design.md`, 3 variants)

No third `SProp` universe sort; irrelevance is per-former, keeping DeLaM's
level/layer system intact (revised 2026-09-30: **no `transp`**, no strip, so
`no-uip-model.md` stays valid).

| Former | Role | β / η / Irrelevance | Code Recursor | Spec & Metatheory |
|---|---|---|---|---|
| `SEq` | Strict equality `sEq^l(I; a; b)` (`SRefl`, **no eliminator**) | **Definitional irrelevance** (all proofs convertible) | Yes (`ty_seq`/`tm_seq`) | `sprop-design.md` §2.1, `no-uip-model.md` §3 |
| `SEmpty` | Strict empty `sEmpty^l` (`ElimSEmpty` into any target) | **Definitional irrelevance** | Yes | `sprop-design.md` §2.2, `no-uip-model.md` §3 |
| `Squash` | Propositional truncation `Squash^l A` (`∥A∥`; `SquashIntro`, `ElimSquash` into squash-headed families only) | **Definitional irrelevance** | Yes | `sprop-design.md`, `issues/sprop-squash.md` |

### 2.4 Finitary & Indexed Inductives (`wf-former-design.md`, `iwf-former-design.md`, 5 variants)

| Former | Role | β / η / Irrelevance | Code Recursor | Spec & Metatheory |
|---|---|---|---|---|
| `Vec` | Fixed-length tuple `Vec^l(T; k)` (`0 ⇝ Unit^l`, `S k ⇝ Σ T. Vec(T; k)`) | Type-level β; η via `Σ`/`Unit` reducts | Yes (`TmVec`) | `wf-former-design.md` §1.1 |
| `Fin` | Finite index `Fin(k)` (`0 ⇝ Empty^0`, `S k ⇝ Unit^0 + Fin(k)`) | Type-level β | Yes | `wf-former-design.md` §1.2 |
| `Wf` | Finitary W-tree `Wf^l(x:S). n` (`Supf`, `ElimWf`); children in `Vec` (gets η without funext) | β; positive (no η) | Yes | `wf-former-design.md` §1.3, `docs/inductives/branching-inductives-choice.md` |
| `DVec` | Dependent fixed-length tuple `DVec^l(k; i. F)` (`0 ⇝ Unit^l`, `S k ⇝ Σ F[inl ⟨⟩]. DVec(k; ...)`) | Type-level β; η via `Σ`/`Unit` reducts | Yes (`TmDVec`) | `iwf-former-design.md` §1.1 |
| `IWf` | Finitary indexed W-tree `IWf^{l,li}(I; S; n; o; c)(m)` (`Supi`, `ElimIWf`); children in `DVec` | β; positive (no η) | Yes (`TmIWf`) | `iwf-former-design.md` §1.2, `no-uip-model.md` |

### 2.5 Coinduction (`kernel-coinduction-design.md`, `kernel-m-codes-design.md`, 1 variant)

| Former | Role | β / η / Irrelevance | Code Recursor | Spec & Metatheory |
|---|---|---|---|---|
| `M` | Indexed final coalgebra `M^{l,l',li}(I; S; P; o)(j)` (`Corec`, `Out`) | **Negative**: β only under `out`; **no η** (keeps conversion decidable & intensional) | Yes (`TmM`, 4 branches) | `kernel-coinduction-design.md`, `kernel-m-codes-design.md` |

### 2.6 Non-Rule Evaluator Accelerations (Soundness-Preserving Only)
These do **not** change the declarative type theory, only kernel conversion/evaluation performance:
- **Native `Nat` / `Numeral` runs** & fold classification (`docs/kernel/kernel-model-design.md` — `hih-km-probe` and `hih-km-runs` proved in Heather).
- **Native closed `BitVec` values** (`docs/kernel/native-bitvector-values-design.md`, `docs/kernel/bitvector-literal-entry-design.md`).
- **NbE / value-domain conversion** (`docs/kernel/nbe-conversion-design.md`).

---

## 3. Subsumption & Simplification Map (Can Older Formers Be Replaced?)

A recurring design question is which primitives overlap, which could subsume
older ones, and why Heather currently keeps them separate.

| Pair / Family | Could the Newer Subsume the Older? | Why Kept Separate Today |
|---|---|---|
| **`IWf` vs `Wf` vs `W`** | • `IWf` at `I = Unit^0` is mathematically equivalent to `Wf`.<br>• `W` is **not** subsumed by `IWf` (because `IWf` is finitary via `DVec`, whereas `W` supports arbitrary/infinitary branching needed for `Acc`, tier-2 inductives, and `iwf-infinitary-design.md`).<br>• Conversely, `W` alone cannot replace `Wf`/`IWf` without funext (because `Pi` has no η, whereas `Vec`/`DVec` inherit `Σ`/`Unit` η). | `Wf` is simpler and faster (single level `l`, plain `Vec` children, no index transport `o`/`c`, lighter code-recursor branches) for the ~90% of inductives that are unindexed. Merging `Wf` into `IWf` is possible if TCB minimalism outweighs the per-inductive overhead, but not urgent. |
| **`DVec` vs `Vec`** | `DVec^l(k; _. T)` reduces identically to `Vec^l(T; k)` at every canonical `k`, though at a neutral `k` they are distinct neutral types (`iwf-former-design.md` §10). | `Vec` carries no binder (`fam`) and is the fast representation behind `BitVec(n)` (`[Bool; n]`) and unindexed `Wf`. Dropping `Vec` would push dependent-tuple shifting onto every bitvector. |
| **Full `SProp` universe vs `SEq`/`SEmpty`/`Squash`** | A full `SProp` sort with user-declared irrelevant inductives would subsume `SEq`, `SEmpty`, `Squash`, and `Unit`/`Empty` irrelevance. | Per-former irrelevance avoids adding a third sort/universe axis across DeLaM's 4 layers and code recursor. Re-opened only if a concrete customer forces it (`issues/sprop-inductives-and-squash-bridges.md`). |
| **`SEmpty` vs `Empty`** | Both are uninhabited with definitional η and eliminate anywhere. | Kept separate in `sprop-design.md` §2.2 so strict-prop absurdity stays cleanly distinguished from ordinary `Empty` (reusing `Empty` is explicitly costed as an alternative in §2.2). |
| **Interval `I` / `Path` vs `Id`** | HoTT-I paths over a primitive interval `I` derive `J` with definitional β *and* give computing funext (compatible with `no-uip-model.md`). | Open canonicity/regularity metatheory, ~7 new code-recursor branches, and no Lean/Rocq export realization (`issues/interval-paths-for-funext.md`). |
| **Multimodal Type Theory (MTT) vs DeLaM's 4 layers** | Could unify DeLaM's `□`/layers with a later modality `▷` (guarded recursion) or phase modality (`calf`). | Open research question whether DeLaM's intensional code recursor fits an MTT mode theory (`issues/multimodal-modalities.md`). |
| **Small primitives (`Unit`, `Empty`, `Sum`, `Sigma`, `Nat`) vs `Wf`** | Every one of these can be encoded inside `Wf` (or `IWf`). | Deliberately kept primitive for **definitional η** (`Unit`, `Empty`, `Sigma`), **native `Nat` evaluation**, and clean code-recursor branches. |

---

## 4. Open Issues: Proposed New Rules, Extensions & Metatheory Debt

### 4.1 Proposed New Kernel Rules / Formers (All Waiting on Concrete Pullers or Research)
- **`issues/sprop-inductives-and-squash-bridges.md`** — Whether to add atomic release bridges from `∥P∥` into `sEq`/`sEmpty` or user-declared irrelevant inductives (currently: no customer forcing it; prefer closed per-former bridges over a third sort).
- **`issues/squashed-termination-evidence.md`** — Irrelevant `Acc` / constructive epsilon (`Π f. ∥Σ n. f n = true∥ → Σ n. f n = true`): currently unprovable because `Acc` is relevant and `ElimSquash` targets only squash-headed families (`math-specific-choice` / `choiceType` puller).
- **`issues/constructor-conditions.md`** — Arend-style constructors with definitional rewrite conditions (quotients by confluent normal forms as a kernel former, e.g. canonical polynomials / multisets / reduced `Rat` without losing neutral β).
- **`issues/interval-paths-for-funext.md`** — Primitive interval `I` + `coe` + regularity as a no-UIP-compatible route to computing function extensionality (on record; deferred for canonicity & export cost).
- **`issues/multimodal-modalities.md`** — Whether MTT can host a later modality `▷` or cost/phase modality beside DeLaM's `v < c < p < m` layers.

### 4.2 Existing-Rule Tracking, Spec Gaps & Metatheory Debt
- **`docs/kernel/delam-extensions.md` §17** — Still covers only the 6 v1 MLTT formers + δ; declarative ch. 04-style rules for `SEq`/`SEmpty`/`Squash`, `Vec`/`Fin`/`Wf`, `DVec`/`IWf`, and `M` currently live in their individual design docs (`sprop-design.md`, `wf-former-design.md`, `iwf-former-design.md`, `kernel-coinduction-design.md`, `kernel-m-codes-design.md`) rather than one unified declarative spec.
- **`issues/metatheory-lemma-sweep.md`** & **`docs/kernel/ch05-06-lemma-audit.md`** — Ongoing machine-checking of ch. 05/06 syntactic lemmas and `heather-coq` alignment.
- **`issues/kernel-v1-extensions.md`** & **`issues/kernel-coinductive-types.md`** — Historical tracker issues whose implemented formers are now landed in `term.rs` (check before retiring/closing).
- **`issues/rec-ga-runtime-telescope-check-decision.md`** — Recording the trust decision around `rec_ga`'s telescope tables.
- **`issues/context-program-denotational-equivalence.md`** — Deciding denotational equivalence of differently shaped context programs.
