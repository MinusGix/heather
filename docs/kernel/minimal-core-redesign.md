# Minimal Core & Simple Elaborator Redesign (`K1` Handoff)

Status: **design discussion / handoff note (2026-12-18)**.
Prepared to connect two converging audits:
1. **DeLaM / self-reference audit** (why Heather no longer needs 4-layer DeLaM, Tarski duplication, or `rec.rs`).
2. **Elaborator & syntax audit** (`crates/syntax` + `crates/elab` = 225,641 LOC; how to shrink the frontend core ~40–100× toward a Zig-like parser and simple elaborator).

> **Goal:** A minimalist, fast, layer-free core kernel + a drastically simpler, modular, Zig-like parser and elaborator — **without increasing formal strength** (keeping predicative universes, no K/UIP, and coinduction via negative multi-field coinductive records `CoIndDecl`), engineered to **scale cleanly to mathlib × 100** (millions of functions & theorems) and stay ready for a future **Heather-in-Heather** rewrite with verified fancy data structures.

---

## 1. The Shared Root Cause

Both audits independently hit the **same root cause**:

- `crates/kernel/src/` is **58,910 LOC** (vs. `crates/core-kernel` `K0` at **5,706 LOC** total, **4,317 LOC** excluding `wire.rs` + `k0_check.rs`).
- `crates/elab/src/` is **204,873 LOC** + `crates/syntax/src/` **20,768 LOC** = **225,641 LOC**.
- Nearly **half** of the elaborator's core bloat (~51k LOC: `inductive.rs`, `wf.rs`, `iwf_*`, `infinitary.rs`, `codata.rs`, `gendefs.rs`, `measure.rs`, `measure_lex.rs`, `loops.rs`) is the encoding tax of **no nominal inductives + anonymous `Sum`/`Wf`/`IWf`/`W` lowering + un-irrelevant `Acc`**.
- Meanwhile, **DeLaM's modal layer is practically unused**:
  - **Zero** real uses of `match code` / `ElimCodeTy` / `ElimCodeTm` in `lib/` or `examples/` (`certgen_code.hthr` was deleted in B2, 2026-10-24).
  - **Zero** uses of `UPi` / `ULam` / `UApp` in `lib/`.
  - Only **two** non-test `meta fn` files exist (`lib/lang/vec_code.hthr`, `lib/lang/subtype_code.hthr`), and both are just closed generic MLTT functions wrapped in `CtxLam g. box { ... }` because `TyPi` couldn't place a layer-`p` type inside layer-`c` code.
  - Real metaprogramming (`Tac<A>` over `Expr`), verified compilation (`owned fn → Body/Stmt`, `runtime fn → FunctionIR → bytes_level`), and self-verification (`K0` + `lib/c0/k0_spec.hthr` + `k0_alg.hthr` + `k0_5_*.hthr`) **all abandoned DeLaM** and work far better on ordinary inductive ASTs/IRs.

**Key insight:** You can't analyze raw pure logic to recover compiler/tactic intent anyway — pure logic erases widths, ownership, mutation, layout, syscalls, variable identities, and global names. The arrow that actually works is:
- **Compilation:** `surface → high-level inductive IR (Body / FunctionIR) → proved lowering → x86-64` + source-pinning proof back to the pure function.
- **Tactics:** `goal → Tac<A> over surface Expr → kernel-checked proof term`.
- **Self-verification:** `ordinary inductive Expr/K0Expr → check(d) = true → Derivable_Spec(d)` (no Gödel barrier for relative soundness).

Because of this, **DeLaM + anonymous lowering is pure cost with no real customer left.**

---

## 2. Target Kernel Theory (`K1`): Minimalist & Same-or-Lower Formal Strength

Start from **`K0`'s design** (`crates/core-kernel/`): layer-free, Russell-style, `#![forbid(unsafe_code)]`, zero runtime deps, clean `.k0`-style wire format, and a tiny declarative spec with a Lean twin.

### 2.1 What is IN

| Feature | Representation / Rule | Strength vs. current Heather |
|---|---|---|
| **Universes** | Predicative, non-cumulative `Sort(l) : Sort(l + 1)` with **tiny canonical `LevelExpr`**: max-of-offsets `{ constant: u64, params: [(u16, u64)] }` (no arbitrary recursive tree; ~40 LOC for normalize/eq/leq/subst). | Same (strictly smaller than `ω` + `UPi`). |
| **Decl-level universe polymorphism** | `Const(id, [l⃗])` (Lean/Rocq style) instead of layer-`m`-only `UPi`. | Same; strictly more usable for normal library code. |
| **Variables & globals** | Single local de Bruijn `Var(u32)` + closed absolute `Const(u32)` (O(1) flat table lookup, no `GlobalVar` `Σ; Ψ'` split, no `LocalSubst`). | Same (simpler & mathlib × 100 friendly). |
| **Functions** | `Pi` / `Lam` / `App` with β + definitional η. **Minimal annotations** (no redundant `dom_level`/`cod_level`/`dom`/`cod` on `App`). | Identical. |
| **Pairs & finite types** | `Sigma`/`Pair`/`Fst`/`Snd` (β + definitional η), `Unit^l`/`Triv^l` (η), `Empty^l`/`ElimEmpty` (η). *(Or single-ctor nominal records with η — see §5.)* | Identical. |
| **Equality** | Intensional `Id^l(T; a; b)` (`Refl`, Paulin–Mohring `J`, **no K / no UIP**). | Identical (preserves `no-uip-model.md`). |
| **Strict propositions** | `SEq` / `SRefl` (**no `transp`**), `SEmpty` / `ElimSEmpty`, `Squash` / `MkSquash` / `ElimSquash` / `UnsquashEmpty`. | Identical (already conservative / `ZFSet` & `Gpd` safe). |
| **Naturals** | `Nat` / `Zero` / `Succ` / `ElimNat` + compact `NatLit` spelling (for O(1) tags & speed). | Identical. |
| **Nominal inductives** | **One** minimal declaration form: `IndBlock { univ_params, params, members: Vec<IndDecl> }` (1-element block = ordinary inductive; no special mutual path!). Strictly-positive, predicative, indexed, **no K**, **no nested inductives in v1**, **no IR/II**. | **Same** as `W` + `Id` + `Σ` + `+` + `Unit` + `Empty` (conservative representation shift). Zero `D#members`/`D#mutual` helper bloat at scale. |
| **Coinduction (negative)** | **`CoIndDecl`** (multi-field negative coinductive records: `params`, `indices`, `fields`, `Corec` + `Proj`): **β only under `Proj`, NO η, NO syntactic guardedness checker**. | **Same** (greatest fixed points in `ZFSet` / accessible functors in `Gpd`; keeps conversion decidable; zero `Σ`/`Sum` encoding tax!). |
| **Optional: `sAcc` + guarded `Fix`** | *Only if proved safe first* (§2.3): proof-irrelevant accessibility witness with singleton elimination guarded on `Acc.intro`. | Same in `ZFSet` (proof is a subsingleton); **needs proof check** for `Gpd`, open conversion, and SR before committing! |

### 2.2 What is OUT (Deleted Permanently)

- **All of DeLaM:** layers `v < c < p < m`, `□`/`CodeTy`/`CodeTm`, `BoxTy`/`BoxTm`, `LetBoxTy`/`LetBoxTm`, `CtxPi`/`CtxLam`/`CtxApp`, `TyPi`/`TyLam`/`TyApp`, `UPi`/`ULam`/`UApp`, `GlobalTy`, `LocalSubst` (`·`, `wk^k_g`, `δ, t/x`), `GlobalSubst`, `UnivSubst`, `Defs::opaque` vs `transparent`, and **`rec.rs` (5,740 LOC, 65/66 branches)**.
- **Tarski duplication:** `Type` vs `Term` split, `El`, and duplicate `Tm*` codes for every type former.
- **Full-annotation bloat** on `App`/`Fst`/`Snd`/`Case`/`J`/`ElimNat` (existed solely for `rec.rs`).
- **Anonymous lowering primitives** once nominal inductives land: `Vec`/`Fin`/`DVec`/`Wf`/`IWf` can retire as kernel formers (or `Vec` can remain only if compact `BitVec` wants it; note `K0` already derives `Vec`/`Fin`/`nth` from `ElimNat` in ~30 lines!).
- **Strength-increasing features (hard red lines):** no `K`/UIP axiom, no `transp` into relevant types, no impredicative `Prop`, no inductive-inductive or inductive-recursive types, no QIITs, no coinductive η, no syntactic guardedness checker.

### 2.3 Exact Proof-Theory Caveats to Check Before Freezing

1. **Mutual & infinitary nominal inductives:**
   - Strictly-positive finitary/infinitary indexed inductives (including `itree`-style tier-2 `W` trees and mutual blocks) are standard predicative initial algebras — **zero increase in proof-theoretic strength** over `W + Id` (which Heather already has).
   - **Check:** Positivity checker must stay tiny and crystal clear (no nested inductives through arbitrary type constructors in v1; allow only `Pi` with the inductive strictly positive in the codomain, or simple `Ind` parameters).
2. **`sAcc` + guarded `Fix` (vs. `recursion-at-the-top` `Below`):**
   - `Acc` is mathematically a subsingleton (with funext: `Acc.intro f₁ = Acc.intro f₂` by well-founded induction).
   - **Trap:** Unrestricted unfolding of `Fix` on open terms loops forever; unrestricted `sAcc` elimination into relevant `Type` without checking `Acc.intro` needs care for subject reduction and `no-uip-model.md` (because `Gpd` has funext, `sAcc` should be a discrete subsingleton, *not* a new source of UIP on arbitrary types — verify!).
   - **Safer fallback:** Keep `Acc` as an ordinary nominal inductive (or `Below` from `docs/language/recursion/recursion-at-the-top-design.md`) and avoid adding any special `Fix` rule to `K1` at all until proven needed. With nominal inductives, `Below` is much simpler and smaller anyway!
3. **Coinduction (`M` vs. nominal `CoInductive` records):**
   - `M` is **one** former, already designed (`docs/kernel/kernel-coinduction-design.md`), needs zero guardedness checker, has trivial β (`out(corec ...) ⇝ ...`), and has **no η** (keeps conversion decidable).
   - Nominal coinductive records (multi-field `out` projections + `corec` without η) are a slight ergonomic upgrade if users write many codata types, and can also be compiled directly to `M` in the elaborator with almost zero code. Check which is simpler in `K1`!
4. **Irrelevance interactions (`SEq`/`SEmpty`/`Squash`):**
   - Keep `K0`'s clean pattern (already verified unconditionally consistent in `CoreKernel/Spec/CheckConsistency.lean` via `ZFSet.{4}`!).
   - If `K1` keeps nominal `Inductive` + `M`, port `Consistency.lean`'s model structure (predicative initial algebras + greatest fixed points in `ZFSet.{4}`).

---

## 3. Keeping Speed Without Re-Growing a 59k LOC Kernel

The user explicitly cares about **speed**. Do **not** sacrifice speed — get it cleanly via **architecture, not hacks**:

1. **Free speedups from nominal inductives alone:**
   - Eliminates `Θ(n²)` lowered `Sum`/`Wf` types copied `Θ(arms)` times per match.
   - Eliminates exponential record projections (`theorem-field-projection-oom`).
   - Eliminates `gendefs.rs` (4,994 LOC), `unspell`/`respell` (440+ sites), and spelling-bridge callbacks in unification.
   - O(1) constructor tag dispatch and tiny proof terms → dramatically less allocation, shifting, hashing, and conversion work.
2. **Keep the two-tier kernel discipline (established by `K0`):**
   - **Reference checker (`K1-ref`):** zero accelerations, ~3–5k LOC Rust + Lean 4 twin, human-auditable, cross-checkable.
   - **Fast checker (`K1-fast`):** implements the **exact same declarative spec**, with a small, principled set of accelerations:
     1. **Environment machine / closure values** (avoids eager substitution copying on β).
     2. **δ-lazy same-head rendezvous + conversion memo** (the single biggest win on real proof terms).
     3. **Compact `NatLit` + `NatRun` (saturated successor runs)** for O(1) / O(bits) natural arithmetic and tag comparison.
     4. **Optional (only if profiling demands it):** `BitRun` / compact bitvector literals.
   - **Do NOT port upfront:** probe classifiers (`eval/probe.rs`), bit transducers (`eval/transduce.rs`), `Passed` spines, `eta_before_unfolding`, `ClosedPairs`, or `lockstep` spellings. Re-profile on the **nominal** kernel first — half of those existed purely to survive anonymous `Σ`/`Vec`/`Wf` encodings!
3. **Never let `K1-fast` change the declarative rules.** Every acceleration must be a representation change or strategy change (same verdicts, checked by a differential oracle against `K1-ref`).

---

## 4. Simplifying the Elaborator & Parser (~100× Simpler Architecture)

Summary of the other session's audit, integrated with `K1`:

### 4.1 Current Footprint (`crates/syntax` + `crates/elab` = 225.6k LOC)
- Inductives / codata / WF / decreases / loops / gendefs: **~51–54k LOC (~24%)** → *collapses radically under `K1`!*
- Tactics / solvers / rewriting / host: **~43.6–45.2k LOC (~20%)** → *extract out of core elab!*
- Core inference / unify / match / dispatch / traits: **36.2k LOC (16%)** → *shrinks heavily with real decl-scoped metas!*
- Module IO / image codec / parallel / demand: **23.7k LOC (10.5%)** → *extract out of core elab!*
- Core elab state & orchestration: **22.8k LOC (10%)**
- `crates/syntax/src`: **20.8k LOC (9.2%)** → *Zig-like LL(1) target: ~3–4k LOC!*
- Lint / display / stats / tooling: **12.8k LOC (5.7%)** → *extract out of core elab!*
- Codegen / datarepr / reprgen / IR certs: **11.4k LOC (5.0%)** → *extract out of core elab!*

### 4.2 Target Crate Split
```text
heather-syntax        (~3–4k LOC)   dumb LL(1), line-independent, zero-backtracking parser + typed AST
heather-kernel        (~4–6k LOC)   K1-ref (zero-accel, layer-free, nominal inductives + M)
heather-kernel-fast   (separate)    optional fast evaluator/checker against same declarative spec
heather-elab          (~5–10k LOC)  decl-scoped metas + undo trail + constraint queue + single unifier + nominal inductive/match elab
heather-modules       (separate)    module graph, image codec, incremental cache, parallel checks
heather-tactics       (separate)    omega, ring, linarith, cutsat (ONE solver stack!), simp (head-indexed)
heather-host          (separate)    persistent worker (no OS thread per `by`), direct AST (no format!→parse)
heather-codegen       (separate)    datarepr, reprgen, function_ir_source, owned reflection bridge
heather-tooling       (separate)    lint, display, stats, import_usage
```

### 4.3 Concrete Frontend Fixes (Weighted by Speed + Simplicity)
1. **Kill `format! → parse → re-elaborate` round trips** (`omega_cert.rs`: 248 `format!`, 27 `parse_generated_expr`; `ring.rs`: 23 `parse_expr`; `linarith.rs`: 5 `parse_expr`; `rewrite/`: 9+ `parse_file`; `host.rs::arith_request`). Also kill `display_type == "Nat"` checks (`host.rs:5675`, `omega_cert.rs:6833`).
2. **Persist `host.rs`'s worker** instead of spawning an OS thread + 2 `mpsc` channels on every `by` tactic (`host.rs:1980-2052`).
3. **Kill throwaway double-elaborations** (`known_guards.rs:107,209`, `checking.rs:640-677`).
4. **Zig-like parser cut (breaks surface syntax slightly, huge clarity win):**
   - Disambiguate generics (`f::<T>(x)` or `Vec(T)` instead of `Vec<T>`) → kills `spec_failed` packrat backtracking, 5-flag memo key, `tight()`, lexer `>>` hack, and `roles.rs` (684 LOC).
   - Unify expr/ty into one Pratt precedence table.
   - Uniform tactic statement head (`tactic args;`) + drop `on_names_ahead` forward scan.
   - Move `imperative`/`try_lower`/`section`/`assuming` to a post-parse AST desugar pass; move `loop_measure.rs` out of `crates/syntax`.
   - Replace all 41 `\0`-prefixed sentinel `Var(String)`s and the `callee.span != condition.span` side channel (`surface.rs:232`) with real typed AST nodes.
5. **Decl-scoped metavariable store** (replaces call-local `shift_global(n)` scratch worlds):
   - Single meta store + O(1) undo trail + constraint queue + one matcher/unifier (lazy δ, checked assign, **conclusion-match-before-build** in instance search).
   - Deletes `apply_implicit` 6-phase restarts, `OwedChecks`, 57 `.probe()` `ScopeCells` clones, `is_checking_only`, and 6 `Elaborator::clone()` sites.
6. **Nominal inductives + simple structural recursion (`Below` or `sAcc`)** deletes:
   - 6× `build_ctor*`, 7× `elab_match_*`, 5× arm builders, 7× case-tree builders, 2× no-confusion.
   - `gendefs.rs` (4,994 LOC) and 440+ `unspell`/`respell` sites.
   - ~2,800 LOC of `f#ext`/`f#irrel`/`f_unfold`/`f#step`/`f#done` in `measure.rs` (if `sAcc` or clean `Below`).
7. **Consolidate solvers:** 3 CutSat stacks → 1; 3 Fourier–Motzkin impls → 1; head-index `simp_only`; retire `relational_context/`.

---

## 5. Settled Decisions (2026-12-19) & Remaining Open Choices

1. **Kernel lineage — SETTLED:**
   - Keep `crates/core-kernel` (`K0`) untouched as the verified anchor. Build `K1` in a clean new crate (`crates/k1`) borrowing `K0`'s discipline (`#![forbid(unsafe_code)]`, zero deps, flat wire format, `loose_bvars`, metered subst). Do *not* mutate `crates/kernel` in place toward `K1`.
2. **Nominal inductive shape — SETTLED:**
   - One flat `IndBlock { univ_params, params, members: Vec<IndDecl> }` form (1-member block = ordinary inductive; zero special mutual path, immediate `u32` ctor tags, zero `D#members`/`D#mutual` helper defs at mathlib × 100 scale). Strictly positive, predicative, **no K**, **no nested inductives in v1**.
3. **Coinduction shape — SETTLED:**
   - **`CoIndDecl`** (negative multi-field coinductive records with `Corec` + `Proj`, β only under `Proj`, **no η**, no guardedness checker). Zero `Σ`/`Sum` encoding tax for streams/ITrees/processes.
4. **Universe levels in `K1-ref` — SETTLED:**
   - Tiny canonical `LevelExpr` (max-of-offsets: `{ constant: u64, params: Vec<(u16, u64)> }`) from day 1, so decl-level universe polymorphism works cleanly without recursive level-tree blowup.
5. **Builtin `Sigma`/`Unit`/`Empty`/`Nat` vs. all-`IndBlock` — OPEN DEFAULT:**
   - Default: keep `Sigma` + `Unit` + `Empty` (definitional η) and `Nat` (`NatLit`/`NatRun`). Keep `Vec`/`Fin`/`Wf`/`IWf`/`W` **out** of `K1` (add compact `BitVecLit` only if profiling later demands it).
6. **Recursion / `Acc` irrelevance — SETTLED DEFAULT:**
   - Start with ordinary `Acc` + `recursion-at-the-top` `Below` (zero extra kernel rule). Revisit `sAcc` + guarded `Fix` only if ergonomics/profiling show pain *after* nominal inductives land.
7. **Language redesign freedom — SETTLED:**
   - `elab-v2` and `syntax-v2` are **explicitly allowed to change bad old Heather language decisions** that hurt inference, ergonomics, or **mathlib × 100** scaling (millions of decls). Keep boundaries revisable — don't overpin interfaces before the thin slice talks back.
8. **Heather-in-Heather readiness — SETTLED:**
   - Favor clean, flat-ID / arena-friendly / phase-separated boundaries so a future Heather-in-Heather rewrite can drop in **verified fancy data structures** (table-driven/incremental/GLR/Earley/combinator parsers, verified discrimination tries, hash-consing, verified union-find/e-graphs) without changing the theory.

### Companion Specs & Orchestration
- Kernel spec (revisable v0): [k1-spec.md](k1-spec.md)
- Zig-like syntax & AST spec (revisable v0): [syntax-v2-spec.md](syntax-v2-spec.md)
- Simple elaborator contract (revisable v0): [elab-v2-spec.md](elab-v2-spec.md)
- Codex Cloud lanes, review loop & handoff ledger: [k1-lanes.md](k1-lanes.md)

---

## 6. Suggested Staged Plan

Each rung is small, independently testable, and leaves the existing working stack intact until replaced:

1. **Rung 0 — Write the `K1` declarative spec (1 page):**
   Exact grammar, typing rules, reduction rules, conversion rules, positivity check, and `no-uip-model` / `ZFSet` strength check (especially for `IndDecl`, `M`/`CoIndDecl`, and `sAcc` if proposed).
2. **Rung 1 — Minimal `K1-ref` (~3–5k LOC Rust, zero accel, forked from `K0`'s style):**
   Unit tests + negative soundness controls + benchmark on hand-constructed / translated `std` (`Nat`, `List`, `BitVec`), `M` codata (`ITree`), and one `c0` module.
3. **Rung 2 — Minimal `K1-fast` (only the 3 core accelerators):**
   Closure/env machine + δ-lazy same-head rendezvous + conversion memo + `NatRun`. Differential-tested against `K1-ref`. Measure **real** time/memory vs. `crates/kernel` (58.9k LOC) and `K0` (5.7k LOC).
4. **Rung 3 — Prototype dumb Zig-like parser + decl-scoped elab (~5–10k LOC):**
   LL(1) parser (no packrat, no `tight()`, no `\0` sentinels), decl-scoped meta store + undo trail + single unifier, direct `IndDecl` & `match` lowering (no `gendefs.rs`, no `unspell`/`respell`). Check `std` + a small `owned fn` slice end-to-end.
5. **Rung 4 — Separate non-elab crates & kill current hot hacks (can also happen in parallel):**
   Regardless of `K1`'s timeline, extracting `heather-tactics`/`heather-host`/`heather-modules`, killing `format! → parse → re-elab`, persisting the `host.rs` worker, and fixing double-elabs pay off immediately on the existing repo.
6. **Rung 5 — Lean 4 twin + soundness/consistency proof for `K1-ref`**, then decide cutover from `crates/kernel` + `K0` → `K1`.

---

## 7. Non-Goals / Red Lines

- Do **not** delete `K0` (`crates/core-kernel`) or its Lean 4 proofs until `K1` matches/exceeds its verified corpus.
- Do **not** touch `lib/native/bytes_level/` or `lib/std/tactic/` internals while prototyping `K1` — those are proven working assets whose inputs/outputs stay clean.
- Do **not** re-introduce DeLaM, `rec.rs`, Tarski `El`, `LocalSubst`, or `gendefs.rs` into `K1`.
- Do **not** add `K`/UIP, `transp` into relevant types, impredicative `Prop`, IR/II types, or coinductive η.
- Do **not** rewrite all 225k LOC in one shot — prove the new kernel + parser + elab core at **<15k LOC total** first on real modules (`std`, `ITree`/`M`, `c0`), with speed measured.
