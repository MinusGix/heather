# `elab-v2` Simple Elaborator Contract (v0, revisable)

Status: **working draft (2026-12-19)**. Companion to [minimal-core-redesign.md](minimal-core-redesign.md), [k1-spec.md](k1-spec.md), and [syntax-v2-spec.md](syntax-v2-spec.md).
Crate target: `crates/elab-v2`.

> **Design rule:** Small, predictable, bidirectional elaborator targeting `K1-ref` (`crates/k1`). **Target ≤ 5,000–7,000 LOC** for the entire v0 elaborator (no tactics/solvers/module codec/lint/codegen inside this crate!). If an old Heather language quirk makes inference fragile, slow, or weird at **mathlib × 100** scale, **change the language quirk rather than layering a fallback chain.**

---

## 1. The 5 Core Invariants (Non-Negotiable for Simplicity)

1. **One declaration-scoped metavariable store + O(1) undo trail:**
   - Every implicit argument, type hole `_`, and level hole `?_l` gets a fresh `MetaId(u32)` scoped to the current declaration.
   - `MetaEntry { ty: Expr, ctx_len: u32, state: Unsolved | Solved(Expr) }`.
   - `LevelMetaEntry { state: Unsolved | Solved(LevelExpr) }`.
   - **No `shift_global(n)` per call! No `Elaborator::clone()` rollback! No `ScopeCells` cloning!**
   - Speculation (when genuinely needed, rare!) uses an append-only undo trail (`trail_len` snapshot → unwind in O(writes)).
2. **Strict bidirectional checking (`infer` / `check`):**
   - `infer(ctx, ast) -> (k1::Expr, k1::Expr /* ty */)`
   - `check(ctx, ast, expected_ty) -> k1::Expr`
   - When `infer` returns `(tm, got)` in `check` mode, emit one unification constraint `unify(ctx, got, expected_ty)`.
   - Zero `OwedChecks` deferred to kernel-gate failure; zero throwaway double-elaborations.
3. **One pattern-fragment unifier with lazy δ + checked assignment:**
   - **Forced solutions before guesses** (following [elaborator-principles-survey.md](../elaborator/elaborator-principles-survey.md) P1–P3):
     - Same rigid head → unify spines positionally.
     - Rigid-rigid mismatch → **lazy δ** (unfold the higher/reducible definition one step, compare again; **no** 17 ad-hoc step budgets!).
     - Flex-rigid / Miller pattern (`?m x₁ … xₙ ≟ t` with distinct bound vars) → **checked `assign`**: verify scope (only `x₁…xₙ` free), occurs check, and type compatibility (`infer(t)` convertible with `?m`'s zonked type).
     - Already-solved meta → **instantiate & compare**, never silent first-write-wins.
     - Non-pattern flex equations → **postpone** on a small constraint queue woken when a blocking meta is solved.
   - **No** 15 `&dyn Fn` spelling-bridge callbacks! With `K1` nominal `IndBlock` & `CoIndDecl`, there is **no `gendefs.rs` and no `unspell`/`respell`**.
4. **Conclusion-first, indexed instance resolution (mathlib × 100 ready):**
   - Instances are stored in a **head-symbol / discrimination index** (NEVER linear scan over all instances in the repo!).
   - Candidate selection **unifies the instance's conclusion against the goal first** (under the undo trail) *before* elaborating premises or invoking the kernel.
   - Zero `resolve` fan-out explosions; zero `build_candidate → kernel_check → throw away` loops.
5. **Every declaration is pure & kernel-gated:**
   - Elaborating declaration `i` reads only an immutable committed `Env` slice + local `MetaStore`.
   - Before committing, zonk all metas (refuse any remaining unsolved meta with its span & expected type!), call `k1::check_decl(&env, &decl)`.
   - Zero `format! → parse → re-elaborate`, zero `display_type == "Nat"` string checks, zero `\0` sentinels, zero `thread_local!` side channels.

---

## 2. What `elab-v2` Covers in v0 (and What It Explicitly Skips)

**In v0 (to run the thin slice):**
- Name resolution (`SymId` → local de Bruijn `Var` or global `Const(u32)` — O(1) hash/flat-map lookup).
- `fn`, `theorem`, `axiom`, `inductive`, `mutual { inductive+ }`, `coinductive` (`IndBlock`, `CoIndDecl`).
- Implicit & named parameters, `inst` (class/instance resolution via head index).
- `match` on `IndBlock` and `Nat` (compiling directly to `Rec` / `ElimNat` with motive synthesis; simple structural recursion via `Below` or direct `Rec`).
- `corec` & `.field` projection on `CoIndDecl` (zero encoding!).
- Dependent `Pi` / `Sigma` / `Unit` / `Empty` / `Id` / `Refl` / `J` / `SEq` / `Squash`.
- Clean diagnostics with byte spans (never pretty-print types just to branch on logic!).

**Explicitly NOT in `elab-v2` v0 (separate crates or later):**
- `omega`, `cutsat`, `ring`, `linarith`, `simp`, `grind`, `host`/`by` OS thread runner.
- `branch_equations`, `function_induction`, `loops` lowering, `datarepr`, `reprgen`, `function_ir_cert`.
- `module_image` binary cache, `lint`, `stats`, `import_usage`.
- `sAcc`/`Fix` (deferred until nominal `IndBlock` + `Below` is measured!).

---

## 3. Freedom to Improve Bad Old Heather Decisions

`elab-v2` workers are **encouraged** to flag (and simplify, documenting any change in the PR/branch notes!) old Heather rules that hurt simplicity or mathlib × 100 scaling — examples:
- Eliminating implicit coercion chains (prefer explicit conversions or uniform typeclass resolution).
- Dropping eager `branch_equations` / `function_induction` generation (should be lazy/on-demand in tactics).
- Requiring minimal annotations on ambiguous recursive/dependent `match` motives instead of heroic multi-pass guesswork.
- Keeping transparent vs. opaque (`reducible` / `semireducible` / `irreducible`) explicit on `Def` so lazy δ has exact definitional height & transparency ordering (mathlib × 100 conversion hygiene!).

---

## 4. Heather-in-Heather & Verified Data Structures Seam

Keep internal stores behind small, clean structs so a future Heather-in-Heather rewrite can swap in verified implementations:
- `MetaStore`: flat `Vec<MetaEntry>` + `Vec<TrailEntry>` (swappable for verified persistent array / union-find).
- `ConstraintQueue`: flat `Vec<Constraint>` woken by `Vec<Vec<ConstraintId>>` (per-meta watch lists).
- `InstanceIndex`: head-symbol trie / discrimination tree (swappable for verified trie).
- `GlobalEnv`: immutable `&Env` of `u32`-indexed declarations (parallel checking across millions of decls).

---

## 5. Thin-Slice Benchmark Gate (Before Any `lib/` Migration)

`K1-ref` + `syntax-v2` + `elab-v2` is **proven** when it checks, end-to-end, cleanly, and with **total LOC < 15k**:
1. `Nat`, `Bool`, `Option`, `List` (with basic induction/append/map/length theorems).
2. `Sigma`-based record + universe-polymorphic identity/functor.
3. One indexed inductive (`Vec` or `Fin` or `Eq`-indexed family) — verifying no-K/positivity/indices.
4. One `mutual` inductive block (e.g., even/odd or tiny expression/stmt AST).
5. One `CoIndDecl` (infinite `Stream` or tiny `ITree` with `corec` and finite observation via `Proj`).
6. One small slice from `c0` (proving real bootstrap-relevant code feels great on `K1`).
7. Negative controls: ill-typed, unsolved meta, non-positive inductive, K attempt, open `corec` termination.
