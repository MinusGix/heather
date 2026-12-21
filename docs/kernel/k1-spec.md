# `K1-ref` Core Kernel Specification (v0, revisable)

For the implemented rules, proof obligations and model bounds, see [K1-ref metatheory](k1-metatheory.md).

Status: **working draft (2026-12-19)**. Companion to [minimal-core-redesign.md](minimal-core-redesign.md).
Crate target: `crates/k1` (`#![forbid(unsafe_code)]`, zero runtime deps, `K0` discipline).
Do **not** modify `crates/core-kernel` (`K0`) or `crates/kernel`.

> **Design rule:** Smallest clear layer-free Russell MLTT with **nominal mutual indexed inductives (`IndBlock`)** and **negative multi-field coinductive records (`CoIndDecl`)**, same-or-lower formal strength than current Heather (**no K/UIP, no IR/II, no impredicative `Prop`, no coinductive η, no guardedness checker**). This is a **living spec** — if a rule creates a soundness hole or unnecessary complexity, propose the cleaner rule rather than patching around it.

---

## 1. Universe Levels (`LevelExpr`)

Tiny canonical **max-of-offsets** form (zero recursion, O(k) normalize/eq/leq/subst):

```rust
pub struct LevelExpr {
    /// Constant floor (c in max(c, p_i + k_i)).
    /// Canonical invariant: `constant >= max_i k_i` (since p_i >= 0 implies
    /// p_i + k_i >= k_i, so raising `constant` to `max_i k_i` never changes value).
    pub constant: u64,
    /// Strictly sorted by param index; at most one entry (max offset) per param.
    pub params: Vec<(u16, u64)>,
}
```
- `zero()` = `{ constant: 0, params: [] }`.
- `succ(l)` = increment `constant` and every offset `k` by 1 (checked `u64` overflow).
- `max(a, b)` = sorted merge taking max offset per shared `p`, then `constant = max(a.constant, b.constant, max_offset)`.
- `is_leq(a, b)` (exact for all `p_i ∈ ℕ`):
  `a.constant <= b.constant` AND `∀(p, ka) ∈ a.params, ∃(p, kb) ∈ b.params. ka <= kb`.
  *(Because both sides are canonicalized with `constant >= max_j kb_j`, `b`'s minimum value over `ℕ` is literally `b.constant`, so syntactic equality equals semantic equality too!)*
- `subst(l, args)` = instantiate each `(p, k)` with `args[p] + k` (checked overflow) and fold with `max`.
- `const_only` check (`params.is_empty()`).

> This canonicalization is ~50 LOC total, handles `max`/`succ`/`param` exactly, and never builds recursive level trees. Include unit tests for `max(1, p)` vs `max(0, p+1)` (`1 ≤ p+1` holds!), `max(2, p+2)` == `max(0, p+2)`, and overflow checks.

---

## 2. Core Expressions (`Expr` / `Node`)

Russell-style, single sort, **no Tarski `El` split**, **no layers/modal operators**, **no `LocalSubst`/`GlobalSubst`**:

- **Variables & globals (mathlib × 100 ready):**
  - `Var(u32)` — local de Bruijn index (never shifted for globals!).
  - `Const(u32, Vec<LevelExpr>)` — closed absolute global declaration ID + universe args. O(1) array lookup; **never shifts** when new declarations are added (even across millions of decls).
- **Sorts:** `Sort(LevelExpr)` — `Sort(l) : Sort(succ(l))`, **non-cumulative**.
- **Functions (β + definitional η):** `Pi(Box<Ty>, Box<Ty>)`, `Lam(Box<Ty>, Box<Term>)`, `App(Box<Term>, Box<Term>)`.
- **Dependent pairs & finite η types:**
  - `Sigma(Box<Ty>, Box<Ty>)`, `Pair(Box<Term>, Box<Term>)`, `Fst(Box<Term>)`, `Snd(Box<Term>)` (β + definitional η).
  - `Unit(LevelExpr)`, `Triv(LevelExpr)` (η).
  - `Empty(LevelExpr)`, `ElimEmpty(LevelExpr, Box<Ty>, Box<Term>)` (η or standard eliminator).
- **Intensional Equality (NO K / NO UIP):**
  - `Id(LevelExpr, Box<Ty>, Box<Term>, Box<Term>)`
  - `Refl(LevelExpr, Box<Ty>, Box<Term>)`
  - `J(Box<Term> /* motive */, Box<Term> /* base */, Box<Term> /* eq */)` — Paulin–Mohring `J`, reduces only on `Refl`. *(Exact explicit args chosen to make `infer` syntax-directed with zero guessing; keep minimal!)*
- **Strict propositions (conservative, `K0`-compatible):**
  - `SEq`, `SRefl` (**no `transp`** into relevant types!)
  - `SEmpty`, `ElimSEmpty`
  - `Squash`, `MkSquash`, `ElimSquash`, `UnsquashEmpty`
- **Naturals (built-in for O(1) tags & `NatLit`):**
  - `Nat`, `Zero`, `Succ(Box<Term>)`, `NatLit(u64)`, `NatBig(Vec<u64>)` (at least 2^64, as 64-bit words from the lowest, the last not 0), `ElimNat(Box<Term> /* motive */, Box<Term> /* base */, Box<Term> /* step */, Box<Term> /* target */)`.
- **Nominal mutual indexed inductives:**
  - `Ind(u32 /* block_id */, u16 /* member_idx */, Vec<LevelExpr>, Vec<Term> /* params+indices */)` — or just `Const(decl_id, levels)` applied via `App`! **Wait: prefer reusing `Const(id, levels)` + `App` spine for `Ind`, `Ctor`, `CoInd`, `Proj`**, so conversion/substitution/pattern-matching/discrimination-trees have **one uniform application head representation**!
  - Dedicated eliminator/intro nodes only where needed for unambiguous typing:
    - `Rec(u32 /* block_id */, u16 /* member_idx */, Vec<LevelExpr>, Vec<Term> /* params */, Box<Term> /* motive(s) */, Vec<Term> /* minor premises */, Vec<Term> /* indices */, Box<Term> /* target */)` (or `Const(rec_id, levels)` applied to spine — **even simpler!** Every `IndBlock` registers `Ind_i`, `Ctor_{i,c}`, `Rec_i` as ordinary `Const` entries whose reduction rules live in `Env::decl(id)`!).
    - **Same for `CoIndDecl`:** registers `CoInd`, `Proj_f`, `Corec` as ordinary `Const` entries (no bloat in `Node` enum!).
- **Metadata on every `Arc<Node>` / arena node (just like `K0`):**
  - `loose_bvars: u32` (exact or upper bound, enables O(1) skip in `subst`/`shift`).
  - `hash: u64` (structural hash for fast equality reject and future hash-consing).
  - **Representation note (Heather-in-Heather):** keep node construction behind a tiny constructor API so `K1-ref` can use `Arc<Node>` or a flat `Vec<Node>` arena (`ExprId(u32)`) cleanly — flat arena is strongly preferred if it stays simple, because it maps 1-to-1 to Heather-in-Heather buffers!

---

## 3. Declarations (`Decl`)

```rust
pub enum Decl {
    /// Transparent definition (or opaque theorem if `body: None` after checking,
    /// wait: theorems are checked then stored with `transparent: false` or `Axiom`).
    Def { univ_params: u16, ty: Expr, body: Expr, reducible: bool },
    Theorem { univ_params: u16, ty: Expr, proof_checked: bool /* body discarded or retained separately */ },
    Axiom { univ_params: u16, ty: Expr },
    IndBlock(IndBlock),
    CoInd(CoIndDecl),
}
```
- **`IndBlock { univ_params: u16, params: Vec<Ty>, members: Vec<IndDecl> }`**:
  - Each `IndDecl` has `indices: Vec<Ty>`, `sort: LevelExpr`, `ctors: Vec<CtorDecl>`.
  - Each `CtorDecl` has `fields: Vec<FieldDecl>` (each field either non-recursive or recursive at `(member_idx, rec_args_tele, index_args)`), `result_indices: Vec<Expr>`.
  - **Strict positivity check (tiny, crystal clear):** recursive occurrences of any member `Ind_j` appear ONLY in the final codomain of a `Pi`-telescope inside a constructor field (never to the left of an arrow, never inside an index, never nested inside another inductive in v1).
  - **Universe check (predicative):** Uniform parameters are shared across the block and need only be well formed. For each member, every field type and every index domain must have level `≤ member.sort`. Check each index domain under the parameters and preceding indices.
  - **Elimination rule (`Rec_i`):** eliminates into any motive sort `l_m` (arbitrary universe — **no K**: motive abstracts over indices and target `t : Ind_i(p⃗, idx⃗)`). ι-reduction fires **only** when the target is headed by `Ctor_{i,c}(p⃗, f⃗)`.
  - **No nested inductives in v1, no IR/II, no UIP/K.**
- **`CoIndDecl { univ_params: u16, params: Vec<Ty>, indices: Vec<Ty>, sort: LevelExpr, fields: Vec<CoFieldDecl> }`**:
  - Each `CoFieldDecl` has its own field type (which may depend on `params`, `indices`, and **earlier fields** of `self`? Yes, standard negative record telescope — or restrict recursive self-occurrences to strictly positive `Pi` codomains, i.e., `∀ x⃗. CoInd(p⃗, idx⃗(x⃗))`, returning a `CoInd` in covariant position!).
  - **State-coalgebra intro (`Corec`):** given a state family `S : (idx⃗) → Sort(l_s)`, initial state `s`, and a step function per field (producing non-recursive value or next state `S(idx'⃗)` for recursive positions), produces `CoInd(p⃗, idx⃗)`.
  - **Reduction rule (negative, NO η, NO guardedness checker):**
    `Proj_f(p⃗, idx⃗, Corec(S, steps, idx⃗, s)) ⇝ step_f(idx⃗, s)` (with recursive state positions wrapped back in `Corec(S, steps, ...)`).
    - **Crucial:** `Corec` NEVER reduces on its own — **only under `Proj_f`**. That guarantees decidable weak-head normalization and completely removes any need for a syntactic guardedness checker!
  - **No η** for `CoIndDecl` (two `CoInd` terms are convertible only if they reduce to identical `Corec`s or equal neutrals).
  - **Universe check (predicative):** Uniform parameters need only be well formed. Every field type and every index domain must have level `≤ sort`. Check each index domain under the parameters and preceding indices. The state family `S` is a parameter to `Corec` and is never stored in `CoIndDecl`.

*(Note: verify `IndBlock` + `CoIndDecl` carefully in `ZFSet` & `Gpd` before claiming full formal parity: strictly-positive predicative indexed mutual inductives are initial algebras, negative indexed `CoIndDecl`s are Petersson–Synek final coalgebras `M` flattened into records; zero increase in strength.)*

---

## 4. `K1-ref` Rules & Non-Goals

- **Zero accelerators in `K1-ref`:** plain recursive/iterative WHNF, eager metered substitution, structural conversion with δ/β/ι/proj/η, no `NatRun`, no `BitRun`, no `probe.rs`, no `transduce.rs`, no conversion memo, no `Passed` spines.
- **Keep `K1-ref` ≤ 4–5k LOC** (including unit tests + negative controls + tiny flat binary wire format).
- **Mandatory negative soundness controls:**
  - `K` / UIP unprovable (refuse eliminator that fixes `a = b` with `Refl`).
  - Non-strictly-positive `IndBlock` and `CoIndDecl` rejected (both direct negative `D → Empty` and indirect via `Pi` domain).
  - Non-predicative universe violation rejected (`field : Sort(l+1)` inside `Sort(l)`).
  - `Corec` does NOT unfold without `Proj_f` (infinite coinductive stream check terminates cleanly).
  - `SEq` has no `transp` into `Type`.
  - K1 fails closed on fuel, depth or universe arithmetic beyond `u64::MAX`. Both nominal forms check all index bounds with `is_leq` before staging any signatures. Incomparable levels fail the check.
  - Fuel exhaustion NEVER admits a declaration as checked (sound skip/poison, matching `K0`).
- **Mathlib × 100 readiness check:**
  - `Env` stores `Vec<Decl>` indexed by `u32` (O(1) lookup).
  - Checking declaration `i` takes `&Env` (immutable slice of `< i`), so checking is **embarrassingly parallel** by construction.
  - `Const` never shifts when new declarations are appended.
