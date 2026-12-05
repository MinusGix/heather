# Inductives & Codata: How Surface Datatypes Compile to the Kernel

Last updated: **2026-12-05**.

Heather's kernel has **no general user-declared inductive datatype
declarations** (see [`docs/kernel/type-theory-ledger.md`](../kernel/type-theory-ledger.md)).
Instead, the elaborator compiles every surface `inductive`, `record`, and
`codata` declaration down to the kernel's small fixed set of primitive formers
(`Unit`, `Empty`, `Sum`, `Sigma`, `Nat`, `Vec`, `Fin`, `DVec`, `Wf`, `W`,
`IWf`, `M`) and emits ordinary checked constructors, recursors, and
no-confusion/injectivity lemmas.

---

## 1. Lowering Tiers at a Glance

| Surface Shape | Kernel Target | Why This Target | Deep-Dive Spec |
|---|---|---|---|
| **Records** (1 ctor, non-recursive) | Right-nested `Sigma` (+ `Unit` if empty) | Gets **definitional η** (`r ≡ R(r.a, r.b)`) and fast field projection. | `docs/language/record-type-values.md` |
| **Tier 0: Finitary non-recursive enums** (`Bool`, `Option`, `Result`, `TokKind`, …) | Nested `Sum` / `Unit` / `Sigma` | Zero fixed-point overhead; direct `Case` elimination. | `inductive-tier0-lowering.md` |
| **Tier 1: Unindexed finitary recursive** (`List<A>`, `Tree<A>`, ASTs) | `Wf^l(x : S). n` with children in `Vec` | `Vec` reduces to `Sigma`/`Unit`, giving **constructor η without funext** (`Pi` has no η, so `W` would block conversion bridges). | `inductive-tier1-wf-lowering.md`, `branching-inductives-choice.md`, `wf-shape-code-design.md` |
| **Tier 2: Unindexed infinitary recursive** (`k : (y : A) → D`, e.g. `ITree`, `Tac<A>`) | `W^{l,l'}(x : S). P` | Arbitrary branching positions `P` (including function-typed recursive fields); also hosts `Acc` (`acc-via-w.md`). | `inductive-tier2-w-lowering.md`, `acc-via-w.md` |
| **Indexed Route 1: Computable index recursion** (e.g. `Fin`, length-indexed vectors where index determines shape) | Structural recursion on the index (`ElimNat` / index match) | Eliminates equality/fording noise when the index itself computes the type. | `inductive-indexed-lowering.md` |
| **Indexed Finitary (`IWf` route):** Inductive families with plain recursive children (`l : D(e)`) | `IWf^{l,li}(I; S; n; o; c)(m)` with children in `DVec` | Dybjer-style finitary indexed fixed point; stores only shape + children (no `sEq` fording fields needed). | `../kernel/iwf-former-design.md`, `iwf-named-signature-design.md` |
| **Indexed Infinitary:** Indexed families with function-typed recursive children (`k : (y : A) → D(e)`) | `W` + index well-formedness predicate | Combines `IWf`'s surface/match/inversion machinery with `W`'s infinitary branching (built for Kripke logical relations). | `../kernel/iwf-infinitary-design.md` |
| **Mutual Inductives** | Single family indexed by member tag (`Fin(k)`) | Reuses the indexed lowering; member declarations project into the shared family. | `mutual-inductive-design.md` |
| **Codata (Unindexed & Indexed)** (`Stream`, `CoTree`, `Bisim`, `Eutt`) | `M^{l,l',li}(I; S; P; o)(j)` (`Corec`, `Out`) | **Negative** presentation: β fires only under `out`, no definitional η (keeps conversion decidable and avoids positive coinduction subject-reduction bugs); guarded corecursive `fn`s compile into one `corec`. | `codata-elaborator-design.md`, `codata-indexed-design.md`, `codata-named-signature-design.md` |

---

## 2. Shared Naming & Cost Infrastructure

To prevent kernel conversion from re-unfolding giant encoded types at every
occurrence, the elaborator lifts repeated type-code skeletons out into named
definitions:
- **Per-instantiation type codes** (`per-instantiation-type-codes-design.md`)
  and **family type code defs** (`family-type-code-defs-design.md`): cache a
  parameterized inductive's lowered code at concrete instantiations.
- **Named signatures** (`wf-shape-code-design.md`, `iwf-named-signature-design.md`,
  `codata-named-signature-design.md`): keep `Wf` shape/arity, `IWfSig`, and
  `MSig` shared behind global definitions so `Rc` identity / head comparison
  short-circuits conversion.
