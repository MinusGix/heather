# Data Structure API Typeclasses and `When`-Native Operations

Status: **design settled 2026-12-06** (worktree `data-structures/api-and-verified`).
Builds on [`docs/language/classes/README.md`](../language/classes/README.md),
[`docs/language/when-design.md`](../language/when-design.md),
[`docs/language/strict-conditions-design.md`](../language/strict-conditions-design.md),
and [`docs/surveys/verified-high-perf-data-structures-survey.md`](../surveys/verified-high-perf-data-structures-survey.md).

---

## 1. Goals and Design Principles

Heather's data structure library serves two coupled goals:
1. **Shared vocabulary & algebraic composition.** Naive baseline structures (`AssocMap`, `NatMap`, `List`) and verified high-performance `owned fn` structures (Briggs–Torczon Sparse Set, 64-bit SWAR SwissTable, Eytzinger branchless search, Union-Find, B-trees) should expose uniform operation names, laws, and syntax (`m[k]`, `xs[i]`, `s.has(x)`) and compose with algebraic structures (`Monoid`, `Lattice`, `Ordered`, `DecSet`).
2. **Zero-junk, proof-first partiality.** Operations never return junk values and never force `Option` boilerplate on callers who already hold a proof. Partiality uses Heather's two dual primitives ([`when-design.md`](../language/when-design.md) §3):
   - **Proof-taking primitive** (`SeqRead::at`, bounded `push`/`set`) when the test is separate from the work (`i < len`, `len < cap`). Callers with a proof get zero runtime branches; callers wanting a runtime check get `When` automatically via Stage 2 tested calls.
   - **`When`-returning primitive** (`Lookup::at`) when the test *is* the work (hash probe, tree search, sparse-set cross-check). Callers testing match/propagate `When` directly (`if let Present(v) = m[k]`, `m[k]?`); callers with a proof extract `V` directly via `.val()` or Stage 5 coercion (`When<V, P> → V`).

---

## 2. Composable Class Hierarchy

Rather than monolithic `Map` / `Set` / `Seq` classes, the hierarchy is decomposed into small orthogonal classes, following [`lib/std/data/set/dec_set.hthr`](../../lib/std/data/set/dec_set.hthr)'s operation-indexed pattern (*index what identifies the structure, field what it provides*).

### 2.1 Indexing Syntax (`m[k]` and `xs[i]`)

[`crates/elab/src/inference.rs`](../../crates/elab/src/inference.rs) (`ExprKind::Index` / `index_by_method`) already desugars `c[k]` to `c.at(k)` for any receiver/index pair that is not a builtin `Vec` indexed by `Fin` or a numeral, and dot-dispatch resolves through class instances. Naming the read projection `at` in `Lookup` and `SeqRead` therefore gives `[k]` / `[i]` syntax to every implementing container with zero parser changes.

### 2.2 Layer 0 — Read-Only Core

```heather
// Membership / domain predicate. Bridges to `DecSet` (`sets` tactic) via `SetReflects`.
class HasKey<C, K> {
    Has: C → K → Type,
}

// Logical cardinality and optional fixed capacity.
class Len<C> {
    len: C → Nat,
}

class Cap<C> extends Len<C> {
    cap: C → Nat,
    len_le_cap: (c: C) → len(c) <= cap(c),
}

// Associative read (test is the work): maps, hash tables, trees, sparse maps.
class Lookup<C, K, V> extends HasKey<C, K> {
    at: (c: C) → (k: K) → When<V, Has(c, k)>,
}

// Random-access sequence read (test is separate from the read): Vec, List, fixed arrays.
class SeqRead<C, V> extends Len<C> {
    at: (c: C) → (i: Nat) → (inside: ∥i < len(c)∥ := known) → V,
}
```

- Every `SeqRead<C, V>` induces a `Lookup<C, Nat, V>` with `Has(c, i) := i < len(c)` and `at := λ c i => When::of(λ h => c.at(i, inside := h))` (when `SeqRead::at` is proof-irrelevant—which is automatic by `refl` because `inside` is squashed `∥...∥`!).
- **Why `HasEmpty` is NOT in Layer 0:** Fixed-capacity containers (e.g. a Sparse Set parameterized by `cap`), read-only sorted/Eytzinger tables, slices, and non-empty structures legitimately implement `HasKey`/`Lookup`/`Len` without a parameterless `empty`.

### 2.3 Layer 1 — Construction, Mutation, and Boundedness (Operation-Indexed)

```heather
// Parameterless empty collection (orthogonal to read/write).
class HasEmpty<C, K>(Has: C → K → Type) {
    empty: C,
    not_has_empty: (k: K) → ¬Has(empty, k),
}

// Unbounded total map insertion/update.
class MapSet<C, K, V>(L: Lookup<C, K, V>, set: C → K → V → C) {
    has_set_same:  (m: C, k: K, v: V) → L.Has(set(m, k, v), k),
    has_set_other: (m: C, k, k': K, v: V) → k' ≠ k → (L.Has(set(m, k, v), k') ↔ L.Has(m, k')),
    get_set_same:  (m: C, k: K, v: V, h: ∥L.Has(set(m, k, v), k)∥) →
                   L.at(set(m, k, v), k).val(holds := h) = v,
    get_set_other: (m: C, k, k': K, v: V, ne: k' ≠ k,
                    h1: ∥L.Has(set(m, k, v), k')∥, h2: ∥L.Has(m, k')∥) →
                   L.at(set(m, k, v), k').val(holds := h1) = L.at(m, k').val(holds := h2),
}

// Capacity-bounded map insertion (e.g. fixed-capacity SwissTable, open-addressed table).
// Updating an existing key never needs extra capacity; inserting a fresh key needs `len < cap`.
class MapSetBounded<C, K, V>(L: Lookup<C, K, V>, B: Cap<C>,
    set: (m: C) → (k: K) → (v: V) → (room: ∥L.Has(m, k) ∨ B.len(m) < B.cap(m)∥ := known) → C) {
    has_set_same:  ...,
    has_set_other: ...,
    get_set_same:  ...,
    get_set_other: ...,
    cap_set:       (m, k, v, room) → B.cap(set(m, k, v, room)) = B.cap(m),
    len_set_fresh: (m, k, v, room) → ¬L.Has(m, k) → B.len(set(m, k, v, room)) = B.len(m) + 1,
    len_set_upd:   (m, k, v, room) → L.Has(m, k) → B.len(set(m, k, v, room)) = B.len(m),
}

// Removal & O(1) clear (e.g. Sparse Set `clear` sets `n := 0`).
class MapRemove<C, K, V>(L: Lookup<C, K, V>, remove: C → K → C) { ... }
class Clear<C, K>(Has: C → K → Type, clear: C → C) {
    not_has_clear: (c: C, k: K) → ¬Has(clear(c), k),
}

// Sequence push (unbounded vs bounded) and in-place element update (`put`).
class SeqPush<C, V>(R: SeqRead<C, V>, push: C → V → C) { ... }
class SeqPushBounded<C, V>(R: SeqRead<C, V>, B: Cap<C>,
    push: (c: C) → (v: V) → (room: ∥B.len(c) < B.cap(c)∥ := known) → C) {
    len_push: (c, v, room) → B.len(push(c, v, room)) = B.len(c) + 1,
    cap_push: (c, v, room) → B.cap(push(c, v, room)) = B.cap(c),
    at_push_last:  ...,
    at_push_prior: ...,
}
class SeqPut<C, V>(R: SeqRead<C, V>,
    put: (c: C) → (i: Nat) → (v: V) → (inside: ∥R.len(c) > i∥ := known) → C) { ... }
```

Boundedness is kept out of the caller's way by two orthogonal mechanisms:
1. **Erased squashed proof parameters (`∥...∥ := known`)** — discharged silently when context proves them, zero runtime overhead, definitionally proof-irrelevant.
2. **Scope-level goal merging** ([`docs/tactics/goal-merging-design.md`](../tactics/goal-merging-design.md)) — collapses sequences of `push`/`at` bounds in one scope into a single minimal guard or proof obligation.

### 2.4 Layer 2 — Algebraic and Ordered Structure

- **`DecSet` / `SetUnion` / `SetInter` / `SetMinus` / `SetInsert`:** existing classes in [`dec_set.hthr`](../../lib/std/data/set/dec_set.hthr) powering the `sets` tactic. Any `HasKey` with decidable membership plugs straight in via `SetReflects`.
- **`Ordered<C, K>`:** `min`, `max`, `lower_bound`, `succ`, `pred` (for Eytzinger arrays, sorted slices, B-trees).
- **`Mergeable<C>` / `Monoid` / `JoinSemilattice`:** union/merge operations composing with `HasEmpty` (union-find, bitsets, bloom filters, CRDTs).
- **`FiniteDomain<C, K>`:** exposes a finite domain enumeration / cardinality matching `Len`, enabling extensionality proofs between implementations.

---

## 3. Making `When` Laws First-Class in Proofs and `cs_grind`

Why `When` laws previously felt noisier than `Option` laws, and the three targeted fixes:

1. **Squashed proof parameter on `When::val`:**
   Change [`When::val`](../../lib/std/core/when.hthr) from `holds: P := known` to `holds: ∥P∥ := known`, using the kernel's `unsquash_empty` bridge ([`strict-conditions-design.md`](../language/strict-conditions-design.md) §4.2):
   ```heather
   fn When::val<T, P>(self w: When<T, P>, holds: ∥P∥ := known) → T {
       match w {
           Present(value, _) => value,
           Absent(fails) => false_elim(unsquash_empty(squash_map(holds, fails))),
       }
   }
   ```
   - Callers write unchanged syntax (`w.val()`, `w.val(holds := h)` with `h: P`).
   - `w.val(holds := h1) = w.val(holds := h2)` is **definitionally `refl`** in the kernel for every `w` and every `P` (even undecidable `P`).
   - `Present(value, holds: P)` stays unsquashed so `match` / `if let` arms still hand out plain `h: P`.

2. **Squash-aware congruence in `cs_grind` (`blackboard.rs`) and `grind.hthr`:**
   Any two graph nodes of the same `Type::Squash` type are definitionally equal (`Just::Defn` / `refl`). Merging equal-type `Squash` nodes on interning makes congruence automatically equate `f(a, h1)` and `f(b, h2)` whenever `a = b`, for `When::val`, `Vec::at`, `SeqRead::at`, `SeqPushBounded::push`, and `BitVec::div` alike.

3. **Registered rules & operator carrier unwrapping:**
   - Register `When` laws (`val_present`, `map_val`, `restate_val`, `of_val`, `present_of_holds`, `holds_of_present`) as `GrindRule`s (`solver_laws.hthr`), and register generic `FrameRule`/`GrindRule`s for the Layer 1 class laws (`get_set_same`, `get_set_other`, `at_push_last`, `at_push_prior`, `len_push`, `cap_push`).
   - In [`crates/elab/src/dispatch/operator.rs`](../../crates/elab/src/dispatch/operator.rs), when an operator symbol has no designation on `When`, unwrap `When<T, P>` to `T` for carrier selection so expressions like `m[k] + 1` resolve `+` at `T` and trigger Stage 5 coercion via `known`.

---

## 4. Rollout & Verification Ladder

1. **Foundation (`When` + `grind`):** `When::val` squashed `holds`, `When` `GrindRule`s, `Squash`-node merging in `blackboard.rs` & `grind.hthr`, operator carrier unwrapping for `When`.
2. **API Classes + Naive Baselines:** `lib/std/data/api/` defining Layers 0–1 with registered rules, instantiated on `AssocMap`, `NatMap`, and `List` (and checked with `cs_grind` proofs over generic `Lookup`/`MapSet` code).
3. **First Intricate `owned fn` Structure — Briggs–Torczon Sparse Set:** Fixed-capacity `O(1)` `has`/`insert`/`remove`/`clear` over `u64` indices, implementing `HasKey`/`Len`/`Cap`/`Clear` + bounded `insert`/`remove`, exposing and fixing any `owned fn` erased-proof-parameter or tactic rough edges interactively.
4. **High-Perf Verified Structures:** 64-bit SWAR SwissTable (using Wave 7's `TZCNT` bit-ops) and Eytzinger branchless binary search (`Lookup` + `Ordered`).
