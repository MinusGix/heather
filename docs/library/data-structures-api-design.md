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

Rather than monolithic `Map` / `Set` / `Seq` classes, the hierarchy is decomposed into small orthogonal classes connected by plain `extends`. Unlike algebraic structures (where `Nat` has two `Monoid`s `+` and `*`, requiring operation-indexed classes), a collection type has a single `Has`, `at`, `set`, `remove`, `len`, and `cap`. Heather's `record`/`class ... extends` flattens and deduplicates diamonds automatically (`lib/_tests/lang/record_extends_tests.hthr`), so generic functions take a single dictionary (`M: MapSet<C, K, V> := infer` or `M: Map<C, K, V> := infer`) without passing operation functions separately.

Instances and `GrindRule`s are co-located in each structure's own module (`nat_map.hthr`, `assoc.hthr`, `bounded_list.hthr`, `sparse_set.hthr`), except `List<V>` whose instances live at the bottom of `collection_api.hthr` because `list.hthr` sits below `when`/`solver_laws` in the module DAG.

### 2.1 Indexing Syntax (`m[k]` and `xs[i]`)

[`crates/elab/src/inference.rs`](../../crates/elab/src/inference.rs) (`ExprKind::Index` / `index_by_method`) already desugars `c[k]` to `c.at(k)` for any receiver/index pair that is not a builtin `Vec` indexed by `Fin` or a numeral, and [`crates/elab/src/tested.rs`](../../crates/elab/src/tested.rs) handles `ExprKind::Index` in Stage 2 tested calls (`if let Present(x) = xs[i]`, `xs[i]?`).

### 2.2 Layer 0 — Read-Only Core

```heather
// Element containment (sets, bags, heaps, sequences).
class Member<C, E> {
    Mem: C → E → Type,
}

// Key/index domain (maps, slot maps, indexed sequences where `Has(c, i) := i < len(c)`).
class HasKey<C, K> {
    Has: C → K → Type,
}

// 1-parameter emptiness predicate (reduces definitionally per container:
// `len(c) = 0`, `∀ k, ¬Has(c, k)`, or `∀ e, ¬Mem(c, e)`).
class Emptiness<C> {
    IsEmpty: C → Type,
}

// Logical cardinality (`Nat` so `omega`/`cs_grind` never need wrapping guards;
// native `owned fn` kernels store `u64` and erase `Nat` specs).
class Len<C> {
    len: C → Nat,
}

class Cap<C> extends Len<C> {
    cap: C → Nat,
    len_le_cap: (c: C) → len(c) <= cap(c),
}

// Associative read (test is the work): maps, hash tables, trees, slot maps.
class Lookup<C, K, V> extends HasKey<C, K> {
    at: (c: C) → (k: K) → When<V, Has(c, k)>,
}

// Random-access sequence read (test is separate from the read): Vec, List, RingBuffer, SortedVec.
class SeqRead<C, V> extends Len<C> {
    seq_at: (c: C) → (i: Nat) → ∥i < len(c)∥ → V,
}
```

- **Why `len` returns `Nat`:** `List::len` is `Nat`, `omega` and `cs_grind` reason over `len + 1` / `len - 1` / `i < len` without `< 2^64` overflow side-conditions, and `owned fn` kernels store/pass `u64` lengths (`n: u64`, `len_u64()`) so `Nat` never reaches native x86-64 codegen. Width-fit bounds use generic `Nat::fits(w)` / `BitVec::fits(w)` in [`bitvec_bounds.hthr`](../../lib/std/bitvec/bitvec_bounds.hthr) (e.g. `n.fits(64)` or `tag.fits(31)`).
- **Why `HasEmpty` is NOT in Layer 0:** Fixed-capacity containers (e.g. a Sparse Set parameterized by `cap`), read-only sorted/Eytzinger tables, slices, and non-empty structures legitimately implement `HasKey`/`Lookup`/`Len` without a parameterless `empty`.

### 2.3 Layer 1 — Construction, Mutation, and Boundedness (Plain `extends`)

```heather
// 1-parameter empty & O(1) clear (works uniformly across maps, sets, sequences, and keyless heaps).
class HasEmpty<C> extends Emptiness<C> {
    empty: C,
    empty_is_empty: IsEmpty(empty),
}

class Clear<C> extends Emptiness<C> {
    clear: C → C,
    clear_is_empty: (c: C) → IsEmpty(clear(c)),
}

// Unbounded and capacity-bounded map insertion/update, removal, and combined bundle.
class MapSet<C, K, V> extends Lookup<C, K, V> {
    set: C → K → V → C,
    has_set_same:  (m: C) → (k: K) → (v: V) → Has(set(m, k, v), k),
    has_set_other: (m: C) → (k, k2: K) → (v: V) → k2 ≠ k → (Has(set(m, k, v), k2) ↔ Has(m, k2)),
    get_set_same:  (m: C) → (k: K) → (v: V) → (h: ∥Has(set(m, k, v), k)∥) →
                   at(set(m, k, v), k).val(holds := h) = v,
    get_set_other: (m: C) → (k, k2: K) → (v: V) → (ne: k2 ≠ k) →
                   (h1: ∥Has(set(m, k, v), k2)∥) → (h2: ∥Has(m, k2)∥) →
                   at(set(m, k, v), k2).val(holds := h1) = at(m, k2).val(holds := h2),
}

class MapSetBounded<C, K, V> extends Lookup<C, K, V>, Cap<C> {
    set: (m: C) → (k: K) → (v: V) → ∥Has(m, k) ∨ len(m) < cap(m)∥ → C,
    ...
}

class MapRemove<C, K, V> extends Lookup<C, K, V> {
    remove: C → K → C,
    ...
}

// Diamond bundle: `Lookup` and `HasKey` appear once by `extends` flattening.
class Map<C, K, V> extends MapSet<C, K, V>, MapRemove<C, K, V>, HasEmpty<C> {}

// Element-set mutation (`Member`), sequence push/put/queue, stable handle alloc, ordered & priority queues.
class SetInsertBounded<C, E> extends Member<C, E>, Cap<C> { ... }
class SetRemove<C, E> extends Member<C, E> { ... }
class SeqPush<C, V> extends SeqRead<C, V> { ... }
class SeqPushBounded<C, V> extends SeqRead<C, V>, Cap<C> { ... }
class SeqPut<C, V> extends SeqRead<C, V> { ... }
class QueuePop<C, V> extends SeqRead<C, V> { ... }
class HandleAlloc<C, H, V> extends Lookup<C, H, V> { ... }
class OrderedSeq<C, E> extends SeqRead<C, E> { ... }
class MinQueue<C, E> extends Member<C, E>, Len<C> { ... }
```

Boundedness is kept out of the caller's way by two orthogonal mechanisms:
1. **Erased squashed proof parameters (`∥...∥ := known`)** — discharged silently when context proves them, zero runtime overhead, definitionally proof-irrelevant.
2. **Scope-level goal merging** ([`docs/tactics/goal-merging-design.md`](../tactics/goal-merging-design.md)) — collapses sequences of `push`/`at` bounds in one scope into a single minimal guard or proof obligation.

### 2.3.1 Capacity, Preconditions, Allocation, and Stability Are Four Separate Axes

Experience with `BoundedList`, `SparseSet`, and `SwissTable` showed that `Vec`
misleadingly collapses four orthogonal properties onto a single predicate
(`len < cap`). Across real data structures these properties diverge sharply:

| Structure | Insert precondition (no fail / no alloc) | Elements stay in place? | Pointers / slots stay valid? | Indices / handles stay valid? |
|---|---|---|---|---|
| `Vec` / `BoundedList` | `len < cap` | Yes (iff `len < cap`) | Yes (iff `len < cap`) | Yes on `push`; `swap_remove` moves only `len - 1` |
| `SwissTable` (fixed) | `Has(k) ∨ 1 < empties` (tombstones consume `empties`!) | Yes (iff no rehash) | Yes (iff no rehash) | Keys always; raw slots iff no rehash |
| Robin Hood hash table | `Has(k) ∨ len < cap` | **No** (shifts neighbors without alloc) | **No** | Keys always; raw slots no |
| `ChunkedVec` / `Slab` / `Arena` | Always (allocates chunk) or `free > 0` | **Yes — even across allocation** | **Yes — even across allocation** | **Yes** across inserts (and generational handles across remove) |
| `SparseSet` / `BitSet` | **`x < cap`** (key-domain bound, not cardinality!) | `SparseSet`: append; `remove` swaps last | Dense pointers: `insert` yes, `remove` moves last | Membership always; dense index `len - 1` moves on `remove` |
| `SortedVec` / `BTree` | `len < cap` / `free_nodes >= depth` | **No** (shifts suffix/node without alloc) | **No** | Keys always; positional indices no |
| `RingBuffer` | `len < cap` | Yes (in-place ring slots) | Yes | Logical indices shift on `pop_front` |

Two further axes sit alongside these:
- **Algorithmic / structural preconditions unrelated to memory:** `SwissTable`'s
  `1 < empties` is required for probe *termination*, `SparseSet`/`BitSet`'s
  `x < cap` constrains the *key value*, and static structures (Eytzinger,
  frozen tries) have no mutation phase at all.
- **Zero-allocation / real-time guarantees (`NoAllocWhen`):** at the `owned fn`
  + `Fresh` arena layer, proving an operation does not touch the allocator is
  stronger than "operation succeeds" for growable structures and weaker than
  "elements do not relocate" for Robin Hood / `SortedVec`.

**Design rule for `collection_api.hthr`:** Do **not** conflate these into
`Cap` (or prematurely hardcode `len < cap` vs `growth_left`). Keep `Cap` as
the minimal static structural bound (`len <= cap`), and add tiny orthogonal
mixins only as concrete structures exercise them:
- Abstract insert precondition (`CanInsert(c, k): Type`) + optional scalar
  batch budget (`HasReserve` / `reserve(c): Nat` with `reserve(insert) + 1 >= reserve`,
  feeding accumulative goal-merging) only for structures with a scalar budget.
- Stability mixins (`IndexStablePush`, `HandleStable`, `NoRelocWhen`) separated
  from allocation/capacity classes.
- Role-specific algebraic APIs (`Queue`/`Deque`, `HandleAlloc`/`Slab`,
  `Ordered`/`LowerBound`, `PriorityQueue`, `JoinSemilattice`/`DecSet`) driven
  by simpler baseline structures first so the full property space is clear
  before freezing Layer 1–2 classes.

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
2. **API Classes + Co-Located Baselines:** [`lib/std/data/collection_api.hthr`](../../lib/std/data/collection_api.hthr) defining Layers 0–1 via plain `extends`, instantiated directly in `nat_map.hthr`, `assoc.hthr`, `bounded_list.hthr`, and `collection_api.hthr` (for `List`).
3. **First Intricate `owned fn` Structure — Briggs–Torczon Sparse Set:** Fixed-capacity `O(1)` `has`/`insert`/`remove`/`clear` over `u64` indices, implementing `HasKey`/`Len`/`Cap`/`Clear` + bounded `insert`/`remove`, exposing and fixing any `owned fn` erased-proof-parameter or tactic rough edges interactively.
4. **High-Perf Verified Structures:** 64-bit SWAR SwissTable (using Wave 7's `TZCNT` bit-ops) and Eytzinger branchless binary search (`Lookup` + `Ordered`).
