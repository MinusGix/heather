# K1 Scoped Immutable Registry Snapshots (`instance`, `designation`, `register`)

**Status:** Design sketch (2026-12-20).  
**Companion docs:** [k1-language-cut-list.md](k1-language-cut-list.md), [k1-expr-tactics-design.md](k1-expr-tactics-design.md).  
**Builds directly on:** [crates/elab-v2-arena/src/instance.rs](../../crates/elab-v2-arena/src/instance.rs) (`Trie`, 244 LOC) and [crates/k1-modules/src/storage.rs](../../crates/k1-modules/src/storage.rs) (`Segment`).

## Goal

Give K1 **competent, pleasant typeclasses**, **ergonomic operator overloading**, and **zero-boilerplate `register` tables for tactics** — *without* dragging lists through function arguments and *without* mutable, order-dependent global state that breaks parallel checking and 1M-decl `K1DB` caching.

The key insight: **`instance`, `designation`, and `register` are all the exact same data structure** — an immutable, content-hashed, import-scoped metadata table exported alongside a module's `K1DB` segment.

---

## 1. Data Model: `RegistryDelta` per Module Segment

Each compiled module `M` emits one immutable `RegistryDelta` stored inside its `K1DB` `Segment` (alongside `rows` and `blocks`):

```rust
pub struct RegistryDelta {
    /// Typeclass / dictionary instances exported by M.
    pub instances: Vec<InstanceRow>,       // (class_sym, head_key[..7], decl_id, modes, priority)
    /// Operator designations linked to a class method (never bare ad-hoc overloads).
    pub designations: Vec<DesignationRow>, // (op_tag, class_sym, method_sym)
    /// Declarative tactic/deriver/reflection metadata rows.
    pub entries: Vec<RegistryRow>,         // (table_sym, head_key, decl_id, priority, payload_hash)
}
```

### Properties
1. **No hidden mutation:** Nothing mutates a global table during elaboration. A module's own `RegistryDelta` is finalized when `M` finishes checking.
2. **Deterministic import merge:** The active `RegistryView` for module `M` is the pure union of:
   - `M`'s direct imports' transitive exported deltas (deduplicated by defining `(module_hash, local_id)`), plus
   - `M`'s own checked declarations so far (visible strictly after their declaration boundary).
3. **Scoped coherence:** Importing `B` inside `C` can **never** retroactively affect `A` (which didn't import `B`).
4. **Canonical priority:** Diamond / specificity ties resolve deterministically by `(priority, specificity, defining_depth, canonical_sym_hash)` — independent of file discovery or parallel scheduling order.

---

## 2. Caching & Invalidation at 1M Decls

Naive hashing ("hash the entire merged registry into every decl's cache key") causes cache storms whenever any file adds a `simp` rule. Instead, **hash lazily per query key**:

- `Segment` stores a small sorted index of **per-table hashes** (`table_hash: BTreeMap<SymHash, Hash>`) and, for `instances`, a **per-class hash** (`class_hash: BTreeMap<SymHash, Hash>`).
- Each elaborated declaration records a tiny `RegistryReads` bitset/list:
  - which `class_sym`s instance search actually queried (and whether any candidate matched),
  - which `(table_sym, head_key)` pairs tactics actually queried via `registered(T)`.
- **Early cutoff:**
  - Adding `register simp_rule foo;` only changes `table_hash[simp_rule]`.
  - Pure `fn`s and proofs that never call `simp` (or never query `simp_rule`) **keep their warm cache hit**.
  - Adding `instance Eq<Foo>` only invalidates decls that queried `Eq` (or even `Eq<Foo>` / `Eq<_>`).
- **Parallel checking:** `RegistryView` is `Send + Sync` read-only across all worker threads once imports load.

---

## 3. Making Instances Genuinely Competent (on `instance.rs`)

`crates/elab-v2-arena/src/instance.rs` already gives us:
- 7-arg rigid-head `Trie` (`Head::Global | Nat | Literal | Any`),
- structural-weight cycle guard (`path.len() < 24`, strict weight decrease per class head),
- O(1) arena rollback (`a.mark()` / `a.rollback(mark)`) per failed candidate.

Three targeted upgrades make it feel great for real math & systems libraries:

1. **Priority & specificity ordering:** Sort `Trie` candidates by `(priority, specificity)` rather than raw insertion order, so `CommRing` / specialized instances beat generic fallbacks deterministically without fragile declaration ordering.
2. **Negative-lookup memoization (tabled failure):** Record failed `(class_head, zonked_arg_heads)` keys within a single decl's local context (cleared on outer metavariable assignment). Prevents exponential backtracking on deep diamond hierarchies (`AddMonoid` / `Ring` / `Order`).
3. **Linked `designation`:** `designation + := Add::add;` attaches an operator symbol directly to a **class method**, not an arbitrary overloaded function. Parsing `a + b` produces ordinary operator AST; elaboration resolves the class `Add` and invokes `Add::add` through the exact same `instance` trie. One overloading mechanism, zero parser coupling, clean error messages.

---

## 4. `register` Without Dragging Lists Around

Surface syntax stays crisp and familiar:
```hthr
register simp_rule add_zero;
register grind_rule len_append;
```

- Under the hood, `register <table> <decl>;` simply appends a `RegistryRow` to the current module's `RegistryDelta` (typechecked against `<table>`'s declared schema — no untyped magic!).
- Tactics query `view.lookup(table, head_key)` through the host protocol — **no manual `rules: List<Rule>` parameter ever leaks into user code**.
- Because `<table>` itself is a normal typed declaration, users can also inspect or pass a filtered override explicitly when they *want* custom behavior (e.g., `simp(only := [add_zero])`), while the default `simp()` just reads the module's immutable snapshot.

---

## 5. Rollout Sketch (Minimal Incremental Diff)

1. Add `RegistryDelta` + per-class / per-table hash map to `k1-modules::storage::Segment` (bump segment format tag).
2. Merge `instance` trie construction in `elab-v2-arena/src/instance.rs` over `RegistryView` with `(priority, specificity)` ordering + tabled negative lookup.
3. Add `DesignationRow` resolution in `surface.rs` for `+`, `-`, `*`, `<`, `<=`, `==`, indexing `[]`.
4. Add typed `register` declarations + `RegistryReads` recording for cache cutoff.
5. Benchmark on a synthetic 10k-instance diamond stress case + real `lib/std` collections before scaling up Wave 7+.
