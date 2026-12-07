---
title: std/data: `View<A, out V>` concrete-to-idealized abstraction with pointwise setoid equality and future syntax
status: open
labels: [library,classes,tactics,ergonomics,feature]
area: language
created: 2026-12-07
updated: 2026-12-07
---

Rather than duplicating algorithms as separate abstract state machines and
proving simulation diagrams (abstract → concrete refinement), most verified data
structures are far cleaner when verified in the inverse direction: **concrete →
idealized views** (`View<A, out V>`), paired with tactic-automated
view-homomorphism laws.

## Design principles

1. **Minimal class (built on `out` parameters, PR #956):**
   ```heather
   class View<A, out V> {
       spec view(self x: A) → V;
   }
   ```
   (Marked `spec` once [[spec-fn-compile-warning]] lands so views are never
   accidentally compiled into runtime binaries.)
2. **Strictly shallow on generic containers:** `RingBuffer<A>` views as
   `List<A>` (not requiring `A: View` and keeping exact element types on reads).
   Primitive values like `u64` view as `Nat` independently.
3. **Canonical lossless mathematical carrier `V`:** `V` quotients *only*
   internal representation (wraparound, tree shape, probing/tombstones, word
   packing), never dropping multiplicity or order:
   - `RingBuffer<A>`, `SortedVec<A>` → `List<A>` (propositional `=`)
   - `MinHeap<A>` → `Multiset<A>` (`A → Nat`, setoid `≈`)
   - `BitSet` → `Nat → Bool` (setoid `≈`)
   - `SwissTable` → `u64 → Option<u64>` (setoid `≈`)
   - `u64` → `Nat`, `SInt(64)` → `Int`
4. **Pointwise setoid `≈` by default for function/map/set/bag views:** In
   zero-axiom constructive Heather (no `funext`), map/set/multiset views use
   pointwise setoid equivalence `≈` (`∀ k, f(k) = g(k)`), leaning on Heather's
   existing setoid `rewrite`/`calc`/`simp_only` (and fixing any setoid gaps in
   `cs_grind` rather than forcing sorted canonical lists).
5. **Operational/resource state stays outside `View`:** Capacity (`cap`),
   tombstone/empty budget (`empties`), and generation-history predicates
   (`Stale`) remain on the concrete type / Layer-1 API classes; `View` captures
   extensional functional behavior so `MapView`/`SeqView` can derive the full
   algebraic law suite from 3–4 view-homomorphism equations (`set`, `remove`,
   `clear`, `push`, `pop`).
6. **Future surface syntax (deferred until dogfooded):** Dogfood `View` as a
   plain library class (`.view()`) + `GrindRule`/`SimpSet` rules across
   `RingBuffer`, `BitSet`, `MinHeap`, and `SwissTable` first; once idioms
   settle, consider lightweight postfix syntax (e.g. `x@`) if it pays its way.

## Done when

- `View<A, out V>` (plus `MapView` / `SeqView` generic algebraic-law
  derivations) lives in `lib/std/data/` and is dogfooded on at least
  `RingBuffer`, `BitSet`, `MinHeap`, and `SwissTable`.
- View-lifting `GrindRule`s / `SimpSet` rules rewrite `concrete_op(c).view()`
  into `ideal_op(c.view())` automatically (including under setoid `≈`).
- Any setoid-tactic friction encountered is fixed or filed cleanly, and the
  syntax question (`x@` vs `.view()`) is evaluated with concrete before/after
  usage.
