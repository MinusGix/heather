---
title: `by rw(…)` refuses a proof if a universe in the goal is still open
status: closed
labels: [tactics,rw]
area: tactics
created: 2026-12-24
updated: 2026-12-30
---

`by rw(…)` refuses a proof that it finds, if a type in the goal has a universe that isn't known yet:

```heather
import std::finite::map;
struct Holds<K: Compare, V> { map: FinMap<K, V>, count: ℕ, right: count = map.size() }
namespace Holds<K: Compare, V> {
    fn inner(h: Holds<K, V>) → FinMap<K, V> { h.map }
    theorem size_inner(h: Holds<K, V>): h.count = h.inner().size() { h.right }
    theorem two({ m, n: Holds<K, V> }, same: m.inner() = n.inner()): m.count = n.count {
        have h: m.count = n.count := by rw(m.size_inner(), n.size_inner(), same);
        // error: rw could not prove the equality
        h
    }
}
```

It checks with `{ rw(m.size_inner(), n.size_inner(), same); Refl() }`, and `by rw(…)` should do no less. It also checks
with `namespace Holds<K: Compare, V: Type>`. `?goal` after the first two steps shows `V: Sort(u12)`: inside the proof, the universe of
`V` is still open. The same theorem outside a namespace has no such trouble.

The elaborator of 8ce14e172 refuses it too, so it is older than the changes to `rw` of 2026-12-24.

Related: [[rw-leaves-a-place-whose-universe-is-open]].

## Where it was found

`HashMap::ext` in `lib/std/memory/hash_map.hthr`, when `std::finite::map` changed `V: Type` to `V` on the same evening. The proof
writes `Refl()` out until this is repaired.

## Done when

The example checks, and `HashMap::ext` is `by rw(…)` again.

## What was done

- Theorem statements now generalize universe parameters before body elaboration (already covered by `Holds::two` in `crates/elab-v2-arena/tests/universe_poly.rs`), and `Elab::checked_argument` in `crates/elab-v2-arena/src/tactics.rs` now calls `settle_inferred` and `link_universes` before exporting tactic arguments so `by rw(…)` inside generic functions links solved type-hole universes too (`by_rw_inside_generic_fn_links_universes`).
- Simplified `HashMap::ext` in `lib/std/memory/hash_map.hthr` back to `by rw(m.size_map, n.size_map, same)`.

