---
title: Early cutoff across an interface definition's body
status: closed
labels: [caching,elaboration,performance]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-02
updated: 2026-12-13
---

`docs/language/interface-definitions-design.md` §8. Outside its module an interface
definition's body is withheld from the elaborator and from the gate except
at closed calls, and each gluing is recorded (`heather_kernel::withheld::record`).
So a client declaration that never glued `f` observed only `f`'s type and
its equations' statements.

The slice replay does not use this yet. A consumer citing `twice_unfold_Succ`
is re-elaborated and re-gated when `twice`'s `Zero` arm changes, while an
edit to an unrelated plain `fn` replays it (probe in §8).

## Scope

- In the observation set a declaration records, count a withheld global by
  its type alone unless the declaration's gluing record names it.
- Keep a glued global observed by its body, so a closed `refl` over `f`
  is re-checked when `f` changes.

## Done when

The §8 probe replays the consumer after the `Zero`-arm edit, and a closed
`refl` over the edited arm is still re-checked.

## Log

- 2026-11-02: Filed from the interface-definitions build.
- 2026-11-05: gardener: cites a file it shares with [[interface-definitions]] (`docs/language/interface-definitions-design.md`).
- 2026-11-08: 2026-11-08: the gluing record this issue will read has no drop guard yet; [[kernel-observation-recording-guard]] should land first or with it.
- 2026-12-13: Implemented in Wave D (D2): added drop-safe `withheld::Recording` / `withheld::observe` in `crates/kernel/src/withheld.rs`, recorded glued and explicit `unfolding` interface dependencies across `ItemSlice::glued`, `DeclRecord::glued_deps`, `KernelPool`, `parallel_theorems`, and `KernelGate::accepted` (preserving gluing across verdict-store hits via separate `heather-withheld-check-noglue` / `heather-withheld-check` domains), and added interface-opaque Merkle hashing (`materialize_opaque_slots` under `DOMAIN_INTERFACE_OPAQUE`) in `heather-cache`'s `PsiHashIndex` + `DepSlot::observe_body`. Verified with the §8 `twice` probe (`Zero`-arm edit replays open `step` citing `twice_unfold_Succ`, re-checks closed `refl`, `unfolding twice`, and transitive helper gluing through verdict-store hits).
