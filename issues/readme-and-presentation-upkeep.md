---
title: Keep README, visuals, and user-facing docs fresh as milestones land
status: open
labels: [docs,presentation]
area: infrastructure
milestone: [none]
created: 2026-12-08
updated: 2026-12-08
---

Tracks follow-ups and milestone-triggered refreshes for Heather's public-facing presentation (`README.md`, `PRINCIPLES.md`, `docs/how-heather-earns-trust.md`, logo/visuals, and web landing page).

## Immediate next items

- [x] **Logo & visual header:** Selected R5-2 banner (`docs/images/heather-logo-{light,dark}.png`) and 3-bell blossom cluster icon (`docs/images/heather-icon.png`), wired into `README.md` with `<picture>`. Follow-up: [[procedural-svg-logo]] for crisp procedural SVG & interactive site curve.
- [ ] **Landing page (`formaliz.ing`):** Build and iterate on a Heather sub-page in `~/Kairos/Code/blog` with classical/botanical typography, visual identity, and agent-discovery entrypoints (`llms.txt` / skills).
- [ ] **CLI ergonomics redesign (`compile-owned --run --arg` etc.):** Redesign the CLI so running, building, and testing verified programs feels clean and idiomatic rather than passing raw `--arg` flags; refresh `README.md`'s "Trying it" commands once landed.
- [ ] **Shipped examples modernization sweep:** Refresh older examples (`examples/owned-native/`, `examples/binary-search/`, `examples/sort/`) to use current language ergonomics (inferred `decreases`, `xs[i]` proven indexing, `.fits(64)`, clean multi-line formatting rather than golfed one-liners), and upgrade `erased.hthr`'s `swap_at` once [[infer-through-squash-hypothesis]] lands.
- [ ] **Signature verified algorithm showcase:** Build and feature a clean `owned fn` sorting algorithm (or other notoriously bug-prone algorithm, plus `owned fn` binary search) where Heather makes proving full correctness remarkably short and readable.
- [ ] **Visual C-to-Heather lifting comparison diagram:** Add a clean custom SVG comparison diagram (with a full, exact text caption for AI agents reading raw Markdown) showing GCC `-O2` C → lifted x86-64 bytes → Heather `memchr8` equivalence, alongside a mismatch refusal case.
- [ ] **Ergonomics that showed up during README polish:**
  - Retire `s.len_u64()` visual noise by letting `owned fn` reflection lower `i < s.len()` / `i.toNat() < s.len()` directly against the buffer's 64-bit length register while keeping `List::len() → Nat`.
  - Make `bv_omega` split `And` goals into `And(bv_omega, bv_omega)` instead of `And(omega, omega)` so `midpoint_in_range` closes with plain `{ bv_omega }`.
- [ ] **Real `audit-obj` output snippet:** Once a small self-contained C fixture is wired into an example directory, optionally include a verbatim `heather audit-obj` output table in `README.md`.
- [ ] **Rule-based optimizer example on `compile-owned`:** Replace the legacy `runtime fn` / `compile-x86` `own_rule.hthr` snippet in `README.md` once user-registered `rule theorem`s and `--explain-optimizer` land on `compile-owned` (`bytes_level`).

## Milestone-triggered README & trust-doc updates

Update `README.md` and `docs/how-heather-earns-trust.md` (alongside `docs/research-tree-map.md`) whenever these land:

- [ ] **Full Lean 4 export / import:** Promote bidirectional Lean 4 export/import from "planned / active milestone" to live capabilities with concrete CLI examples.
- [ ] **`bytes_level` verified under `K0` / `K1`:** Update the trust boundary once `owned fn` / `bytes_level` / drop-in `.o` proofs check through `K0`/`K1` + `k0_lean` instead of `Ψ` alone.
- [ ] **`K0.5` functional soundness + `.k0` text parser:** Update `docs/how-heather-earns-trust.md` §2 and §4 when `k0_5_elf_sound` lands and `.k0b` leaves `K0.5`'s TCB.
- [ ] **`Soundness.lean` ↔ `Consistency.lean` `--max-level 3` bridge:** Retire Gap 3 in `docs/how-heather-earns-trust.md` once closed.
- [ ] **Growable arena `Vec` / new verified data structures** (Eytzinger, compressed e-graph, self-hosted compiler passes): Refresh the "Real systems code" showcase links as flagship artifacts land.
- [ ] **Agent skills pack** ([[agent-skills-pack]]): Add a short "Agent skills" section to `README.md` once bundled skills ship.

## Log

- 2026-12-08: Filed alongside the `README.md` rewrite, `PRINCIPLES.md`, and `docs/how-heather-earns-trust.md`.
