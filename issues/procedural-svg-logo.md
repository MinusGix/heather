---
title: Programmatically generate the Heather logo as procedural SVG (with interactive site variant)
status: open
labels: [docs,presentation,visuals]
area: infrastructure
milestone: [none]
created: 2026-12-08
updated: 2026-12-08
---

Replace the raster PNG banner (`docs/images/heather-logo-{light,dark}.png`) with a clean, programmatically generated vector SVG reproducing the chosen R5-2 design:

- Crisp classical lowercase serif `heather` wordmark in deep plum-charcoal (`#231926` light / `#F0EBF4` dark via `prefers-color-scheme` or dual plates).
- A parametric cubic/Bézier flowing heather stem resting mostly below the baseline and weaving subtly behind the lower strokes of `h`, `e`, `a`, and `r`, with procedurally placed engraved needle sprigs and luminous carmine-crimson bell blossoms (`#D63F6A` / `#EE5D87`).
- Exact mathematical copperplate geometry derived from the actual stem curve: true osculating/compass arcs, real tangent lines at inflection/blossom points, and a crisp hairline `⊢` proof bar underneath.
- An interactive web variant for the Heather site (`formaliz.ing`) where the curved stem sways gently / reacts subtly on hover or scroll and blossoms along the mathematical curve.
- Matching clean vector SVG version of the 3-bell blossom cluster icon (`docs/images/heather-icon.png`) for `.hthr` editor icons and favicons.

Linked from [[readme-and-presentation-upkeep]].

## Log

- 2026-12-08: Filed after selecting the R5-2 banner and 3-bell cluster icon and committing initial transparent light/dark PNGs in `docs/images/`.
