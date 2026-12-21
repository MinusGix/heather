---
title: Decide where examples for the previous toolchain live
status: open
labels: [k1,examples,decision]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-21
---

80 files in `examples/` and four of the five web worlds do not check on K1.
`examples/README.md` lists them by the feature they need, and each directory
README has a banner. `web/` also needs the removed `crates/web`, so
`scripts/web-build` cannot run.

Proposal, for Minus to decide:

- [ ] Move `x86-native`, `owned-native`, `utf8`, `sort`, `binary-search`,
  `function-ir` and `readme` to `examples/legacy/`. They are the reference for
  what native compilation should reach again, and links from `docs/` need an
  update in the same change.
- [ ] Port the worlds when the page returns. They need `Refl()` and the new
  import paths but no retired feature.
