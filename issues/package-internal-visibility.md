---
title: Package-scoped submodule visibility (internal modules under <pkg>/)
status: open
labels: [language,modules,design]
area: language
milestone: [none]
created: 2026-12-12
updated: 2026-12-12
---

Follow-up to [[module-paths-and-packages]] (`docs/language/module-paths-design.md` §5.1).

With `<pkg>.hthr` + `<pkg>/` package roots, Heather now has a real package
boundary on disk, but external clients can still import internal helper
submodules directly (`import parser::core;`, `import ownership::sound_join_defs;`).

## Direction

Allow a package `<pkg>/` to keep internal helper submodules private to `<pkg>`
(visible to `<pkg>.hthr` and siblings under `<pkg>/`, while external clients
consume `<pkg>.hthr`'s reexported facade API unless a submodule is explicitly
marked public). Pairs with [[lazy-closure-module-loading]] so external clients
have no performance incentive to bypass the package facade.

## What it assumes from elsewhere

- **[[module-paths-and-packages]]** owns the `<pkg>.hthr` + `<pkg>/` boundary.
- **[[lazy-closure-module-loading]]** makes importing the package facade cheap
  when only a slice of it is used.
