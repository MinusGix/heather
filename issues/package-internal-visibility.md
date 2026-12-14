---
title: Package-scoped submodule visibility (internal modules under <pkg>/)
status: closed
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

## Log

- 2026-12-12: Landed `priv` (module-private), `pkg` (package-private across `<pkg>` and `<pkg>/*`), and top-of-file `pkg module;` visibility across `crates/syntax`, `tree-sitter-heather`, `crates/elab` (`NameEntry.vis`, `Scope.pkg_private`, resolution/reexport/member enforcement, `Names::observe` early-cutoff and `slice_source` invalidation, `HTHMOD\0\x31`/`HTHIFC\0\x29`), with unit and CLI integration tests (`crates/syntax`, `crates/elab/tests/modules.rs`, `crates/cli/tests/check.rs`). Documented in `docs/language/modules.md` §7.4.
