---
title: Finish the rules for names shared between modules
status: open
labels: [k1,modules,diagnostics]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

Modules may declare the same name since the front-door repair, and a shared
name is an error only where it is used (`crates/elab-v2-arena/src/names.rs`,
"Names" in `crates/k1-modules/README.md`). Left:

- [ ] A whole-module facade (`export import a; export import b;`) drops a
  name that both supply. Its importer is told the name is not exported. The
  error could name both sources.
- [ ] Conflicting operator designations are still an error at the import.
  No two `lib/std` areas conflict today.
- [ ] An own declaration that shadows an import is silent. A review-mode
  note might help.

## Log

- 2026-12-24: The first point cost some time: with `import std::number;`, `product(xs)` said "name `product` is private or not exported here. Its full
  path is `std::core::fintype::product`", where the name meant was another one, from a file that the facade exports. It is `Nat::product` now.
