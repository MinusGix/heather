---
title: Relative imports (self:: / super::) inside deep package trees
status: closed
labels: [syntax,modules,ergonomics]
area: language
milestone: [none]
created: 2026-12-12
updated: 2026-12-12
---

Follow-up to [[module-paths-and-packages]] (`docs/language/module-paths-design.md`).

For one-level packages (`import regex::language;`), full package paths are
concise. Once deep trees like `lib/c0/k0_5/conv/` or `lib/lang/ownership/placement/`
migrate ([[migrate-lib-to-module-paths]]), repeating a 3–4 segment prefix on
every sibling import (`import c0::k0_5::conv::helpers;`) becomes verbose and
couples sibling files to their enclosing subfolder path.

## Direction

Add explicit relative prefixes inside package subtrees (e.g. `super::…` or
`self::…`, staying disjoint from declaration-list syntax `import m::{Decl};`)
resolved against the importing file's canonical package path before `Walk::resolve`
and `enter_module`.

## What it assumes from elsewhere

- **[[module-paths-and-packages]]** owns `<pkg>.hthr` + `<pkg>/` package roots
  and canonical `/` module identities.

## Log

- 2026-12-13: Landed `self::` and `super` / `super::…` relative module paths across `crates/syntax` (`Parser::import` validation), `crates/elab` (`resolve_relative_module_name` / `resolve_relative_prefix` in `names.rs` and `module_pass.rs`, supporting imports, exports, tactic-only imports, written paths, and qualified references), `crates/cli` (`loader.rs`, `semantic.rs`, `native.rs`), and `scripts/lib-closures`, with unit and end-to-end CLI tests.
