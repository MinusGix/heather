---
title: Lazy / demand-driven replay of unused modules in facade and umbrella closures
status: closed
labels: [infrastructure,caching,modules,perf]
area: infrastructure
milestone: [none]
created: 2026-12-12
updated: 2026-12-16
---

Heather's module design encourages **packaged** consumption via facade and
umbrella modules (`import words;`, `import numbers;`, `import parser;`,
`import tactics;`, `import program;`) rather than hunting leaf files
(`docs/language/module-paths-design.md` §5, `docs/language/modules-design.md` §3.8–3.10).

Today, importing an umbrella or writing a qualified path (`m::x`) eagerly
decodes, relocates, and replays every module in that closure (and tactic-only
imports are still loaded upfront even on cache hits). Warm replay of `tactics`
takes several seconds even when a client uses one small lemma or tactic, which
creates pressure to bypass packaged facades and import internal leaf files.

## Goal

Make unused modules (and ideally unused declarations) in an imported facade's
closure near-free on warm checks, so consumers can default to coarse packaged
imports without paying linear closure-replay time.

## What it assumes from elsewhere

- **[[module-paths-and-packages]]** owns package roots (`<pkg>.hthr` + `<pkg>/`)
  and facade organization.
- **[[package-order-independence]]** owns declaration-level demand graphs if
  fine-grained demand-driven replay is unified with package order independence.

## Log

- 2026-12-12: Progress — added **lazy tactic-only module loading** (`ModuleImageCache::peek_header`,
  `SemanticSession::tactic_only_mask`, `try_defer_tactic_module`, and
  `materialize_deferred` across CLI serial/parallel, `--deny-axioms`, and the
  resident daemon). Modules reached solely via `import … for tactics;` are
  deferred via a 192-byte exact-build `.hmi` header peek on warm hits (zero
  full-file read/SHA-256, zero verdict-gate lookup, zero warning decode, zero
  `HotCache`/`process_world` load) and materialized on demand on a cache miss
  (e.g. `parser_diagnostics.hthr --deny-axioms` dropped from 521ms / 3,598
  replayed declarations to 100ms / 89 declarations with 21 tactic-only modules
  skipped; `when_ergonomics_tests.hthr` skips 70 tactic-only modules). Remaining
  work here is demand-driven replay of unused modules/declarations in **ordinary**
  umbrella closures (`import words;`, `import tactics;`) when an importer misses.
- 2026-12-13: Design decision — ordinary umbrella demand replay (Tier B) is
  unified with Stage 2 of [[package-order-independence]]
  (`docs/language/package-order-independence-design.md` §8): declaration/SCC
  `DeclRecord` caching keyed on demanded hashes + head-indexed ambient
  registries naturally loads only demanded declarations from umbrellas without
  building a separate module-level registry index twice. Warm-hit header-only
  skipping of ordinary deps (Tier A) remains an optional quick win ahead of
  Stage 2 if desired.
- 2026-12-13: Closed — wired automatic **lazy ordinary umbrella replay** into
  `heather check --cache` (`ModuleImageCache::peek_clean_interface`,
  `semantic::probe_clean_closure`, per-module `DeclRecordCache` bundles under
  `<cache_dir>/decl-records/mod-<hash>.hscc`, `Elaborator::elab_modules_on_demand`,
  and `crates/cli/tests/lazy_umbrella.rs`). Warm `.hmi` target hits keep the
  fast deferred-tactic path untouched; edited/new clients importing a
  re-exporting umbrella with clean upstream `.hmi` headers materialize only the
  demanded declarations (e.g. a `parser` client calling `Cursor::start` replays
  9 declarations / 16 bindings out of 29 ordinary + 21 tactic-only modules, and
  re-checks in 77ms wall / 35ms CPU vs 174ms / 139ms eager). Edited or broken
  upstream leaves miss their `.hmi` header check and fall back cleanly to
  `SemanticSession`.
- 2026-12-16: Real library edits exposed work before cached declarations replay in [[demand-replay-retries]] and a separate restart on unchanged input in [[swiss-table-demand-fallback]].
