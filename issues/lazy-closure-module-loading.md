---
title: Lazy / demand-driven replay of unused modules in facade and umbrella closures
status: open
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
- 2026-12-13: Progress (Stage 2 of [[package-order-independence]]) — implemented
  `DeclRecord`, `Elaborator::elab_modules_on_demand`, and multi-bundle
  `IncrementalDeclProvider::from_bundles` (`crates/elab/src/decl_record.rs`,
  `crates/cache/src/decl_cache.rs`). Verified in
  `decl_cache::tests::lazy_umbrella_replay_materializes_only_demanded_declarations`
  that checking a client against a 4-module umbrella replays only the 2 demanded
  declarations (zero unused leaf modules or declarations enter Ψ). Remaining
  work to close this issue: wire acyclic umbrella-miss CLI/daemon paths onto
  `elab_modules_on_demand` (and benchmark warm `import tactics;` / `import
  parser;` clients).
- 2026-12-16: Progress — serial and parallel CLI checks and the resident daemon now
  share lazy replay for acyclic facade clients that miss with exact cached
  imports. Reuse verified .hmi item boundaries and DeclRecord relocation
  to avoid reparsing the closure. Keep the shared prelude and registry
  entries, follow transitive references, retry omitted name lookups and
  fall back to ordinary checking on failure. Publish only the client in
  canonical order. The skipped_import_bindings counter reports 2,879 of
  2,880 bindings skipped on a 24-leaf fixture and 102 on a parser edit.
  Both checked one new declaration. Timing samples are inconclusive.
  Remaining work includes measuring import tactics once cold checking
  succeeds (see [[package-order-independence]]), and reducing image I/O.
- 2026-12-16: Progress — the cold import tactics client now checks after the fixes
  in [[package-order-independence]]. Appending an omega proof to the
  reflexivity client skipped 3,731 import bindings and replayed two items.
  The next unchanged check replayed all 94 modules with zero kernel checks.
  The tactics_tests client also matched its expected name-clash refusal.
  Image I/O and representative timing comparisons remain open.
