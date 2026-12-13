---
title: Lazy / demand-driven replay of unused modules in facade and umbrella closures
status: open
labels: [infrastructure,caching,modules,perf]
area: infrastructure
milestone: [none]
created: 2026-12-12
updated: 2026-12-12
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
