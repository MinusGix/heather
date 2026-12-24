---
title: Scripts that still call the previous toolchain
status: open
labels: [k1, tooling, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

Someone who reads the name of a script in `scripts/` expects it to work. These build a removed crate or call a removed
command, for example `scripts/showcase docs/showcase/calc_parser.hthr`.

**Delete, their subject is gone** (look at each once more before deleting):
`affected-targets.mjs` and its test (but see [[testing-architecture]]), `run-test-targets.mjs` and
`test-target-runner.test.mjs`, `check-elab-test-families.mjs`, `lib-closures`, `lexer-probes`, `linked`, `linked-cache`,
`bytes-level-compare*`, `bytes-level-crosscheck`, `measure-x86-conv-miss`, `relational-context-demo`,
`k0-owned-concrete-verify`, `k0-owned-optimized-verify`, `k0-bytes-level-verify`, `warm-release-cache`.

**Port, the need is alive:**

| Script | Needed for |
| --- | --- |
| `sentinel` | the nightly run ([[sentinel-seed-follows-master]]) |
| `package-release` | releases ([[releases-to-download]]) |
| `web-build` | the page ([[wasm-build]]) |
| `check-tree-sitter`, `zed-dev-extension` | colours in editors ([[tree-sitter-grammar-drift]]) |
| `showcase` | the programs in `docs/showcase` ([[k1-legacy-examples-and-web]]) |
| `export-recheck` | proofs checked by other kernels ([[export-ndjson-third-party-kernels]]) |
| `k0-5-verify` | the machine code certificates of K0.5, if still wanted |
| `test-census` | what tests assert ([[refusal-tests-pin-their-reason]]) |

`fmt` calls the old command and can become one line with `heather fmt --check`, or go.

Done since the first version of this issue: `scripts/perf` works on K1, `scripts/bench` and `.heather/config.toml` are gone,
a project has its own cache, and `lib/` passes `heather fmt --check`.

## Done when

Every file in `scripts/` runs, or is gone, together with the documents that mention it.
