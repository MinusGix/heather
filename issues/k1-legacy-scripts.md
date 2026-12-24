---
title: Scripts that still call the previous toolchain
status: open
labels: [k1, tooling, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

Someone who reads the name of a script in `scripts/` expects it to work. Of 78 files there that are older than K1, 54 don't work, or only
serve one that doesn't. Each program was started on 2026-12-24 in a copy of the repository without a compiler, or read where starting it would
have built something. Example: `scripts/lib-closures` ends with `FileNotFoundError: crates/cli/tests/library.rs`.

## Port, the need is alive

| Script | What stops it | Needed for |
| --- | --- | --- |
| `sentinel` | builds `heather-cli`; `--limits`, `--cache-dir`; reads `crates/cache/src/module_image.rs` | the nightly run ([[sentinel-seed-follows-master]]) |
| `package-release` | builds `heather-cli`, copies a cache made by `warm-release-cache` | [[releases-to-download]] |
| `web-build` | builds `heather-web`, then `heather web-bundle` | [[wasm-build]] |
| `check-tree-sitter`, `check-tree-sitter-inventory.js` | tests `heather-syntax`; opens `crates/syntax/src/parser.rs` | [[tree-sitter-grammar-drift]] |
| `showcase` | builds `heather-cli` | [[k1-legacy-examples-and-web]] |
| `export-recheck` | tests `heather-export` | [[export-ndjson-third-party-kernels]] |
| `fmt` | builds `heather-cli` | one line: `heather fmt --check` or `--write`. Or delete it |
| `float-conformance/run`, `gen_probes.py`, `probes_header.txt` | `heather eval … --limits … -L lib`, old module names. The C programs and the other two Python files need no Heather | [[float-conformance-vectors]]; needs [[heather-eval]] |
| `sha2-vectors` | runs, but writes a file with old imports into `lib/_tests`, a folder that is gone | [[sha2-specification]] |
| `p3109-tables` | writes the same old kind of file | the tables for P3109 floats |
| `lrat-probes` | imports `lib/std/tactic/lrat.hthr`, calls the removed `heather sat` | measuring `bv_decide`, if wanted |

## Ask first

- `k0-5-verify`, `k0-bytes-level-verify`: replay certificates of machine code in K0 with `export-k0`, from `lib` files that are gone. The two kernels and
  `k0-crosscheck` are there still.
- `hol-import/` (12 files): makes models of processors from HOL4. The x86 model comes from Rattle now. It is only useful for ARM
  ([[arm64-hol-observation-replay]]), and it writes the old syntax.

## Delete

Their subject is gone. The tag has them.
- For the old test runner: `run-test-targets.mjs`, `test-target-runner.test.mjs`, `affected-targets.mjs`, `affected-targets.test.mjs`
  (it passes, but its lists are of old crates, see [[testing-architecture]]), `check-elab-test-families.mjs`.
- For assembly linked into the old program: `linked`, `linked-cache`, `lexer-probes`, `bytes-level-compare`, its three helpers, `bytes-level-crosscheck`.
- For the old compiler's own programs: `owned-pin/` (5 files), `k0-owned-concrete-verify`, `k0-owned-optimized-verify`, `measure-x86-conv-miss`.
- `lib-closures`, `relational-context-demo`, `warm-release-cache` (a first check takes seconds), and `__pycache__/lrat-probescpython-313.pyc`,
  a compiled file that is in the repository by accident.

## Works, leave it

`capped`, `codegen-units`, `drop-mk`, `issue` and its tests, `k0-crosscheck`, `k1-migrate.py`, `lib-paths`, `library`, `master-status`, `perf`, `plan-digest`,
`rattle-import/`, `rustc-wrapper`, `session-start`, `signature-census`, `surface`, `test` and its tests, `test-census`, `zed-dev-extension` (the
extension it builds asks for the removed `heather-lsp`), `import-llvm-sched` (its readers are gone, [[machine-code-speed-tools]]).

## Done when

Every file in `scripts/` runs, or is gone, together with the documents that mention it.
