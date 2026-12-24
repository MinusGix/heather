---
title: Migrate active lib/ subsystems onto hierarchical package paths
status: closed
labels: [stdlib,modules,refactor]
area: language
milestone: [none]
created: 2026-12-12
updated: 2026-12-24
---

Follow-up to [[module-paths-and-packages]] (`docs/language/module-paths-design.md` §5.4).

With hierarchical package roots (`<pkg>.hthr` + `<pkg>/`) implemented and
piloted on `lib/std/text/regex`, migrate the remaining multi-file subsystems in
`lib/` incrementally (one quiet folder / PR at a time to avoid merge churn):

## High-value targets

- `lib/lang/ownership/` (77 files, 100k LOC; currently squats global stems
  `sound`, `io`, `body`, `atom`, `shape`, `steps`, `verdict`, `checker`, `oracle`
  and repeats `placement_*` / `sound_*` / `owned_*`)
- `lib/c0/` (38 files, 92.5k LOC; `c0_*`, `k0_5_*` -> `c0::*`, `c0::k0_5::*`)
- `lib/native/bytes_level/` (26 files; `bytes_level_*` -> `bytes_level::*`)
- `lib/native/function_ir/` (47 files; `function_ir_*` -> `function_ir::*`)
- `lib/std/bitvec/` (`bitvec.hthr` beside `bitvec/{bounds,bytes,div,order,ring,...}.hthr`)
- `lib/std/num/float/` (currently squats `round`, `error`, `arith`, `literal`)
- `lib/std/tactic/` subfamilies (`hgrind_*`, `cutsat_*`, `solver_*`)

## Migrated

- `lib/std/text/regex` (`regex.hthr` + `regex/{language,dfa,table,longest,native,utf8,utf8_string,matcher}.hthr`, dogfooding `priv`/`pkg` and `super::`)
- `lib/std/parser` (`parser.hthr` + `parser/{core,contracts,diagnostics,combinators,primitives,recursion,repetition}.hthr`, using `export self::*` and `import super::*`)
- `lib/kernel_model` (`kernel_model.hthr` + `kernel_model/{reduction,runs,whnf}.hthr`, using `export import self::*` and `import super::*`)

## What it assumes from elsewhere

- **[[module-paths-and-packages]]** owns path resolution, package roots, and
  `scripts/lib-closures` support.
- **[[lazy-closure-module-loading]]** owns making packaged facade umbrellas
  cheap to import without eagerly replaying unused submodules.

## Log

- 2026-12-24: Closed: done. The whole library is on paths by folder now, with no global file names left. lib/std/std.hthr; lib/std/data/bitvec/core.hthr; lib/std/float/round/core.hthr; lib/std/tactic/cc
