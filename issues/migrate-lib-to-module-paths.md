---
title: Migrate active lib/ subsystems onto hierarchical package paths
status: open
labels: [stdlib,modules,refactor]
area: language
milestone: [none]
created: 2026-12-12
updated: 2026-12-12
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
- `lib/std/parser/` (`parser.hthr` beside `parser/{core,combinators,...}.hthr`)
- `lib/std/bitvec/` (`bitvec.hthr` beside `bitvec/{bounds,bytes,div,order,ring,...}.hthr`)
- `lib/std/num/float/` (currently squats `round`, `error`, `arith`, `literal`)
- `lib/kernel_model/` (`kernel_model.hthr` beside `kernel_model/{reduction,runs,whnf}.hthr`)
- `lib/std/tactic/` subfamilies (`hgrind_*`, `cutsat_*`, `solver_*`)

## What it assumes from elsewhere

- **[[module-paths-and-packages]]** owns path resolution, package roots, and
  `scripts/lib-closures` support.
- **[[lazy-closure-module-loading]]** owns making packaged facade umbrellas
  cheap to import without eagerly replaying unused submodules.
