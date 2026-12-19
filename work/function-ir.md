---
title: What’s left of FunctionIR?
reviewed: 2026-12-17
milestone: nh-ownership
needs: [shared-lowering]
---
## Done when
We can delete the old FunctionIR compiler and still catch bad scanner output and wrong SHA-256 hashes. If we keep any part of it, we know which test needs it and why.

## Evidence
Heather no longer uses the old compiler to build programs. It still translates runtime functions into FunctionIR before handing them to the new backend. Six modules keep the old compiler around for tests.

## Remaining
The old compiler can’t compile the optimized scanner or two optimized SHA-256 functions. We can compare their results, but the assembly comparison falls back to the original source.

## Decision
Do we want to retire just the old compiler, or should Heather stop producing FunctionIR altogether?

## Migration
- [x] Move all 17 runtime programs to the shared backend.
- [x] Keep the old compiler out of production builds.
- [ ] Find out which tests still need the old compiler and why.
- [ ] Delete what we can and add a test to keep it out.

## Resume
Trace `scan_tokens` from the frontend through `bytes_level::Program` to the linked symbol. List imports of `function_ir_reference*` under `lib/` and in generated fixtures. Which comparisons would disappear with those imports? Keep the scope decision separate from the inventory.

## Handoff
See [[bytes-level-translation]], `lib/native/function_ir/reference/README.md` and `docs/native/priorities.md`. The legacy planner refuses the optimized cuts for `sha256_init`, `sha256_update` and `scan_tokens`. Distinguish the original-source fallback in `scripts/bytes-level-compare` from the execution checks in `scripts/bytes-level-crosscheck`.
