---
title: Finish the FunctionIR migration
reviewed: 2026-12-16
milestone: nh-ownership
needs: [shared-lowering]
---
## Done when
Each remaining consumer has moved or has a documented reason to stay. The replacement still catches incorrect results on the linked scanner and SHA programs.

## Resume
Trace one scanner export from source to the public symbol. Inventory who imports the reference modules, separating tests and comparison tools from production.

## Evidence
The direct compiler survives in six optional modules under `lib/native/function_ir/reference/`. See [[bytes-level-translation]] and `docs/native/priorities.md`.

## Remaining
Three optimized plans still need independent comparison coverage. The original-source comparison answers a different question. Removing reference modules alone leaves FunctionIR as a translation input.

## Decision
Which parts should disappear altogether, and should we retain an independent differential compiler?

## Migration
- [x] Switch production consumers to shared lowering
- [x] Isolate the old lowering from production imports
- [ ] Account for the remaining comparison and proof fixtures
- [ ] Remove obsolete paths and guard the chosen boundary
