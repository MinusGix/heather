---
title: Use one production backend for owned and runtime code
reviewed: 2026-12-16
milestone: nh-ownership
---
## Done when
Both front ends feed the shared planner, emitter and machine proof. Production imports exclude the old direct compiler.

## Evidence
All 17 runtime programs (20 public symbols) use the shared backend alongside owned code. See [[bytes-level-translation]] and `scripts/bytes-level-crosscheck`.

## Remaining
The source representation, differential compiler and historical proof fixtures have different lifetimes. The FunctionIR review owns what to retire.
