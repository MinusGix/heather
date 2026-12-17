---
title: Share one backend between runtime and owned functions
reviewed: 2026-12-17
milestone: nh-ownership
---
## Done when
A fix to the way Heather generates x86 code applies to both `runtime fn` and `owned fn`. We can build every linked runtime program without the old compiler.

## Evidence
All 17 runtime programs now use the same backend as owned functions, including the scanner and SHA-256. The comparison tests run all 20 entry points against the previous version.

## Remaining
The old compiler still helps test the new one. We need to know what we’d lose by deleting it.

## Handoff
See [[bytes-level-translation]] and `scripts/bytes-level-crosscheck` for execution comparisons against `0673e89e8`. Production support excludes the six reference modules. The separate `function-ir` workstream tracks their remaining users and the future of the source IR.
