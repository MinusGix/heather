---
title: Share one backend between runtime and owned functions
reviewed: 2026-12-23
milestone: nh-ownership
---
## Done when
A fix to the way Heather generates x86 code applies to both `runtime fn` and `owned fn`. We can build every linked runtime program without the old compiler.

## Evidence
All 17 runtime programs now use the same backend as owned functions, including the scanner and SHA-256. The comparison tests run all 20 entry points against the previous version.

## Remaining
The old compiler still helps test the new one. We need to know what we’d lose by deleting it.

## Handoff
This was done in the previous toolchain. Both kinds of function and their backend were removed on 2026-12-21, so there is nothing left to share. The files are in the tag `legacy-final-2026-12`. The [new compiler](../docs/native/compiler-design.md) has one kind of function and one way down.
