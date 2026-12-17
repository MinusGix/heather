---
title: Generate source coverage for a new owned export
reviewed: 2026-12-16
milestone: nh-ownership
needs: [owned-generics, shared-lowering]
---
## Done when
A new instantiation of a polymorphic container links and runs with a generated proof covering its actual arguments, result and writes. A swapped or dropped argument fails even when the return value is unchanged.

## Resume
Start with a linked ring client, then try the same generator on a different signature. Identify which hand-written obligations reflect the signature and which require algorithm-specific facts.

## Evidence
The existing exports have checked witnesses. `lib/_tests/lang/ownership/owned_pin_boundary_tests.hthr` shows why result equality alone can miss an ignored argument. See [[owned-fn-source-pin]].

## Remaining
Derive encoder coverage and admission from the signature. Record any manual proof steps a new caller still has to supply in `docs/native/owned-native-cli.md`.
