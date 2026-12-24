---
title: Find out which optimizations actually make programs faster
reviewed: 2026-12-17
milestone: hih-passes
---
## Done when
When Heather chooses how to arrange instructions or use registers, you can see how much faster the program ran, how big it got and how much longer the proof took.

## Evidence
Heather can estimate the cost of a plan and check that it gives the same answer. We can also time native programs. We don’t yet know how often the cheaper estimate wins.

## Remaining
Compare the choices on a lookup, the scanner, a solver and an allocator. Include inputs large enough to stop fitting in the CPU cache.

## Resume
Start with two checked plans for the same routine. Compare predictions with repeated runs via `scripts/race` ([bench](../bench/README.md)). Record CPU, input sizes, build time, checking time, peak memory and code size separately.

## Handoff
See M and O in `docs/native/priorities.md`, `docs/archive/native-benchmarking.md`, `docs/native/performance-modeling-showcase.md` and [[bytes-level-passes]]. Retain a case where the model guesses wrong if one turns up.
