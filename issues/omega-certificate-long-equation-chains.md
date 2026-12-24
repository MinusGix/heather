---
title: omega: certificate size grows superlinearly on long equation chains
status: closed
labels: [omega,perf]
area: tactics
created: 2026-12-06
updated: 2026-12-24
---

A tower of 64 nested `Nat` matches over one `omega` that needs all 64 match equations (`n0 = Succ(n1)`, …, `n63 = Succ(n64)`, plus `n0 < 64`) elaborates in about 3.7s, of which about 2.6s is `omega_check`: elaborating and kernel-checking a ~1.2MB generated certificate. Sixty-four flat equations alone take about 1.7s. Linear substitution through a chain should give a certificate linear in the chain, so the size points at each elimination step restating full coefficient rows.

Reproduce: the `omega_match_tower` shape in `lib/_tests/std/tactic/omega_tests.hthr` at depth 64 (`--timings`, column `omega_check_ns`).

## Done when

- A 64-equation chain's certificate is linear in the chain (size and check time), with a rail counting certificate size or kernel steps.

## Log

- 2026-12-24: Closed: merged into [[omega-performance-telemetry]]. The old certificate text is gone; the 64-step chain stays as a case to measure.
