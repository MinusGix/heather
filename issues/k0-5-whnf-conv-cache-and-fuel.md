---
title: K0.5 verified WHNF/conversion memo cache and configurable fuel for bare-metal self-check
status: open
labels: [kernel,perf,native]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-12
---

Follow-up to [[core-kernel-bootstrap]] (Gap A5 in `docs/kernel/trust-and-bootstrap-status.md`).

## Problem

The standalone zero-libc 178 KB Linux ELF64 checker `K0.5` (`lib/c0/k0_5_elf.hthr`) now parses raw `.k0` text directly on stdin (`k0_5_parse` wired into `_start`) and has zero-axiom machine-code soundness (`lib/c0/k0_5_elf_sound.hthr`). However:

- `K0.5` uses naive arena-backed WHNF and conversion with no WHNF/conversion memoization and a hardcoded 20M fuel constant in `_start` (and fixed BSS sizes).
- On real certificates like `k0_5_elf_bridge.k0` (1.49 MB, 1,554 decls) and `k0_alg.k0` (2.99 MB, 613 decls), `./k0_5` verifies `1,551/1,554` and `605/613` with `0` rejected, skipping 1 decl each due to fuel / uncached WHNF+conversion recomputation.

## Goal

- Add a verified WHNF and/or conversion memoization cache in `lib/c0/k0_5_{core,conv}.hthr` (using unused BSS space inside the 512 MiB zero BSS region) with its machine-code soundness proof updated in `k0_5_{core,conv,check_env,elf}_sound.hthr`.
- Raise or make `.k0`-mode fuel configurable so bare-metal `./k0_5` verifies `k0_5_elf_bridge.k0`, `k0_alg.k0`, and larger self-checking certificates with `exit = 0` (0 skipped, 0 rejected).

## Log

- 2026-12-12: The independent batched beta theorem in lib/c0/k0_batch.hthr checks. The experimental checker on the local codex/k0-5-cache-proof branch verifies 613 algorithm declarations and 1,554 bridge declarations. The 4,065-declaration fixture returned 3,784 verified, 24 fuel skips, 257 dependency skips and no rejections. The implementation remains experimental. The first proof file k0_5_core_sound.hthr still reports 18 errors, including cache and stack preservation obligations. Continue through conversion, checking and ELF composition after the core proof passes.
