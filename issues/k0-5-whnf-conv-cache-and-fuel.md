---
title: K0.5 verified WHNF/conversion memo cache and configurable fuel for bare-metal self-check
status: closed
labels: [kernel,perf,native]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-24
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
- 2026-12-12: Measured the 178,243-byte ELF emitted from `lib/c0/k0_5_elf.hthr` on the seven roots in scripts/k0-5-verify. Its 20M fuel self-check returned exit 21 with 4,213 verified, 0 axioms, 49 fuel skips, 459 dependency skips and 0 rejections out of 4,721. The 244-declaration model and 1,423-declaration ELF layout certificates both returned exit 0. The host Rust and Lean budgets are separate.
- 2026-12-12: After [substitution congruence and the level fix](../docs/kernel/k0-metatheory.md#focused-replay), the unchanged ELF passed all 540 congruence declarations and all 163 level regressions. Isolating the pair typing and first-projection beta derivations in [the second-projection proof](../lib/c0/k0_regularity.hthr#L128) resolved its native fuel skip. All 532 regularity declarations passed. On the 6,390,650-byte algorithmic export it verified 867/881, with four fuel skips and ten dependent skips. Replaying prefixes 852 through 857 identified the same four neutral cases at positions 853, 855, 856 and 857.
- 2026-12-12: After [substitution and context conversion](../docs/kernel/k0-metatheory.md#focused-replay), the native ELF verified 825/838 algorithmic declarations. Prefix checks isolated fuel skips at one-based positions 772, 798, 800 and 812 (`k0_alg_eq_ty_a_sound`, `k0_alg_eq_ty_b_sound`, `k0_alg_eq_tm_b_sound`, `k0_alg_eq_neut_b_sound`). Factoring twelve cases into separate lemmas gave 836/850 verified, 4 fuel skips and 10 dependency skips on the 6,198,984-byte export. The first 818 declarations now pass. The four remaining fuel skips occur at 819, 821, 822 and 823 (neutral case, J, W and Wf). The structural certificate passed 491/491. The binary and its 20M limit are unchanged. The larger seven-root replay remains a separate workload.
- 2026-12-12: After [weakening](../docs/kernel/k0-metatheory.md#focused-replay), the same native ELF verified 432/432 structural declarations (0 fuel, 0 dependency skips) and 765/777 algorithmic declarations (3 fuel, 9 dependency skips). The structural certificate exited 0 after splitting the weakening step by judgment. The algorithmic run exited 21. Its first 743 declarations passed, then the same three proofs as before exhausted fuel at zero-based indices 743, 745 and 748. Neither run had axioms or rejections. Both independent checkers accepted both complete certificates.
- 2026-12-12: On the [revised algorithmic proof](../docs/kernel/k0-metatheory.md#focused-replay) (3,195,545 bytes, 690 declarations), the 178,243-byte ELF returned exit 21 with 678 verified, 0 axioms, 3 fuel skips, 9 dependency skips and 0 rejections. Prefix checks isolated the fuel skips at zero-based indices 666 (`k0_alg_eq_ty_b_sound`), 668 (`k0_alg_eq_tm_b_sound`) and 671 (`k0_alg_eq_neut_b_sound`). All 666 earlier declarations passed natively. Both independent checkers verified all 690 in strict mode at level 3.
- 2026-12-15: Landed the zero-axiom verified cached, batched-beta checker and 2 GiB BSS layout in `lib/c0/k0_5_{core,conv,check,elf}.hthr` (`198,628`-byte static Linux ELF64, SHA-256 `d6fe7c20ea7a89c6bdc9b3253913be38c11989bfc43cb75eb7dd374e4b19573b`):
  - Verified caches & reductions (`k0_5_{core,conv,check,check_env,elf,start}_sound.hthr`, 0 axioms): batched beta (`subst_many` over `work[65536..65600]`), 16,384-slot `subst_lift` memo table, per-decl WHNF cache, iterative `same_leaf` + lazy delta + `Fst`/`Snd` unroller, and 3-slot `infer` cache (`lctx` tail).
  - Upgraded demand-paged BSS from 512 MiB to **2 GiB** (`p_memsz = 0x80000000`, `arena_cap = 20,000,000`, `visited_cap = 20,000,000` fixing a real `SIGSEGV` bug when `arena_len > visited_cap`, `stdin_cap = 128 MiB`, `work_cap = 1,400,000`, `bss_lctx_cap = 15,360`, `elf_fuel = 200M`).
  - Independent Rust + Lean 4 replay (`scripts/k0-5-verify` / `scripts/k0-crosscheck --max-level 3`): **9,466 / 9,466** declarations verified across all 9 roots (`95,370,219` wire bytes, SHA-256 `177c4beb5792148ad4c244c823c039ba3f38f74c219203a45aa73ccaf8737b1a`, Rust `--parallel --jobs 4` `104.8s`, Lean 4 `FastCheck` `--parallel --jobs 2` `430.0s`, `diff = 0`, 0 axioms, 0 skips, 0 rejections).
  - Bare-metal `./k0_5` execution benchmarks:
    - Negative control (3-decl ill-typed cert): `exit = 20`, `[1, 0, 0, 1, 1]`.
    - Focused `k0_alg::k0_alg_check_sound` (847 decls, 6.93 MB): **`exit = 0`, `847 / 847` verified** (`0` skips, `0` rejections) in `28.43s` (previously 3–4 skips on baseline 178 KB ELF).
    - Full `k0_alg::k0_alg_check_env_sound` (4,204 decls, 27.69 MB): `exit = 21`, `4,056 / 4,204` verified (`1` skip, `147` dep-skips, `0` rejections) in `86.95s` (down from 25 skips on baseline).
    - `k0_5_elf_sound::k0_5_elf_binary_complete` (4,535 decls, 55.63 MB): `exit = 21`, `4,237 / 4,535` verified (`21` skips, `277` dep-skips, `0` rejections) in `269.09s`.
    - Full 9-root `k0_5_final.k0` self-check (9,466 decls, 95.37 MB — previously failed with `exit = 34` / `SIGSEGV` on baseline 64 MiB stdin / 512 MiB BSS ELF): `exit = 21`, **`8,912 / 9,466` verified (`94.1%`)** (`50` skips, `504` dep-skips, `0` rejections) in `582.87s`.
  - Remaining follow-up to reach `exit = 0` on the full 9,466-decl self-check: reclaim per-decl temporary arena nodes across declarations (resetting `arena_len` back to the parsed baseline `n_nodes` at the end of each declaration, eliminating cumulative `arena_oom` across the 20M-node arena) and/or add a verified conversion memo table.
- 2026-12-24: Closed: merged into [[core-kernel-bootstrap]]. About a program whose proof is gone; the lesson is listed there
