---
title: K0.5 polish: cold-cache dev-limit cost on k0_5_check_env_sound, _start syscall trace, and c0 lint cleanup
status: closed
labels: [kernel,perf,native]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-24
---

Follow-up to [[core-kernel-bootstrap]] after closing Horizon 1 (`a6f8b0549`).

## Open polish items

1. **Cold-cache check cost on `lib/c0/k0_5_check_env_sound.hthr`:** Against a cold cache, `heather check --limits dev --cache lib/c0/k0_5_check_env_sound.hthr` hits `--limits dev`'s 60s multi-core CPU cap (passes under `--limits memory=8G,cpu=180,core=0` and is fast once cached). Profile the 2–3 heaviest declarations with `--timings` and factor them so cold CI / `every_library_module_checks` stays comfortably under `--limits dev`.
2. **`_start` Linux syscall trace glue (DONE & verified in Rust + Lean 4!):** `lib/c0/k0_5_start_{helpers,elf_stages,sound}.hthr` unconditionally proves end-to-end Linux syscall-trace soundness (`k0_5_start_strict_sound` / `k0_5_start_strict_sound_le3`, 0 `K0AlgMeta` obligations!) over `linux_x86_64_io` + `LinuxRun` for the strict `.k0` text path (`SYS_read` loop → `"k0 1"` → `k0_5_parse_text` → `k0_5_arena_validate` → mode 4 → `k0_5_init_ctx` → `LBL_CHECK_ENV` → `SYS_write` → `SYS_exit(0)` → `K0StrictEnvWF` / `K0StrictEnvWFLe3`). All 13 K0 fuel skips were eliminated (`f961ee83b`), wired into `scripts/k0-5-verify`, and strictly verified in both Rust `k0_check` and Lean 4 `k0_lean` `FastCheck` (**9,006/9,006**, `diff = 0`, 0 axioms, 0 skips, 0 rejections, 139.4s Lean). Optional polish: discharge `hdom` from parser postconditions.
3. **Minor style warnings in `lib/c0/`:** Clean up the pre-existing lint warnings in `lib/c0/c0_high.hthr` (27), `lib/c0/c0_high_hoare.hthr` (3), and `lib/c0/k0_5_parse.hthr` (5) (`f(a)(b)` curried calls, trailing lambdas in `match`).

## Log

- 2026-12-17: What `k0_5_start_strict_sound` leaves between itself and the emitted file (Rust emitter bytes, legacy `.k0b` modes, the level bound as a premise) is filed as [[k0-5-file-trust-boundary]]; `hdom` stays owned here.
- 2026-12-24: Closed: merged into [[core-kernel-bootstrap]]. About files that are gone; the theorem is described there
