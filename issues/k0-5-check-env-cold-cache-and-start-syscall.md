---
title: K0.5 polish: cold-cache dev-limit cost on k0_5_check_env_sound, _start syscall trace, and c0 lint cleanup
status: open
labels: [kernel,perf,native]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-13
---

Follow-up to [[core-kernel-bootstrap]] after closing Horizon 1 (`a6f8b0549`).

## Open polish items

1. **Cold-cache check cost on `lib/c0/k0_5_check_env_sound.hthr`:** Against a cold cache, `heather check --limits dev --cache lib/c0/k0_5_check_env_sound.hthr` hits `--limits dev`'s 60s multi-core CPU cap (passes under `--limits memory=8G,cpu=180,core=0` and is fast once cached). Profile the 2–3 heaviest declarations with `--timings` and factor them so cold CI / `every_library_module_checks` stays comfortably under `--limits dev`.
2. **`_start` Linux syscall trace glue (proved in Heather, K0 fuel polish open):** `lib/c0/k0_5_start_{helpers,elf_stages,sound}.hthr` now proves end-to-end Linux syscall-trace soundness (`k0_5_start_strict_sound` / `k0_5_start_strict_sound_le3`) over `linux_x86_64_io` + `LinuxRun` for the strict `.k0` text path (`SYS_read` loop → `"k0 1"` → `k0_5_parse_text` → `k0_5_arena_validate` → mode 4 → `k0_5_init_ctx` → `LBL_CHECK_ENV` → `SYS_write` → `SYS_exit(0)`), checking with `--deny-axioms` and exporting 5,795 decls with 0 refused / 0 rejected. Remaining follow-up: factor the 13 `skipped-fuel` decls at 10M/128M (2 pre-existing in `x86_64` + 11 unary-address / `hstep` helpers in `k0_5_start_*`) so `_start` enters `scripts/k0-5-verify`, and discharge `hdom` from parser postconditions.
3. **Minor style warnings in `lib/c0/`:** Clean up the pre-existing lint warnings in `lib/c0/c0_high.hthr` (27), `lib/c0/c0_high_hoare.hthr` (3), and `lib/c0/k0_5_parse.hthr` (5) (`f(a)(b)` curried calls, trailing lambdas in `match`).
