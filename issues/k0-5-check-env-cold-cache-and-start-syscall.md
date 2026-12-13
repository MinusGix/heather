---
title: K0.5 polish: cold-cache dev-limit cost on k0_5_check_env_sound, _start syscall trace, and c0 lint cleanup
status: open
labels: [kernel,perf,native]
area: kernel
milestone: [none]
created: 2026-12-10
updated: 2026-12-10
---

Follow-up to [[core-kernel-bootstrap]] after closing Horizon 1 (`a6f8b0549`).

## Open polish items

1. **Cold-cache check cost on `lib/c0/k0_5_check_env_sound.hthr`:** Against a cold cache, `heather check --limits dev --cache lib/c0/k0_5_check_env_sound.hthr` hits `--limits dev`'s 60s multi-core CPU cap (passes under `--limits memory=8G,cpu=180,core=0` and is fast once cached). Profile the 2–3 heaviest declarations with `--timings` and factor them so cold CI / `every_library_module_checks` stays comfortably under `--limits dev`.
2. **`_start` Linux syscall trace glue:** `k0_5_elf_sound::k0_5_elf_binary_complete` composes the three proved machine-code stages (`k0_5_parse` -> `k0_5_arena` -> `k0_5_check_env` -> `K0StrictEnvWFLe3`) directly on `k0_5_elf_prog()`, while the ~1.7 KB `_start` assembly driver (`SYS_read` loop + BSS arg setup + `SYS_write` + `SYS_exit`) currently only proves `k0_5_elf_exit_contract`. Connect `_start` through `linux_x86_64_wp` so the entire `stdin -> SYS_exit(0)` trace is proved.
3. **Minor style warnings in `lib/c0/`:** Clean up the pre-existing lint warnings in `lib/c0/c0_high.hthr` (27), `lib/c0/c0_high_hoare.hthr` (3), and `lib/c0/k0_5_parse.hthr` (5) (`f(a)(b)` curried calls, trailing lambdas in `match`).
