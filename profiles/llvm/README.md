# LLVM X86 Scheduling Model Profiles

These compact microarchitecture profiles are extracted offline from the
LLVM Project (`llvmorg-20.1.0`, commit `24a30daaa559829ad079f2ff7f73eb4e18095f88`)
by `scripts/import-llvm-sched`, which is in the tag `legacy-final-2026-12`
together with the tools that read these files. Nothing reads them today.

`lea_lat` is the latency of the simplest address. One that multiplies its index
by 2, 4 or 8 took two cycles, not one, when we measured it on an Intel Xeon of
family 6, model 207.

## License & Attribution

All `.json` files in this directory are derived from LLVM's
`llvm/lib/Target/X86/X86Sched*.td` TableGen scheduling models and are
licensed under **`Apache-2.0 WITH LLVM-exception`** (see
[`LICENSE-LLVM.txt`](LICENSE-LLVM.txt)). Heather's own code remains
dual-licensed under `MIT OR Apache-2.0`.

## Generated Profiles

| Profile | CPU | Issue | ROB | ALU / Ld / St / Br | L1 Load | Misp | Mul | Div64 | Popcnt | Tzcnt | Lzcnt | Bswap64 |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| `zen2.json` | AMD Zen 2 (Znver2) | 4 | 224 | 4 / 3 / 3 / 4 | 4 | 17 | 4 | 41 | 1 | 2 | 1 | 1 (1u) |
| `zen3.json` | AMD Zen 3 (Znver3) | 6 | 256 | 4 / 3 / 2 / 2 | 4 | 13 | 3 | 17 | 1 | 2 | 1 | 1 (1u) |
| `zen4.json` | AMD Zen 4 (Znver4) | 6 | 320 | 4 / 3 / 2 / 2 | 4 | 13 | 3 | 17 | 1 | 2 | 1 | 1 (1u) |
| `skylake.json` | Intel Skylake Client | 6 | 224 | 4 / 2 / 1 / 2 | 5 | 14 | 3 | 102 | 3 | 3 | 3 | 2 (2u) |
| `icelake.json` | Intel Ice Lake | 6 | 352 | 4 / 2 / 2 / 2 | 5 | 14 | 3 | 102 | 3 | 3 | 3 | 2 (2u) |
| `alderlake.json` | Intel Alder Lake P-core (Golden Cove) | 6 | 512 | 5 / 3 / 2 / 2 | 5 | 14 | 3 | 18 | 3 | 3 | 3 | 2 (2u) |
| `sapphire_rapids.json` | Intel Sapphire Rapids (Golden Cove Xeon) | 6 | 512 | 5 / 3 / 2 / 2 | 5 | 14 | 3 | 18 | 3 | 3 | 3 | 2 (2u) |

Note: LLVM `.td` models capture core pipeline widths, execution pipes,
and instruction latencies/µops, but do not model system-specific L2/L3/DRAM
latencies, prefetcher thresholds, or host branch-predictor dynamics. Use
these files as priors and refine them for a specific machine.
