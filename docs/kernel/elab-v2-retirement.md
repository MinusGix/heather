# Retirement of the original K1 elaborator

Baseline `8b2f1bfb7` (`8b2f1bfb7d6e2b4bb243511b9802a2c63a5286ea`), before removal.
The original `elab-v2` took syntax-v2 trees to checked K1 declarations and
served as a reference while the arena implementation matured. The replacement
keeps terms in the K1 arena, checks there and exports declarations for wire
replay by the independent K1 kernel. By this commit the CLI already used
the arena. Only benchmarks, examples and tests still needed the old crate.

The retirement milestones were 13/13 standalone files, 74/74 files in
Waves 1–5, 5/5 selfcheck files and 163/163 arena tests.
[The lane record](k1-lanes.md) records FQ SIGN OFF on FO's recursive
argument fix and FR's subsequent selfcheck count update and 208/208
self-replay. These are historical milestones. The two term parity tests
retain the reference engine's K1 wire declarations from this commit as
fixtures and compare decoded declarations before checking fresh wire replay.

## Final release measurements

Debian 13 x86-64, Linux 6.18.64, AMD EPYC 9V74 under KVM, five visible
CPUs with a four-CPU quota, 16 GiB memory limit, rustc 1.100.1
(20ddd0171 2026-11-25), Cargo release profile. Timings vary on a shared VM.
Each pair is **elab-v2 / elab-v2-arena**. Speedup is old time divided by
arena time. RSS change is arena minus old. Dashes mark unavailable metrics.

| Workload | Wall ms | Speedup | Decls/s | Peak RSS MiB | Δ MiB | Rollback ns |
|---|---:|---:|---:|---:|---:|---:|
| Unified 10k | 16.457 / 4.359 | 3.78× | 607637 / 2294073 | 12.7 / 8.5 | −4.2 | 17166 / 4416 |
| Unified 100k | 128.633 / 55.814 | 2.30× | 777403 / 1791656 | 92.8 / 60.8 | −32.0 | 24757 / 13410 |

Unified times pre-parsed constant functions, discards callbacks, and rejects
one false theorem after each batch. Each row runs in a fresh process with
one warmup and independent medians of three samples. Linux VmHWM includes setup.

| Retained declarations | Wall ms | Speedup | Decls/s | Peak RSS KiB | Δ KiB | Rollback ns |
|---|---:|---:|---:|---:|---:|---:|
| Single 10k | 250.537 / 69.153 | 3.62× | 39914 / 144607 | 46080 / 33472 | −12608 | 4567 / 961 |
| Single 100k | 2416.551 / 740.214 | 3.26× | 41381 / 135096 | 438308 / 309052 | −129256 | 5579 / 982 |
| certified_lookup (12) | 20.268571 / 21.310215 | 0.95× | 592 / 563 | 3220 / 4788 | +1568 | — |
| erased (2) | 0.169445 / 0.157166 | 1.08× | 11803 / 12725 | 2248 / 2372 | +124 | — |
| location (9) | 7.159004 / 7.685698 | 0.93× | 1257 / 1171 | 2844 / 2904 | +60 | — |
| logic (65) | 9.627793 / 7.418384 | 1.30× | 6751 / 8762 | 3168 / 3320 | +152 | — |
| option_result (5) | 0.453794 / 0.269556 | 1.68× | 11018 / 18549 | 2344 / 2380 | +36 | — |
| pair (3) | 2.037239 / 1.166758 | 1.75× | 1473 / 2571 | 2604 / 2712 | +108 | — |
| relation_function (3) | 0.480474 / 0.433934 | 1.11× | 6244 / 6913 | 2412 / 2428 | +16 | — |

Five alternating rounds per workload, old first in round one. Each cell
uses the median of five fresh processes. Single mixes implicit arguments,
matches and equality proofs. Both sizes matched declaration for declaration.
Rollback used a separate process per engine and size, median of 11 attempts.
Each Wave 1 process reported the median of 11 iterations. Timers exclude
parsing and destruction. Both engines passed 7/7. Arena took longer on
certified_lookup and location and used more peak memory on every Wave 1 file.

| CLI check | Files | Declarations | Arena wall ms | Decls/s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Wave 4 | 23 | 332 | 110.803 | 2996 | 5900 |
| Wave 5 | 15 | 167 | 158.446 | 1054 | 4236 |

CLI medians of five fresh processes per entry, warm filesystem cache,
including startup and exit (monotonic clock around fork/exec and wait4,
ru_maxrss). The CLI has no old-engine mode, so no paired delta applies.

## Size at the baseline

| Physical lines | elab-v2 | elab-v2-arena | Change |
|---|---:|---:|---:|
| Production Rust, recursive src | 4759 | 6296 | +1537 |
| All Rust including tests and examples | 6675 | 9177 | +2502 |
| Solver, src/solve.rs alone | 1734 | 1014 | −720 |
| All tracked files | 7062 | 9664 | +2602 |

Counts include comments and blank lines. Solver file boundaries differ
(e.g. arena has a separate levels.rs). The deleted tree had 18 files,
including the data.hthr fixture preserved in the arena tests.

## Reproduce from history

Inspect with `git ls-tree -r 8b2f1bfb7:crates/elab-v2`. Use the entire
matching workspace for the historical manifests, fixtures and drivers.

```bash
git worktree add --detach ../heather-before-retirement 8b2f1bfb7
cd ../heather-before-retirement
cargo run --release -p heather-k1-bench -- --unified
cargo build --release -p heather-elab-v2-arena --examples
cargo build --release -p heather-k1-cli
examples=target/release/examples
paired() {
  local round engine
  for round in {1..5}; do
    engines=(old new)
    if ((round % 2 == 0)); then engines=(new old); fi
    for engine in "${engines[@]}"; do
      "$examples/$1" "$engine" "${@:2}"
    done
  done
}
for n in 10000 100000; do
  paired single "$n"
  for mode in old-rollback rollback verify; do "$examples/single" "$mode" "$n"; done
done
for file in crates/k1-corpus/wave1/*.hthr; do
  paired wave1 "$(basename "$file" .hthr)" 11
done
for wave in 4 5; do
  for run in {1..5}; do
    /usr/bin/time -v target/release/heather-k1 check "crates/k1-corpus/wave$wave/entry.hthr"
  done
done
for d in crates/elab-v2 crates/elab-v2-arena; do
  for path in "$d/src/*.rs" "$d/*.rs" "$d/src/solve.rs" "$d"; do
    git ls-files -z "$path" | xargs -0 wc -l | tail -1
  done
done
```

GNU time gives rounded wall time. Use a monotonic timer for sub-centisecond precision.
