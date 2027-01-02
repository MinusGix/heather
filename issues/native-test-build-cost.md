---
title: Native command line tests dominate the full check on four cloud CPUs
status: open
labels: [testing,performance,tooling]
area: infrastructure
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## What takes time

Run `HEATHER_TEST_JOBS=3 RUST_TEST_THREADS=4 scripts/test` and sum the CPU seconds on the lines starting with `[done`. They include each test binary's children. Count compilation and the library check separately.

On this cloud host (4 CPU quota, 5 visible CPUs, 16 GiB), the full run at `881705b8dac1` took 11,397 s elapsed. Of 27,005 CPU seconds in the tests, 23,316 (86%) were in the CLI crate. The largest three were `race.rs` (3,248), `executables.rs` (3,060) and `objects.rs` (2,952). The fast kernel and elaborator test binaries together took 138. An idle cold library check at the Wave A starting point took 321 s elapsed. Repeatedly compiling small programs is a different workload.

For the 177 binaries in common with the [GitHub run at 1ab363b1e600](https://github.com/MinusGix/heather/actions/runs/53068742953), the sums were 25,346 CPU seconds here and 5,979 there. The checker, library and CLI tests had the same sources. GitHub ran parts on different machines, two binaries at a time on each. Rust versions, load, cache state and parallelism can differ. The ratio cannot isolate CPU speed. An earlier [breakdown of structural costs](../docs/infrastructure/structural-costs.md) also points to opening the library for each program.

## Why the last few tests can take longer

`HEATHER_TEST_JOBS` is an upper bound. The runner reserves 8 GiB of available memory after accounting for the previous peak of the next binary and how much those already running could grow. The last six binaries in the next run had previous peaks of 4.2 to 6.1 GiB each. With less than 16 GiB available the runner could start only one at a time, even with three jobs requested. The limit on a single binary is separate. A single run of `remembered.rs` exceeded its previous peak by over 5 GiB during the [replay regression](native-remembered-memory.md).

The set of tests run can be the same while the amount of work changes. In the first run `run_calls_the_compiled_function` stopped at the first of 18 calls, `main::sum []`, with an overflow. After the compiler could finish that proof, the test reached the recursive factorial, the function taking a list index and all the error cases. Each new function requires a different proved runner. Repeating a function with different arguments can reuse it.

For the whole of [projects.rs](../crates/k1-cli/tests/projects.rs) the earlier run took 501 CPU seconds. The next run with the checker through `fedc95fe3` took 3,620 CPU seconds and passed all 11. It ran for 2,938 seconds on a busy machine. Each invocation starts a new compiler process, even with the library cached.

There is parallelism inside each binary too. During `race.rs` the host reported five CPUs to Python, so `scripts/race` started five builds concurrently. Another test in the binary was checking the timing proofs at the same time. The cgroup quota allowed four CPUs across all the binaries.

In the second run, `scripts/race --check` built 42 different projects, one for each of the 42 programs in the comparison. The first and last results appeared 845 seconds apart. The three tests in that binary took 1,198 seconds elapsed and 3,409 CPU seconds. All passed. The 23 tests in `objects.rs` also passed, in 1,153 seconds elapsed and 3,331 CPU seconds.

Keep the sources fixed during measurements. On the second run, Rust edits during the suite caused a rebuild in the documentation tests. That command used 1,898 CPU seconds compared with 13.6 in the first run. The time for the initial build is reported separately.

A separate focused release run used a single low-priority Cargo job while those tests were still running. Cargo reported 65 min 57 s to build. The first six executables after the build (270 tests passed, 1 ignored) finished in 12.2 s combined. During a 120.1 s sample with the compiler and the suite both active, the cgroup's `usage_usec` rose by 472.7 CPU seconds out of the 480.3 available. Keep the build and test times separate and measure a checkout with no competing jobs before changing the defaults.

In the second run all six tests in `executables_with_resources.rs` passed. This took 1,224 s elapsed and 3,078 CPU seconds. The earlier run took 967 CPU seconds and did less work, since four tests stopped before reaching all their builds and proof checks.

## A runner that stops early

The second run started at `4d955e246609` and picked up edits during the build. The runner started before `b52b7c6eb`. It was killed with 176 of 178 commands reported, after 19,853 s including the build. At the time of the last sample it had spent over 4,300 CPU seconds in the runner itself. The cgroup reported no out-of-memory kill. Exit 137 does not identify what sent the signal.

The 1,800 s CPU limit in `scripts/test` applies to the runner as well as to each child. On this host, repeating a fixed calculation in a single Python process under `scripts/capped` with `CPU_SECONDS` of 1, 2 and 3 ended with signal 9 after 2.64, 4.78 and 7.61 CPU seconds respectively, measured by the parent with `getrusage`. Under the third limit, the process's own CPU clock also exceeded seven seconds before it stopped. The values do not establish the cause of the interrupted run. They do show why comparing its CPU total to the limit, or directly to a different host, can mislead. Keep the limits and avoid polling unrelated processes.

The wrapper printed a normal suite summary because four tests had already failed. That hid the incompleteness from `scripts/sentinel`. The wrapper now recognizes 101 with failed tests as a completed failure. With any other nonzero status it marks the suite incomplete even after some failures. The test in `scripts/test-run-test-binaries.py` supplies three exit statuses to `scripts/test --part race` without building any programs.

### 🔴 ALSO FAILING ON MASTER

On `1ab363b1e600165c73351bb27f336e1a42542938`, one of the three simulated outcomes gave the wrong summary. The 137 case looked complete. The cases for failed tests (101) and a missing binary result (102) were classified correctly.

All four failures in `executables_with_resources.rs` in the first run also appeared on master `1ab363b1e600165c73351bb27f336e1a42542938` (4 of 6).

The first run had 5 failures in `projects.rs`, 4 in `objects.rs` and 1 in `race.rs`. All ten test names appear in the [run on master `1ab363b1e600165c73351bb27f336e1a42542938`](https://github.com/MinusGix/heather/actions/runs/53068742953). The three binaries took 501, 2,952 and 3,248 CPU seconds here respectively. Comparing them to a passing run measures both the new code and work the earlier run never reached.

## Small reproduction

From a fresh directory outside the checkout, with `root` set to the absolute path to the checkout that ran the tests, write

```heather
import std::word;
fn main() → u8 { 7 }
```

to `by.hthr`. Run this twice and then with `--timings` appended. Check that `"$root/scripts/capped" ./by` exits with 7.

```sh
HEATHER_LIB_DIR="$root/lib" "$root/scripts/capped" "$root/target/debug/heather" build by.hthr --root . --cache "$root/target/k1-cache"
```

At the code used for the Wave A run through `fedc95fe3`, a hit took 4.95 CPU seconds (3.86 user and 1.09 system). A build with `--timings` took 42 CPU seconds and 903 MiB peak RSS. That option bypasses the finished build in `compile::once` but still uses the module cache. Its largest entries involved reading the cache and planning imports. Phases on different threads overlap. The box was busy, so compare again when idle before estimating savings. In particular, even a hit constructs the first set of questions, discovers its files and computes an identity from their contents.

## Import discovery

On the repeated build above, `strace -f -c -e trace=statx` counted 108,953 metadata queries. Five paths accounted for 100,065 of them. The library's `x86` directory was queried 51,236 times, `self` and `self.hthr` 17,292 times each, `std` 10,593 times and `native` 3,652 times.

`Roots::holding` checks which of two roots has the first component of an import. When a library file imports another, both choices are the library. Also, the check for a missing standard library only needs to consult the file system if the library is missing. Neither change caches whether a project has a local file.

In separate measurements of one discovery pass, a single worker found the same paths, texts, module names, import order and entry and library flags before and after. The counts below are calls to `statx`.

| Roots of the import search | Files | Before | After |
| --- | ---: | ---: | ---: |
| The entry file and `native::{native, forms, copies, machine::names}` | 624 | 21,944 | 632 |
| Those files and the 16 modules in [PROGRAM](../crates/k1-cli/src/build/native/program.rs) | 1,028 | 52,263 | 1,117 |

These counts measure redundant lookups. The second case took 2.14 and 2.41 CPU seconds respectively in a single pair on a busy host. System time fell from 0.50 to 0.25 seconds. Measure a complete build on an idle machine before estimating elapsed time saved.

## Wave A measurements on an idle 4-core host (`1d5c704c`)

Measured on an idle 4-core Xeon VM (15 GiB RAM, Ubuntu 24.04, `rustc 1.101.0`, system `gcc`/`clang 18.1.3`, separate `target/` and `target/k1-cache`):

- **Compile time (separated from tests)**: `cargo build --release -p heather-k1-cli --bin heather` took **3m 05s**; `cargo test --workspace --no-run` (debug) took **567.16 s** (9m 27s).
- **Small native build (`by.hthr`, warm library cache)**:

| Build | Mode | Wall | CPU (user + sys) | `statx` calls |
| --- | --- | ---: | ---: | ---: |
| Cold (warm lib cache) | release | 7.01 s | 15.16 s (14.02 + 1.14) | — |
| Hit | release | 0.35 s | 0.92 s (0.78 + 0.14) | 2,003 (54 errors) |
| `--timings` | release | 6.68 s | 14.58 s (13.40 + 1.17) | 2,464 (54 errors) |
| Cold (warm lib cache) | debug | 8.00 s | 17.05 s (15.71 + 1.34) | — |
| Hit | debug | 0.36 s | 0.97 s (0.84 + 0.12) | — |
| `--timings` | debug | 7.59 s | 16.47 s (15.20 + 1.27) | — |

  `--timings` `statx` calls fell from **108,953** to **2,464** (**44.2× fewer**). The `dev` vs `release` multiplier is only ~12% here: the dominant cost in every fresh `heather` process is `read cache` (5.84 s release / 6.80 s debug), `plan imports` (3.88 / 4.34 s), `open the library` (3.17 / 3.61 s), `parse` (1.35 / 1.52 s), and `load imports` (1.00 / 1.05 s), vs 0.30–1.09 s each for actual compile/prove questions. `strace -f` also observed **1,448** thread attaches across the two release builds (~700 per build) from `schedule::map` spawning fresh `nesting::spawn` threads per call.
- **1 vs 2 binaries × 1 vs 4 test threads** (`blocks` 3 tests + `contracts` 4 tests, debug, all `rc=0`):

| Cell | State | Wall | CPU (user + sys) | Effective |
| --- | --- | ---: | ---: | ---: |
| 1 bin × 1 thr (`blocks`) | cold proof builds | 82.77 s | 108.96 s (100.04 + 8.93) | 1.32× |
| 1 bin × 4 thr (`blocks`) | cache hits | 1.52 s | 4.71 s (4.21 + 0.50) | 3.10× |
| 1 bin × 1 thr (`contracts`) | cold proof builds | 286.37 s | 461.00 s (426.81 + 34.19) | 1.61× |
| 1 bin × 4 thr (`contracts`) | warm/repeated | 51.25 s | 128.96 s (120.25 + 8.71) | 2.52× |
| 2 bin × 1 thr | warm/repeated | 77.45 s | 129.82 s (119.93 + 9.89) | 1.68× |
| 2 bin × 4 thr | warm/repeated | 52.41 s | 131.94 s (122.71 + 9.22) | 2.52× |

  On the same warm work, total CPU stays nearly flat (`128.96–131.94 s`, +2.3% at 2×4), while 4 threads raises effective parallelism from 1.68× to 2.52× because `blocks` finishes in 1.5 s and leaves `contracts` running alone under 1 thread. Cold proof builds populated the cache (`blocks` 23× less CPU warm; `contracts` 3.6× less CPU warm).
- **Standalone full suite (`scripts/test`, default `HEATHER_TEST_JOBS=2`, `RUST_TEST_THREADS=4`, warm cache)**: **178/178 binaries PASS**, **1,707 passed, 0 failed, 11 ignored**, **11,655 s CPU**, **4,077 s wall** (down from 27,005 s CPU / 11,397 s wall at `881705b8dac1`). The runner stayed around **7.5–7.6% CPU** (~77 s after 16m 49s) with `b52b7c6eb`, down from >4,300 s earlier. CLI binaries remain **9,972.7 s / 11,654.5 s (85.6%)** of CPU: `race.rs` (1,239.3 s CPU / 333.9 s wall / 4.3 GiB), `objects.rs` (1,227.1 s / 334.3 s / 6.5 GiB), `executables_with_resources.rs` (1,074.7 s / 410.0 s / 6.0 GiB), `projects.rs` (995.6 s / 376.7 s / 5.7 GiB), `executables_with_memory.rs` (778.2 s / 257.5 s / 5.0 GiB), `library.rs` (721.9 s / 192.4 s / 2.1 GiB), `executables.rs` (575.4 s / 159.9 s / 2.0 GiB), `extern_c.rs` (555.0 s / 151.4 s / 3.1 GiB).
- **Remaining systematic costs**: (1) each CLI test invocation pays ~15–17 CPU-s reopening/planning/reading the cached library in a fresh process (addressed structurally by Wave B shared `World` / warm manifest), (2) `scripts/run-test-binaries`'s `RESERVE = 8 GiB` serializes the 5–6.5 GiB binaries on 15–16 GiB hosts, (3) `scripts/race` uses `JOBS = os.cpu_count() or 1` without respecting cgroup quotas or `CARGO_BUILD_JOBS`/`HEATHER_TEST_JOBS`, and (4) `schedule::map` spawns fresh OS threads per call (~700 per tiny build).

## Next check

Compare one and two test binaries with one and four test threads on the same machine, separating hits from builds after a change. Measure file discovery, import planning and reading cached modules. Preserve the existing proof, execution, replay, error and resource checks, and test edits that invalidate an answer. Account for nested workers in `scripts/race` and the compiler. The suite monitor also spent a quarter of a CPU scanning unrelated processes on this host. That part was addressed in `b52b7c6eb`.

