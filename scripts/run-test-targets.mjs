#!/usr/bin/env node
// Run Cargo-built libtest executables with bounded target-level concurrency.
// scripts/test owns compilation and invokes this helper only for unfiltered
// workspace runs. Keep policy (limits, lanes, doctests) there; this file owns
// scheduling, buffered output, and exact result accounting.

import { execFile, execFileSync, spawn } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, dirname, join, normalize, resolve } from "node:path";
import { fileURLToPath } from "node:url";

// Per-child address-space cap (`ulimit -v`): the machine-protection rail.
// 6 GiB since 2026-09-11, when the default of eight kernel workers took the
// x86 certificate builds to ~3.2 GB peak RSS (4 GiB was the first guess).
const LIMIT_KIB = 6 * 1024 * 1024;
// Per-child working-set budget the job count is planned against. Measured
// peak RSS across all 323 targets is <410 MiB for 99% of targets and <1 GiB
// for the heaviest; 1.5 GiB (1 GiB when the suite daemon holds the shared
// world under its own reserve) leaves ample headroom while live MemAvailable
// backpressure pauses spawns if the host tightens.
const BUDGET_KIB = 1536 * 1024;
const DAEMON_CHILD_BUDGET_KIB = 1024 * 1024;
const RESERVE_KIB = 2 * 1024 * 1024;
const OUTPUT_LIMIT = 1024 * 1024;
// The child's CPU rail, in seconds (`ulimit -t` in limitedCommand). Recorded
// next to every target's CPU time so a target drifting toward it is visible
// in the history before the day it crosses and SIGKILLs
// (issues/test-runner-records-no-per-target-cpu.md).
const CPU_RAIL_SECONDS = 300;
const CPU_WARN_FRACTION = 0.5;
// Targets whose every test spawns one `heather write-elf` of a whole tool,
// each its own process under the rail it inherits: the compile by kernel
// evaluation and the certificate's kernel check, over warm images, at width
// one. sort's sits at the rail on an idle cloud box (about 300–345 CPU-s at
// both 2026-11-02 and 2026-11-04 master, byte-identical ELF), tac's just
// under, and a slower box takes several more across: the 2026-11-03 and
// 2026-11-04 master reds (issues/native-sort-gate-rail.md). They keep the
// address-space cap; the CPU rail is three times the default until a cheaper
// certificate brings the tools back under it.
// native_linked compiles each linked export (`compile-x86`, one process
// each): SHA-256's three sat at 75 to 95% of the rail over a cold store
// once the optimizer searched by default, the 2026-11-16 and 2026-11-17
// master reds, and past it with the stage that puts new words
// (issues/optimizer-search-compile-cost.md).
// The library gate checks whole folders. Downstream of an import cycle
// --build-jobs leaves the folder child to check the closure itself.
// lib/native used 972 CPU-s even with part of that closure cached.
export const CPU_RAIL_OVERRIDES = new Map([
  ["native_cat", 900], ["native_tools", 900], ["native_linked", 900], ["library", 1800],
]);
export function cpuRail(name) { return CPU_RAIL_OVERRIDES.get(name) ?? CPU_RAIL_SECONDS; }

// The exact suite took 9,995 s on a four-core host after a prelude change.
// The entire test phase needs a different deadline from the fast lanes.
// All lanes retain the per-process CPU and address-space limits above.
// `HEATHER_SUITE_TIMEOUT_SECS=0` (or `off`/`none`) disables the ceiling.
const LOCAL_SUITE_TIMEOUT_SECONDS = 600;
const CLOUD_SUITE_TIMEOUT_SECONDS = 1800;
const FULL_SUITE_TIMEOUT_SECONDS = 4 * 60 * 60;
export function suiteTimeoutSeconds(env = process.env, lane = "custom") {
  const raw = env.HEATHER_SUITE_TIMEOUT_SECS;
  if (raw !== undefined && raw !== "") {
    const trimmed = String(raw).trim().toLowerCase();
    if (trimmed === "0" || trimmed === "off" || trimmed === "none") return null;
    const parsed = Number(trimmed);
    if (Number.isFinite(parsed) && parsed > 0) return parsed;
  }
  if (lane === "full") return FULL_SUITE_TIMEOUT_SECONDS;
  return env.CLAUDE_CODE_REMOTE === "true" ? CLOUD_SUITE_TIMEOUT_SECONDS : LOCAL_SUITE_TIMEOUT_SECONDS;
}

export function parseArtifacts(text, root = process.cwd()) {
  const seen = new Set();
  const artifacts = [];
  for (const line of text.split("\n")) {
    if (!line.trim()) continue;
    let msg;
    try { msg = JSON.parse(line); } catch { continue; }
    if (msg.reason !== "compiler-artifact" || !msg.executable || !msg.profile?.test) continue;
    if (seen.has(msg.executable)) continue;
    seen.add(msg.executable);
    // Normalized: crates/elab-unit's lib is `../elab/src/lib.rs` from its
    // own manifest directory, and the label should name the file.
    const srcPath = normalize(msg.target.src_path);
    const src = srcPath.startsWith(`${root}/`) ? srcPath.slice(root.length + 1) : srcPath;
    // `heather-kernel-lib` is `heather-kernel`'s library split into a package
    // of its own (crates/kernel-lib/Cargo.toml, for the opt-level); its unit
    // tests keep the label, and so the timing history, they had before.
    const packageName = String(msg.package_id).split("#").at(-1).split("@")[0].replace(/-lib$/, "");
    artifacts.push({
      executable: msg.executable,
      name: msg.target.name,
      label: msg.target.kind.includes("test") ? src : `${packageName} (${src})`,
      // Exclusive targets run alone, after the parallel phase: the bench
      // smoke needs a quiet box to time.
      exclusive: EXCLUSIVE_TARGETS.has(msg.target.name),
    });
  }
  return artifacts;
}

export const EXCLUSIVE_TARGETS = new Set(["frontend_bench_smoke"]);

// Unfiltered --fast only. Select the native and sweep binaries by source
// path: new exports, new test names and new files must stay in the acceptance
// matrix without growing the inner loop. The small mixed targets still test
// support discovery, refusal, export and strict replay. Other crates can
// have binaries of exactly the same names.
const FAST_SMOKES = new Map([
  ["crates/cli/tests/native.rs", [
    "missing_support_library_errors_explicitly",
    "substituted_support_module_is_refused",
    "support_dir_flag_and_env_work_out_of_tree",
  ]],
  ["crates/core-kernel/tests/library_sweep.rs", ["k0_checks_std_list_closure", "k0_checks_semiring_pruned"]],
  ["crates/export/tests/library_sweep.rs", ["std_list_closure_exports"]],
]);
const FAST_SKIP = new Map([
  ["crates/cli/tests/library.rs", "every_library_module_checks"],
  ["heather-cli (crates/cli/src/main.rs)", "native::tests::the_bundled_library_checks"],
  ["crates/cli/tests/perf_heatmap.rs", "native_owned_explain_optimizer_pass_impact_and_json"],
  ["crates/elab/tests/frontend_bench_smoke.rs", "every_family_builds_validates_and_runs_one_round"],
]);

export function selectSuiteArtifacts(artifacts, fast) {
  if (!fast) return artifacts;
  return artifacts.flatMap((target) => {
    const smoke = FAST_SMOKES.get(target.label);
    if (smoke) return [{ ...target, args: ["--exact", ...smoke] }];
    if (target.label.startsWith("crates/cli/tests/native")
        || /^crates\/(core-kernel|export)\/tests\/.*_sweep\.rs$/.test(target.label)) return [];
    const skip = FAST_SKIP.get(target.label);
    if (skip) return [{ ...target, args: ["--skip", skip] }];
    return [target];
  });
}

// Targets whose run builds a store other targets read, each with the targets
// that read it. The library gate (crates/cli/tests/library.rs) builds the CLI
// image store, and native_cat/native_tools/native_utf8's `write-elf` replays its closure
// from it (every module is keyed by its own closure,
// docs/infrastructure/module-dag-design.md); cold, one `write-elf` would build that closure
// itself, past the CPU rail. So a prerequisite starts first and its readers
// wait, while every other target fills the slots it leaves idle. A
// prerequisite the run does not hold blocks nothing.
//
// A reader needs only the images its own loads replay, not the whole gate:
// `built` names the folders whose loads cover them (every file the native
// targets hand to `write-elf` is in one, and `write-elf`'s fixed imports,
// `WRITE_ELF_IMPORTS`, are in lib/native's closure), and `store` the image
// store. While the prerequisite runs, the runner asks `heather check
// --unbuilt` (BuildPlan, docs/infrastructure/module-dag-design.md §12: image headers only,
// nothing elaborated) every PROBE_SECONDS, and releases the readers as soon
// as nothing there is unbuilt; if that never happens they start when the
// prerequisite finishes, pass or fail, as before. Warm, the first probe
// releases them.
// scripts/test used to run the gate alone as a warmup before this phase and
// then again here as a test (issues/library-gate-warmup-runs-alone.md).
// `built` is mirrored by the library gate's `--build-first` (crates/cli/tests/library.rs).
export const PREREQUISITES = new Map([["library", {
  // write-elf's tests, and since `compile-x86` keys its bundled library as
  // the loader does, the compile-x86 tests and the `heather` binary's
  // native tests, which share the gate's store
  // (issues/native-tests-share-the-gate-store.md). `compile-owned`
  // (native_owned) reads the same store and the ownership modules besides:
  // cold, its first child builds that closure itself, past the rail.
  readers: ["native_cat", "native_tools", "native_utf8", "heather", "native", "native_binary_search",
    "native_branches", "native_dropin", "native_lift_obj", "native_linked", "native_own_rule", "native_owned", "native_program", "native_recursion", "native_sort"],
  built: ["lib/native", "lib/_tests/native", "lib/lang/lexer", "lib/lang/ownership"],
  store: "cli-check-images",
}]]);
const PROBE_SECONDS = 10;

// Schedule order: prerequisites first, exclusive targets last, the rest
// slowest-first by the latest history; each target gets `after`, the
// prerequisites in this run it waits for.
export function orderTargets(targets, history = new Map()) {
  const present = new Set(targets.map((t) => t.name));
  const waits = new Map();
  for (const [before, { readers }] of PREREQUISITES) {
    if (!present.has(before)) continue;
    for (const reader of readers) waits.set(reader, [...(waits.get(reader) ?? []), before]);
  }
  const ordered = targets.map((t) => ({ ...t, after: waits.get(t.name) ?? [] }));
  const rank = (t) => (t.exclusive ? 2 : PREREQUISITES.has(t.name) ? 0 : 1);
  ordered.sort((a, b) => rank(a) - rank(b)
    || (history.get(b.label) ?? 0) - (history.get(a.label) ?? 0) || a.label.localeCompare(b.label));
  return ordered;
}

// The `heather` binary the test targets run (`CARGO_BIN_EXE_heather`): the
// manifest's non-test artifact of the bin target, or null.
export function binaryOf(text, name) {
  for (const line of text.split("\n")) {
    let msg;
    try { msg = JSON.parse(line); } catch { continue; }
    if (msg.reason === "compiler-artifact" && msg.executable && !msg.profile?.test
      && msg.target?.name === name && msg.target.kind.includes("bin")) return msg.executable;
  }
  return null;
}

// The probe's command: the modules of `built`'s loads that `store` has no
// image of, under the lane's image policy (the gate's and `write-elf`'s).
// `store` names a store beneath target/, or beneath $HEATHER_CACHE_DIR when it
// is set, as the gate's own path does (heather_cache::store_root).
export function probeArgs({ built, store }, env = process.env) {
  const stale = env.HEATHER_SEMANTIC_IMAGES === "accept-stale" ? ["--accept-stale-images"] : [];
  return ["check", "--cache-dir", storePath(store, env), ...stale, "--unbuilt", ...built];
}

export function storePath(store, env = process.env) {
  return `${env.HEATHER_CACHE_DIR || "target"}/${store}`;
}

// Resolves to true when the probe found nothing unbuilt (exit 0); a refusal,
// a crash or a missing binary is not ready.
function probe(heather, prerequisite) {
  return new Promise((resolve) => {
    execFile(heather, probeArgs(prerequisite), { cwd: process.cwd(), maxBuffer: 1024 * 1024, timeout: 120_000,
      env: { ...process.env, HEATHER_KERNEL_WORKERS: "1" } }, (error) => resolve(!error));
  });
}

// A family binary (`family_*`, crates/elab/Cargo.toml) links several test
// files into one executable to save the links, not to share a process: it
// runs as one shard per member file, and a shard is scheduled, railed,
// timed and labelled exactly as that file's own binary was
// (docs/infrastructure/elab-test-families-design.md §D3). The member is the test name's
// first `::` segment, because the family mounts each file as a module named
// after its stem, next to the family's own directory.
//
// `listing` is the binary's `--list --format terse` output under the lane's
// own `--skip`s, so a member whose every test is skipped yields no shard (its
// binary used to run and report 0 passed). The shard then selects its tests
// by `--exact` name: a `member::` substring filter would also catch another
// member's nested module of the same name. Under `--exact` libtest matches
// `--skip` exactly too, which is why the skips are applied at listing time.
export function familyShards(artifact, listing) {
  const groups = new Map();
  for (const line of listing.split("\n")) {
    const m = /^(\S+): test$/.exec(line);
    if (!m) continue;
    const cut = m[1].indexOf("::");
    if (cut < 0) throw new Error(`${artifact.label}: test \`${m[1]}\` is not in a member module`);
    const member = m[1].slice(0, cut);
    if (!groups.has(member)) groups.set(member, []);
    groups.get(member).push(m[1]);
  }
  const dir = dirname(dirname(artifact.label));
  return [...groups].map(([member, names]) => ({
    executable: artifact.executable,
    name: member,
    label: `${dir}/${member}.rs`,
    exclusive: EXCLUSIVE_TARGETS.has(member),
    family: artifact.name,
    args: ["--exact", ...names],
  }));
}

export function isFamily(artifact) {
  return artifact.name.startsWith("family_");
}

// libtest options that decide which tests exist for a listing: the lane's
// skips. Everything else (`--format`, thread counts) is for the run.
export function listingArgs(libtestArgs) {
  const out = [];
  for (let i = 0; i < libtestArgs.length; i++) {
    if (libtestArgs[i] === "--skip" && i + 1 < libtestArgs.length) out.push("--skip", libtestArgs[++i]);
  }
  return out;
}

// `members` (the pr lane's selection, scripts/affected-targets.mjs) maps a
// family to the members it chose to skip. A shard it does not name runs:
// the selector only skips what it knows the inputs of.
function expandFamilies(artifacts, libtestArgs, members = new Map()) {
  return artifacts.flatMap((artifact) => {
    if (!isFamily(artifact)) return [artifact];
    const listing = execFileSync(artifact.executable, ["--list", "--format", "terse", ...listingArgs(libtestArgs)],
      { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
    return selectShards(familyShards(artifact, listing), members.get(artifact.name));
  });
}

export function selectShards(shards, skip) {
  return skip ? shards.filter((shard) => !skip.has(shard.name)) : shards;
}

// `family\tmember\trun|skip` lines, kept as each family's skipped members.
export function parseMembers(text) {
  const members = new Map();
  for (const line of text.split("\n")) {
    const [family, member, verdict] = line.split("\t");
    if (!family || !member || verdict !== "skip") continue;
    if (!members.has(family)) members.set(family, new Set());
    members.get(family).add(member);
  }
  return members;
}

// The doc-test phase's command: every package (`*`), the listed ones, or
// none (null) when the pr lane's selection left out every package.
export function docTestArgs(packages, libtestArgs) {
  const tail = ["--doc", "--", ...libtestArgs];
  if (packages === null || packages.includes("*")) return ["test", "--workspace", "--exclude", "heather-elab-unit", ...tail];
  const named = packages.filter((p) => p !== "heather-elab-unit");
  return named.length ? ["test", ...named.flatMap((p) => ["-p", p]), ...tail] : null;
}

// A shard's per-test rows keep the names its file's own binary reported, so
// test-times history stays continuous across the merge.
export function shardTestName(target, name) {
  return target.family && name.startsWith(`${target.name}::`) ? name.slice(target.name.length + 2) : name;
}

export function parseResults(text) {
  const total = { passed: 0, failed: 0, ignored: 0, duration: 0, resultLines: 0 };
  const re = /^test result: \w+\. (\d+) passed; (\d+) failed; (\d+) ignored;.*finished in ([0-9.]+)s$/gm;
  for (const match of text.matchAll(re)) {
    total.passed += Number(match[1]);
    total.failed += Number(match[2]);
    total.ignored += Number(match[3]);
    total.duration += Number(match[4]);
    total.resultLines++;
  }
  return total;
}

// Per-test seconds inside each binary. A target's one number says which
// binary is slow, not which test, and the suite's time hides in there: a
// slow test, a shared prefix replay the first test pays, a binary of a
// thousand cheap tests. libtest reports a time per test only through
// `--report-time`, which is unstable and prints only in the pretty format,
// so the runner asks for exactly that (`RUSTC_BOOTSTRAP=1` in the *test
// binary's* environment enables libtest's own option parsing; nothing is
// compiled differently) and turns the output back into terse's shape:
// passing and ignored lines are dropped, failures kept. HEATHER_TEST_TIMES=0
// runs the binaries plain terse, as before.
export const TEST_TIMES = process.env.HEATHER_TEST_TIMES !== "0";
// HEATHER_SUITE_DECLS=1 goes one level further down: every test thread writes
// its declaration rows (the `--timings` table) to target/suite-decls-<lane>/
// through HEATHER_TIMINGS_DIR (crates/elab/src/stats.rs), and the directory
// is stamped with the run it belongs to. Off by default — collection costs a
// little per declaration and a few thousand files — and read by
// `scripts/perf snapshot`.
export const SUITE_DECLS = process.env.HEATHER_SUITE_DECLS === "1";
export function timedLibtestArgs(args) {
  const out = [...args];
  const i = out.indexOf("--format");
  if (i >= 0 && out[i + 1] === "terse") out.splice(i, 2, "--format", "pretty", "-Z", "unstable-options", "--report-time");
  return out;
}
export function parseTestTimes(text) {
  const tests = [];
  const kept = [];
  const re = /^test (\S+) \.\.\. (ok|FAILED|ignored)(?:, [^<]*)?(?: <([0-9.]+)s>)?$/;
  for (const line of text.split("\n")) {
    const m = re.exec(line);
    if (!m) { kept.push(line); continue; }
    tests.push([m[1], m[3] === undefined ? null : Number(m[3]), m[2]]);
    if (m[2] === "FAILED") kept.push(line);
  }
  return { tests, output: kept.join("\n") };
}

// The wrapper's CPU line: seconds of user+sys the child and its threads
// spent, or null when the wrapper never got to print it. The line is removed
// from the returned output so libtest's own text stays as it was.
export function parseCpu(text) {
  const re = new RegExp(`^${CPU_MARKER} user=([0-9.]+) sys=([0-9.]+)\\n?`, "m");
  const match = re.exec(text);
  if (!match) return { cpu: null, output: text };
  return { cpu: Number(match[1]) + Number(match[2]), output: text.replace(re, "") };
}

export function parseSimHost(env = process.env) {
  const parsePos = (raw) => {
    if (raw === undefined || raw === "") return null;
    const n = Number(raw);
    return Number.isFinite(n) && n > 0 ? n : null;
  };
  const cpusRaw = parsePos(env.HEATHER_SIM_CPUS);
  const cpus = cpusRaw !== null ? Math.max(1, Math.floor(cpusRaw)) : null;
  const availMib = parsePos(env.HEATHER_SIM_AVAIL_MIB);
  const availGib = parsePos(env.HEATHER_SIM_AVAIL_GIB);
  const availKib = availMib !== null
    ? Math.floor(availMib * 1024)
    : availGib !== null
      ? Math.floor(availGib * 1024 * 1024)
      : null;
  return { cpus, availKib, active: cpus !== null || availKib !== null };
}

export function availableMemoryKib(meminfo, cgroupMax = "", cgroupCurrent = "", simAvailKib = null) {
  const available = /MemAvailable:\s+(\d+)\s+kB/.exec(meminfo);
  let availableKib = available ? Number(available[1]) : null;
  const groupMaxBytes = /^\d+$/.test(cgroupMax.trim()) ? Number(cgroupMax.trim()) : null;
  const groupCurrentBytes = /^\d+$/.test(cgroupCurrent.trim()) ? Number(cgroupCurrent.trim()) : null;
  if (groupMaxBytes !== null) {
    if (groupCurrentBytes !== null) {
      const groupAvailableKib = Math.max(0, Math.floor((groupMaxBytes - groupCurrentBytes) / 1024));
      availableKib = availableKib === null ? groupAvailableKib : Math.min(availableKib, groupAvailableKib);
    }
  }
  if (simAvailKib !== null) {
    availableKib = availableKib === null ? simAvailKib : Math.min(availableKib, simAvailKib);
  }
  return availableKib;
}

export function jobBounds(
  requested,
  meminfo,
  cores,
  cgroupMax = "",
  cgroupCurrent = "",
  extraReserveKib = 0,
  budgetKib = BUDGET_KIB,
  simAvailKib = null,
) {
  const availableKib = availableMemoryKib(meminfo, cgroupMax, cgroupCurrent, simAvailKib);
  const reserveKib = RESERVE_KIB + extraReserveKib;
  const memoryJobs = availableKib !== null
    ? Math.max(1, Math.floor((availableKib - reserveKib) / budgetKib))
    : 1;
  // On SMT machines (>=8 logical CPUs), planning against physical-core count
  // (`cores / 2`, e.g. 8 on an 8-core/16-thread CPU) avoids L3 cache and SMT
  // thrashing from 2-thread libtest binaries + daemon workers; below 8 CPUs,
  // three children per four CPUs keeps smaller boxes busy (2->1, 4->3, 6->4).
  const cpuJobs = Math.max(1, cores >= 8 ? Math.floor(cores / 2) : Math.floor(cores * 3 / 4));
  const requestedJobs = requested === "auto" ? cpuJobs : Number(requested);
  if (!Number.isInteger(requestedJobs) || requestedJobs < 1) {
    throw new Error("--jobs must be `auto` or a positive integer");
  }
  return {
    jobs: Math.max(1, Math.min(requestedJobs, memoryJobs, cpuJobs)),
    requestedJobs,
    memoryJobs,
    cpuJobs,
    reserveKib,
    automatic: requested === "auto",
  };
}

export function targetIncomplete(run) {
  return Boolean(run.signal) || run.code === null || run.result.resultLines !== 1;
}

export function targetOutcome(run) {
  if (run.signal) return `TERMINATED (signal=${run.signal})`;
  if (targetIncomplete(run)) return `INCOMPLETE (exit=${run.code ?? "none"}, result-lines=${run.result.resultLines})`;
  if (run.code !== 0 || run.result.failed) return `FAIL (exit=${run.code}, ${run.result.failed} failed)`;
  return `PASS (${run.result.passed} passed, ${run.result.ignored} ignored)`;
}

// One write per completion keeps concurrent targets' messages together. The
// excerpt is bounded even when a panic prints a huge term; the buffered logs
// still follow in label order when all scheduled targets have finished.
export function completionMessage(run, completed, total) {
  const cpu = run.cpu === null ? "" : `, ${run.cpu.toFixed(1)} CPU-s`;
  const lines = [`[done  ${completed}/${total}] ${run.target.label}: ${targetOutcome(run)} (${run.wall.toFixed(2)}s${cpu})`];
  if (targetIncomplete(run) || run.code !== 0 || run.result.failed) {
    const output = run.output.split("\n").filter((line) => line.trim());
    const start = output.findIndex((line) => /^(failures:|thread .*panicked|test .*\.\.\. FAILED|error[:\[])/.test(line));
    const excerpt = start < 0 ? output.slice(-8) : output.slice(start, start + 8);
    for (const line of excerpt) lines.push(`  | ${line.length > 160 ? line.slice(0, 159) + "…" : line}`);
    if (output.length > excerpt.length || excerpt.some((line) => line.length > 160)) {
      lines.push("  | … buffered log follows after targets finish");
    }
  }
  if (run.truncated) lines.push(`  | output truncated after ${OUTPUT_LIMIT} bytes`);
  for (const p of processesNearRail(run).slice(0, 3)) {
    lines.push(`  | process at ${Math.round(100 * p.cpu / p.rail)}% of its ${p.rail} s CPU rail: ${p.cpu.toFixed(1)} CPU-s, ${p.command}`);
  }
  return lines.join("\n") + "\n";
}

// Kernel-gate width for a suite child. The default is eight
// (`HEATHER_KERNEL_WORKERS`, crates/elab/src/pool.rs), which is right for one
// interactive `heather check` on an idle box and wrong underneath a scheduler
// that is already running children in parallel: the job bound below budgets
// TWO CPUs per child ("libtest gets two threads"), and that arithmetic is only
// true if each test thread is itself serial. At the default width a child is
// 2 x 8 = 16 runnable threads, so a 7-way bound oversubscribes a 16-core box
// about 7x — and the CPU rail counts every one of those threads.
//
// Measured on `heather-cli (crates/cli/src/main.rs)`, the target this was
// found on (2026-09-17, 16 cores, idle box, the runner's own invocation):
//
//     test threads x workers     wall      CPU (user+sys)
//     2 x 8 (the default)        43.7 s    274.5 s
//     1 x 8                      54.5 s    191.5 s
//     2 x 1                      65.4 s    123.0 s
//     1 x 1                     110.0 s    109.4 s
//
// The work is ~109 CPU-s; the other 165 s at the default width is contention.
// That inflation, not the tests, is what took the target past `ulimit -t 300`
// and made a full run unable to go green at all
// (issues/native-summary-test-cpu-margin.md).
//
// Width one puts the parallelism where it is bounded — at the runner, which
// counts it — instead of multiplying it underneath. No coverage moves: every
// pool test names its own width (`with_workers`, crates/elab/tests/kernel_pool.rs)
// and the CLI's width tests spawn subprocesses with the variable removed or
// set, deliberately (crates/cli/tests/kernel_workers.rs). An explicitly set
// `HEATHER_KERNEL_WORKERS` still wins, so isolating one item at a chosen width
// works as documented.
const KERNEL_WORKERS = process.env.HEATHER_KERNEL_WORKERS ?? "1";

// The wrapper stays the child's parent instead of exec'ing it so that bash's
// `time` can report the child's CPU (user+sys, every thread — the quantity
// `ulimit -t` kills on; wall is not proportional to it for a multi-threaded
// child). The line is parsed out of the output by `parseCpu`. A child that
// died of a signal is re-raised on the wrapper, so the runner still sees
// `signal=SIGKILL` for a rail kill exactly as it did with `exec`.
export const CPU_MARKER = "heather-test-target-cpu";
export function limitedCommand(command, args, env = {}, rail = CPU_RAIL_SECONDS) {
  return spawn("bash", ["--noprofile", "--norc", "-c",
    `ulimit -v ${LIMIT_KIB}; ulimit -t ${rail}; ` +
    `TIMEFORMAT='${CPU_MARKER} user=%U sys=%S'; time \"$@\"; s=$?; ` +
    `if (( s > 128 )); then kill -$((s - 128)) $$; fi; exit $s`,
    "heather-test-target", command, ...args], {
    cwd: process.cwd(),
    env: {
      ...process.env,
      RUST_MIN_STACK: "8388608",
      RUST_TEST_THREADS: "2",
      HEATHER_KERNEL_WORKERS: KERNEL_WORKERS,
      ...env,
    },
    stdio: ["ignore", "pipe", "pipe"],
    detached: true,
  });
}

// Per-process CPU (issues/test-cpu-rail-child-accounting.md). `ulimit -t`
// is a rail on each process: every `heather` a test spawns inherits its own
// copy, so a target's CPU (the wrapper's `time`, summed over its children)
// says nothing about how close one child came to being killed. native_tools
// reports thousands of CPU-s as a target and is never killed as one, while
// one `write-elf` child per test sits at its own rail; the 2026-11-03,
// 2026-11-04 and 2026-11-06 master reds were each such a child, unreported
// until it died. So the runner samples /proc: every process below a target's
// wrapper, its own user+sys (all its threads, not its children: what its
// rail counts), keeping each one's last reading. Sampled, so a process that
// lives under one interval can be missed and the last interval before an
// exit is not counted; the processes this is for live for minutes. Linux
// only: elsewhere nothing is sampled and nothing is reported.
export const PROCESS_WARN_FRACTION = 0.6;
const PROCESS_SAMPLE_MS = 2000;

// One /proc/<pid>/stat line: the parent, the start time (a pid is reused,
// pid and start are not), and user+sys in clock ticks. The command name sits
// in parentheses and may hold spaces or parentheses itself, so the fields
// are read after the last `)`.
export function parseProcStat(text) {
  const close = text.lastIndexOf(")");
  if (close < 0) return null;
  const fields = text.slice(close + 2).trim().split(/\s+/);
  // After the name: state(3) ppid(4) … utime(14) stime(15) … starttime(22) vsize(23) rss(24).
  if (fields.length < 20) return null;
  const rssPages = fields.length > 21 ? Number(fields[21]) || 0 : 0;
  return { ppid: Number(fields[1]), ticks: Number(fields[11]) + Number(fields[12]), start: fields[19], rssPages };
}

function pageSizeKib() {
  try {
    const bytes = Number(execFileSync("getconf", ["PAGESIZE"], { encoding: "utf8" }).trim());
    return bytes > 0 ? Math.max(1, Math.round(bytes / 1024)) : 4;
  } catch {
    return 4;
  }
}

// A process's command, short: its program's file name and its first
// arguments, so `heather compile-x86 examples/x86-native/branches.hthr
// nested_true` reads as that.
export function shortCommand(argv, limit = 120) {
  if (!argv.length) return "?";
  const text = [basename(argv[0]), ...argv.slice(1, 5)].join(" ");
  return text.length > limit ? text.slice(0, limit - 1) + "…" : text;
}

function clockTicks() {
  try { return Number(execFileSync("getconf", ["CLK_TCK"], { encoding: "utf8" }).trim()) || 100; } catch { return 100; }
}

export class ProcessSampler {
  constructor({ proc = "/proc", intervalMs = PROCESS_SAMPLE_MS, cgroupMax = "", cgroupCurrentFn = null, simAvailKib = null } = {}) {
    this.proc = proc;
    this.intervalMs = intervalMs;
    this.enabled = process.platform === "linux";
    this.ticks = this.enabled ? clockTicks() : 100;
    this.pageKib = this.enabled ? pageSizeKib() : 4;
    this.cgroupMax = cgroupMax;
    this.cgroupCurrentFn = cgroupCurrentFn;
    this.simAvailKib = simAvailKib;
    this.roots = new Map(); // root pid -> { seen: Map(key -> { pid, command, cpu, peakRssKib, root }), peakRssKib }
    this.lastTotalRssKib = 0;
    this.peakTotalRssKib = 0;
    this.minAvailKib = null;
    this.timer = null;
  }

  watch(pid) {
    if (!this.enabled || !pid) return;
    this.roots.set(pid, { seen: new Map(), peakRssKib: 0 });
    if (!this.timer) {
      this.timer = setInterval(() => this.sample(), this.intervalMs);
      this.timer.unref();
    }
    this.sample();
  }

  // Stop watching `pid` and return `{ processes, peakRssKib }`.
  stopWithStats(pid) {
    const state = this.roots.get(pid);
    this.roots.delete(pid);
    if (!this.roots.size && this.timer) { clearInterval(this.timer); this.timer = null; }
    if (!state) return { processes: [], peakRssKib: 0 };
    return {
      processes: [...state.seen.values()].sort((a, b) => b.cpu - a.cpu),
      peakRssKib: state.peakRssKib,
    };
  }

  // The processes seen below `pid` (and `pid` itself), busiest first, each
  // `{ command, cpu, peakRssKib }` in seconds/KiB; the root is marked `root: true`.
  stop(pid) {
    return this.stopWithStats(pid).processes;
  }

  sample() {
    if (!this.roots.size) return;
    const stats = new Map();
    let entries;
    try { entries = readdirSync(this.proc); } catch { return; }
    for (const entry of entries) {
      if (!/^\d+$/.test(entry)) continue;
      let stat;
      try { stat = parseProcStat(readFileSync(`${this.proc}/${entry}/stat`, "utf8")); } catch { continue; }
      if (stat) stats.set(Number(entry), stat);
    }
    const children = new Map();
    // PID 1 can have thousands of unreaped children on a shared host.
    // Copying its whole list for every child makes each sample quadratic.
    for (const [pid, { ppid }] of stats) {
      const siblings = children.get(ppid);
      if (siblings) siblings.push(pid);
      else children.set(ppid, [pid]);
    }
    let totalRssKib = 0;
    for (const [root, state] of this.roots) {
      const queue = [root];
      let rootRssKib = 0;
      while (queue.length) {
        const pid = queue.pop();
        const stat = stats.get(pid);
        if (!stat) continue;
        queue.push(...(children.get(pid) ?? []));
        const rssKib = (stat.rssPages || 0) * this.pageKib;
        rootRssKib += rssKib;
        const key = `${pid}:${stat.start}`;
        let entry = state.seen.get(key);
        if (!entry) {
          let argv = [];
          try { argv = readFileSync(`${this.proc}/${pid}/cmdline`, "utf8").split("\0").filter(Boolean); } catch {}
          entry = { pid, command: shortCommand(argv), cpu: 0, peakRssKib: 0, root: pid === root };
          state.seen.set(key, entry);
        }
        entry.cpu = Math.max(entry.cpu, stat.ticks / this.ticks);
        entry.peakRssKib = Math.max(entry.peakRssKib, rssKib);
      }
      state.peakRssKib = Math.max(state.peakRssKib, rootRssKib);
      totalRssKib += rootRssKib;
    }
    this.lastTotalRssKib = totalRssKib;
    this.peakTotalRssKib = Math.max(this.peakTotalRssKib, totalRssKib);
    try {
      const meminfo = readFileSync(`${this.proc}/meminfo`, "utf8");
      const cgCur = this.cgroupCurrentFn ? this.cgroupCurrentFn() : "";
      const realAvail = availableMemoryKib(meminfo, this.cgroupMax, cgCur);
      const simAvail = this.simAvailKib !== null ? Math.max(0, this.simAvailKib - totalRssKib) : null;
      const avail = realAvail !== null && simAvail !== null
        ? Math.min(realAvail, simAvail)
        : (simAvail ?? realAvail);
      if (avail !== null) {
        this.minAvailKib = this.minAvailKib === null ? avail : Math.min(this.minAvailKib, avail);
      }
    } catch {}
  }
}

// The processes of a run past `fraction` of the rail each one had.
export function processesNearRail(run, fraction = PROCESS_WARN_FRACTION) {
  const rail = cpuRail(run.target.name);
  return (run.processes ?? []).filter((p) => p.cpu >= fraction * rail).map((p) => ({ ...p, rail }));
}

export function collect(child) {
  return new Promise((resolve) => {
    let output = "";
    let truncated = false;
    const append = (chunk) => {
      const text = chunk.toString();
      if (output.length < OUTPUT_LIMIT) {
        const room = OUTPUT_LIMIT - output.length;
        output += text.slice(0, room);
        if (text.length > room) truncated = true;
      }
      else truncated = true;
    };
    child.stdout.on("data", append);
    child.stderr.on("data", append);
    child.on("error", (error) => resolve({ code: null, signal: null, output: `${output}\n${error}\n`, truncated }));
    child.on("close", (code, signal) => resolve({ code, signal, output, truncated }));
  });
}

// The file is an append-only history: one row per (run, target), oldest run
// first (`docs/infrastructure/instrumentation-design.md` §5). Scheduling wants the *latest*
// row per target, which is what a forward pass leaves in the map. Rows written
// before the `run` column existed have two fields and still read.
function loadHistory(path) {
  const timings = new Map();
  try {
    for (const line of readFileSync(path, "utf8").split("\n")) {
      const fields = line.split("\t");
      const [seconds, label] = fields.length >= 3 ? fields.slice(1, 3) : fields;
      if (label) timings.set(label, Number(seconds));
    }
  } catch {}
  return timings;
}

// Latest recorded peak RSS (MiB) per target label from column 5 of
// `test-target-timings-<lane>.tsv`. Older 2..4-column rows simply leave the
// map without an entry.
export function loadTargetRssHistory(path) {
  const rss = new Map();
  try {
    for (const line of readFileSync(path, "utf8").split("\n")) {
      const fields = line.split("\t");
      if (fields.length >= 5 && fields[2] && fields[4]) {
        const mib = Number(fields[4]);
        if (Number.isFinite(mib) && mib > 0) rss.set(fields[2], mib);
      }
    }
  } catch {}
  return rss;
}

// Slot weight for RSS-calibrated scheduling: normal targets (<512 MiB) take
// 1 slot; memory-heavier targets reserve 2..3 slots so concurrent spawns don't
// stack multiple heavy binaries at once, while capping at `jobs - 1` (when
// `jobs >= 2`) so a single heavy target never starves lightweight targets on
// small hosts. Daemon-backed CLI targets are thin socket clients (the daemon's
// working set is budgeted under its own reserve), so they stay weight 1 unless
// a target runs a genuinely heavy local process (>=1200 MiB) on a >=4-job host.
export function targetSlotWeight(peakRssMib, jobs, usesDaemon = false) {
  if (!Number.isFinite(peakRssMib) || peakRssMib < 512) return 1;
  if (usesDaemon) {
    return peakRssMib >= 1200 && jobs >= 4 ? 2 : 1;
  }
  const maxForHost = jobs >= 2 ? jobs - 1 : 1;
  const raw = Math.min(3, Math.max(2, Math.ceil(peakRssMib / 512)));
  return Math.min(maxForHost, raw);
}

// Cap the history so an append-only file cannot grow without bound; keeping
// the tail keeps the latest run per target, which is all scheduling reads.
function trimHistory(path, keepLines, preserveHeader = false) {
  try {
    const lines = readFileSync(path, "utf8").split("\n").filter((line) => line.length);
    if (lines.length > keepLines) {
      if (preserveHeader && lines.length > 1) {
        const header = lines[0];
        const tail = lines.slice(lines.length - (keepLines - 1));
        writeFileSync(path, `${header}\n${tail.join("\n")}\n`);
      } else {
        writeFileSync(path, lines.slice(lines.length - keepLines).join("\n") + "\n");
      }
    }
  } catch {}
}

export function loadLastRunSummary(historyPath, lane) {
  try {
    const lines = readFileSync(historyPath, "utf8").split("\n").filter(Boolean);
    if (lines.length < 2) return null;
    const cols = lines[0].split("\t");
    const idx = (name) => cols.indexOf(name);
    const num = (cells, name) => {
      const i = idx(name);
      if (i < 0 || !cells[i]) return null;
      const v = Number(cells[i]);
      return Number.isFinite(v) ? v : null;
    };
    for (let i = lines.length - 1; i >= 1; i--) {
      const cells = lines[i].split("\t");
      const rowLane = cells[idx("lane")] ?? "";
      const failed = num(cells, "failed");
      const outcome = cells[idx("outcome")];
      if (rowLane !== lane || failed !== 0 || (outcome ? outcome !== "pass" : !num(cells, "passed"))) continue;
      return {
        run: cells[idx("run")] ?? "",
        gitSha: cells[idx("git_sha")] ?? "",
        lane: rowLane,
        wallSec: num(cells, "wall_s"),
        targetSumSec: num(cells, "target_sum_s"),
        cpuSec: num(cells, "cpu_s"),
        daemonCpuSec: num(cells, "daemon_cpu_s"),
        peakRssMib: num(cells, "peak_rss_mib"),
        daemonPeakRssMib: num(cells, "daemon_peak_rss_mib"),
        minAvailMib: num(cells, "min_avail_mib"),
      };
    }
  } catch {}
  return null;
}

export function formatRunDelta(current, previous) {
  if (!previous) return null;
  const fmtDelta = (cur, prev, unit, scale = 1, digits = 1) => {
    if (cur === null || cur === undefined || prev === null || prev === undefined) return null;
    const diff = (cur - prev) / scale;
    const sign = diff > 0 ? "+" : "";
    const pct = prev > 0 ? ` (${diff > 0 ? "+" : ""}${Math.round(((cur - prev) / prev) * 100)}%)` : "";
    return `${sign}${diff.toFixed(digits)}${unit}${pct}`;
  };
  const parts = [];
  const wall = fmtDelta(current.wallSec, previous.wallSec, "s");
  if (wall) parts.push(`wall ${wall}`);
  const curCpu = (current.cpuSec ?? 0) + (current.daemonCpuSec ?? 0);
  const prevCpu = (previous.cpuSec ?? 0) + (previous.daemonCpuSec ?? 0);
  if (current.cpuSec !== null && previous.cpuSec !== null) {
    const cpu = fmtDelta(curCpu, prevCpu, "s");
    if (cpu) parts.push(`cpu ${cpu}`);
  }
  const rss = fmtDelta(current.peakRssMib, previous.peakRssMib, " GiB", 1024, 2);
  if (rss) {
    const daemon = fmtDelta(current.daemonPeakRssMib, previous.daemonPeakRssMib, " GiB", 1024, 2);
    parts.push(`peak RSS ${rss}${daemon ? ` (daemon ${daemon})` : ""}`);
  }
  if (!parts.length) return null;
  const tag = previous.gitSha ? `${previous.lane} (${previous.gitSha})` : previous.lane;
  return `vs prev ${tag}: ${parts.join(", ")}`;
}

// memory.current charges file cache against the cgroup limit. A warm
// library can otherwise disable the daemon solely by reading its images.
// Count only clean, inactive file pages as reclaimable. Keep the original
// charge when the kernel does not expose the breakdown.
export function cgroupWorkingSet(current, stat) {
  const field = (key) => Number(new RegExp(`^${key} (\\d+)$`, "m").exec(stat)?.[1]);
  const clean = field("inactive_file") - field("file_dirty") - field("file_writeback");
  if (!/^\d+$/.test(current.trim()) || !(clean > 0 && clean <= Number(current))) return current;
  return String(Number(current) - clean);
}

function readOwnCgroupValue(name) {
  try {
    const entry = readFileSync("/proc/self/cgroup", "utf8")
      .split("\n").find((line) => line.startsWith("0::"));
    const path = entry?.slice(3);
    if (!path?.startsWith("/")) return "";
    const value = readFileSync(`/sys/fs/cgroup${path}/${name}`, "utf8");
    if (name === "memory.current") {
      try { return cgroupWorkingSet(value, readFileSync(`/sys/fs/cgroup${path}/memory.stat`, "utf8")); } catch {}
    }
    return value;
  } catch {
    return "";
  }
}

// `ready(prerequisite)` resolves to whether its readers may start before it
// finishes (`probe` over the manifest's `heather`; none, they never do),
// asked every `probeSeconds`.
export async function runTargets(
  targets,
  jobs,
  libtestArgs,
  keepGoing,
  extraEnv = {},
  ready = null,
  probeSeconds = PROBE_SECONDS,
  sampler = new ProcessSampler(),
  canSpawnMore = null,
  maxDaemonTargets = Infinity,
  suiteTimeoutSec = null,
  cancellation = new AbortController(),
) {
  const pending = [...targets];
  const completed = [];
  const finished = new Set();
  // Prerequisites whose readers were released before they finished.
  const released = new Set();
  const probing = new Set();
  const timers = new Set();
  const running = new Map();
  let backpressureTimer = null;
  let backpressureLogged = false;
  let suiteTimer = null;
  const { signal } = cancellation;
  let active = 0;
  let activeSlots = 0;
  let activeDaemon = 0;
  let activePrereqDaemon = 0;
  let failed = false;
  return new Promise((resolve) => {
    const killSubtree = (cmd, sig) => {
      if (cmd.pid) {
        try { process.kill(-cmd.pid, sig); return; } catch {}
      }
      try { cmd.kill(sig); } catch {}
    };
    // Target wrappers run in detached groups. A sentinel interrupted while
    // waiting for the runner cannot reach those groups with its own killpg.
    const stopDetachedTargets = () => {
      for (const cmd of running.keys()) killSubtree(cmd, "SIGKILL");
    };
    process.once("exit", stopDetachedTargets);
    // Losing the shared daemon already makes the run incomplete. Continuing
    // would queue every reader behind the fallback lock, even with --keep-going.
    const onAbort = () => {
      const reason = signal.reason;
      const activeLabels = [...running.values()];
      process.stdout.write(
        `[${reason}; ${completed.length}/${targets.length} done, ${pending.length} unstarted, ` +
        `killing ${activeLabels.length} active: ${activeLabels.join(", ")}]\n`
      );
      stopDetachedTargets();
    };
    if (signal.aborted) onAbort();
    else signal.addEventListener("abort", onAbort, { once: true });
    if (Number.isFinite(suiteTimeoutSec) && suiteTimeoutSec > 0) {
      suiteTimer = setTimeout(() => {
        cancellation.abort(`suite timeout: exceeded ${suiteTimeoutSec}s wall-clock ceiling`);
      }, suiteTimeoutSec * 1000);
      suiteTimer.unref();
    }
    // Ask again in `probeSeconds` while `name` runs and a reader still waits.
    const watch = (name) => {
      if (!ready || probing.has(name) || !PREREQUISITES.get(name)?.built) return;
      probing.add(name);
      const ask = async () => {
        const waiting = () => !signal.aborted && !finished.has(name) && !released.has(name)
          && pending.some((t) => (t.after ?? []).includes(name));
        if (!waiting()) return;
        if (await ready(name) && waiting()) {
          released.add(name);
          const readers = pending.filter((t) => (t.after ?? []).includes(name)).map((t) => t.name);
          process.stdout.write(`[ready] ${name}: ${PREREQUISITES.get(name).built.join(", ")} built; ${readers.join(", ")} may start\n`);
          pump();
          return;
        }
        const timer = setTimeout(() => { timers.delete(timer); ask(); }, probeSeconds * 1000);
        timers.add(timer);
      };
      ask();
    };
    const pump = () => {
      if ((signal.aborted || !pending.length || (failed && !keepGoing)) && active === 0) {
        for (const timer of timers) clearTimeout(timer);
        if (backpressureTimer) { clearTimeout(backpressureTimer); backpressureTimer = null; }
        if (suiteTimer) { clearTimeout(suiteTimer); suiteTimer = null; }
        signal.removeEventListener("abort", onAbort);
        process.off("exit", stopDetachedTargets);
        return resolve(completed);
      }
      while (!signal.aborted && activeSlots < jobs && pending.length && !(failed && !keepGoing)) {
        // Dynamic memory backpressure: when at least one target is already
        // running, pause launching more parallel targets while host RAM is low.
        if (active >= 1 && canSpawnMore) {
          const check = canSpawnMore(active);
          if (check && !check.ok) {
            if (!backpressureLogged) {
              backpressureLogged = true;
              process.stdout.write(`[memory backpressure: ${check.reason}; holding at ${active} active target${active === 1 ? "" : "s"}]\n`);
            }
            if (!backpressureTimer) {
              backpressureTimer = setTimeout(() => { backpressureTimer = null; pump(); }, 1000);
              backpressureTimer.unref();
            }
            break;
          }
          backpressureLogged = false;
        }
        // The first ready target whose RSS slot weight fits in the remaining
        // budget (and doesn't exceed concurrent daemon-client concurrency so
        // local-CPU targets fill the remaining slots instead of piling up on
        // the daemon); when idle (`active === 0`), allow the first ready
        // target regardless of weight so nothing can starve.
        const freeSlots = jobs - activeSlots;
        const canRun = (t) =>
          (t.after ?? []).every((name) => finished.has(name) || released.has(name))
          && (active === 0 || ((t.weight ?? 1) <= freeSlots && (!t.usesDaemon || activeDaemon < maxDaemonTargets)));
        // While a daemon-backed prerequisite (like `library.rs`) is warming
        // HotCache and checking lib/, prefer non-daemon local-CPU targets in
        // sibling slots so the prerequisite can release its readers sooner.
        // Once readers are released, avoid filling the last slot with
        // another client waiting on the same worker when local work fits.
        const onlyClients = active > 0 && active === activeDaemon;
        let index = activePrereqDaemon > 0 || (onlyClients && freeSlots === 1)
          ? pending.findIndex((t) => !t.usesDaemon && !t.exclusive && canRun(t))
          : -1;
        if (index < 0) index = pending.findIndex(canRun);
        if (index < 0 && active === 0) index = 0;
        if (index < 0) break;
        if (pending[index].exclusive && active > 0) break;
        const [target] = pending.splice(index, 1);
        const weight = target.weight ?? 1;
        const isPrereqDaemon = Boolean(target.usesDaemon && PREREQUISITES.has(target.name));
        active++;
        activeSlots += weight;
        if (target.usesDaemon) activeDaemon++;
        if (isPrereqDaemon) activePrereqDaemon++;
        if (PREREQUISITES.has(target.name)) watch(target.name);
        process.stdout.write(`[start ${completed.length + active}/${targets.length}] ${target.label}${target.exclusive ? " (exclusive)" : ""}\n`);
        const started = process.hrtime.bigint();
        const args = [...libtestArgs, ...(target.args ?? [])];
        const command = TEST_TIMES
          ? limitedCommand(target.executable, timedLibtestArgs(args), { RUSTC_BOOTSTRAP: "1", ...extraEnv }, cpuRail(target.name))
          : limitedCommand(target.executable, args, extraEnv, cpuRail(target.name));
        running.set(command, target.label);
        sampler.watch(command.pid);
        collect(command).then((run) => {
          running.delete(command);
          const sampled = sampler.stopWithStats(command.pid);
          run.processes = sampled.processes;
          run.peakRssKib = sampled.peakRssKib;
          run.wall = Number(process.hrtime.bigint() - started) / 1e9;
          run.target = target;
          ({ cpu: run.cpu, output: run.output } = parseCpu(run.output));
          ({ tests: run.tests, output: run.output } = TEST_TIMES ? parseTestTimes(run.output) : { tests: [], output: run.output });
          run.result = parseResults(run.output);
          if (run.code !== 0 || run.signal || run.result.resultLines !== 1) failed = true;
          completed.push(run);
          finished.add(target.name);
          active--;
          activeSlots -= weight;
          if (target.usesDaemon) activeDaemon--;
          if (isPrereqDaemon) activePrereqDaemon--;
          process.stdout.write(completionMessage(run, completed.length, targets.length));
          pump();
        });
        if (target.exclusive) break;
      }
    };
    pump();
  });
}

function merge(total, result) {
  for (const key of ["passed", "failed", "ignored", "duration", "resultLines"]) total[key] += result[key];
}

// A suite-scoped resident `heather daemon` lets railed CLI test children
// (`library.rs` folder checks, `native_*.rs`, `showcase.rs`, `readme.rs`, …)
// share the prelude, verdict store, HotCache and NativeWorldCache snapshots in
// RAM without ever auto-spawning a daemon trapped inside a child's 6 GiB / 300 s
// rlimits. The daemon itself still runs under an explicit address-space cap and
// `core=0`, and is stopped cleanly when the runner exits.
// Start the suite daemon whenever at least 6 GiB is available, scaling its
// worker count, resident world cap, soft RSS trim target, and job reserve to
// fit 15–16 GiB cloud/consumer hosts as well as large desktops. The virtual
// address-space cap (`ulimit -v`) stays generous (14–24 GiB) so mimalloc's
// per-thread virtual segments never crash a healthy daemon whose physical RSS
// is held tight by `HEATHER_DAEMON_SOFT_RSS_MB` and compact world snapshots.
const DAEMON_MIN_AVAIL_KIB = 6 * 1024 * 1024;
const DAEMON_SMALL_LIMIT_KIB = 18 * 1024 * 1024;
const DAEMON_MIN_LIMIT_KIB = 18 * 1024 * 1024;
const DAEMON_MAX_LIMIT_KIB = 24 * 1024 * 1024;

export function suiteDaemonConfig({
  heather,
  targets,
  jobs,
  meminfo,
  cgroupMax = "",
  cgroupCurrent = "",
  env = process.env,
  platform = process.platform,
  suiteDecls = SUITE_DECLS,
  simAvailKib = null,
}) {
  if (!heather || platform === "win32" || suiteDecls) return null;
  const noDaemon = env.HEATHER_NO_DAEMON;
  if (noDaemon && noDaemon !== "0" && noDaemon.toLowerCase() !== "false") return null;
  const daemonEnv = env.HEATHER_DAEMON;
  if (daemonEnv && ["0", "false", "off"].includes(daemonEnv.toLowerCase())) return null;
  if (env.HEATHER_DAEMON_SOCKET) return null;
  const hasCliTargets = targets.some((t) => t.label.startsWith("crates/cli/") || t.label.startsWith("heather-cli "));
  if (!hasCliTargets) return null;
  const availableKib = availableMemoryKib(meminfo, cgroupMax, cgroupCurrent, simAvailKib);
  if (availableKib !== null && availableKib < DAEMON_MIN_AVAIL_KIB) return null;
  // Compact profile (<16 GiB available, e.g. 15 GiB cloud box or 16 GiB laptop):
  // Keep elaboration on one thread so the worker that allocates the
  // resident worlds also reuses their freed segments. Sparse segments
  // can fill the 18 GiB address limit with less than 3 GiB resident.
  // Vouched requests and local test processes still run concurrently.
  if (availableKib !== null && availableKib < 16 * 1024 * 1024) {
    const availMib = availableKib / 1024;
    const softRssMb = Math.max(2560, Math.min(5120, Math.floor(availMib * 0.45)));
    const extraReserveKib = Math.min(4 * 1024 * 1024, Math.max(2 * 1024 * 1024, Math.floor(availableKib * 0.35)));
    return {
      limitKib: DAEMON_SMALL_LIMIT_KIB,
      workers: 1,
      maxWorlds: 3,
      softRssMb,
      extraReserveKib,
    };
  }
  // Medium profile (16–24 GiB available).
  if (availableKib !== null && availableKib < 24 * 1024 * 1024) {
    const availMib = availableKib / 1024;
    const softRssMb = Math.max(4096, Math.min(6144, Math.floor(availMib * 0.30)));
    return {
      limitKib: DAEMON_MIN_LIMIT_KIB,
      workers: Math.min(Math.max(2, jobs), 4),
      maxWorlds: 4,
      softRssMb,
      extraReserveKib: 6 * 1024 * 1024,
    };
  }
  // Large host (>=24 GiB available or unknown).
  const limitKib = availableKib === null
    ? DAEMON_MIN_LIMIT_KIB
    : Math.min(DAEMON_MAX_LIMIT_KIB, Math.max(DAEMON_MIN_LIMIT_KIB, availableKib - RESERVE_KIB));
  const softRssMb = availableKib === null
    ? 6144
    : Math.max(5120, Math.min(8192, Math.floor((availableKib / 1024) * 0.25)));
  const workers = Math.min(Math.max(2, jobs), 6);
  return {
    limitKib,
    workers,
    maxWorlds: 4,
    softRssMb,
    extraReserveKib: 8 * 1024 * 1024,
  };
}

async function startSuiteDaemon(heather, config, simCpus, onFailure) {
  const socket = join(tmpdir(), `heather-suite-daemon-${process.pid}-${Date.now()}.sock`);
  rmSync(socket, { force: true });
  let exited = false;
  let stopped = false;
  const child = spawn("bash", ["--noprofile", "--norc", "-c",
    `ulimit -c 0; ulimit -v ${config.limitKib}; exec "$@"`,
    "heather-suite-daemon", heather, "daemon", "--quiet", "--socket", socket, "--idle-secs", "1800"], {
    cwd: process.cwd(),
    env: {
      ...process.env,
      HEATHER_DAEMON_WORKERS: process.env.HEATHER_DAEMON_WORKERS || String(config.workers),
      HEATHER_DAEMON_SOFT_RSS_MB: process.env.HEATHER_DAEMON_SOFT_RSS_MB || String(config.softRssMb),
      HEATHER_DAEMON_MAX_WORLDS: process.env.HEATHER_DAEMON_MAX_WORLDS || String(config.maxWorlds),
      ...(simCpus !== null && !process.env.HEATHER_MODULE_WORKERS
        ? { HEATHER_MODULE_WORKERS: String(Math.min(simCpus, 8)) }
        : {}),
      // The library gate opens sealed proofs on separately sized stacks.
      // Under RLIMIT_AS, retained arenas can leave no space for that stack
      // even with several GiB of RSS headroom. Honor allocator overrides.
      MIMALLOC_ARENA_RESERVE: process.env.MIMALLOC_ARENA_RESERVE ?? "0",
      MIMALLOC_PURGE_DELAY: process.env.MIMALLOC_PURGE_DELAY || "50",
    },
    stdio: ["ignore", "ignore", "inherit"],
  });
  child.on("exit", (code, signal) => {
    exited = true;
    rmSync(socket, { force: true });
    if (!stopped) {
      onFailure();
      console.error(`[suite daemon exited unexpectedly: code=${code ?? "none"}, signal=${signal ?? "none"}]`);
    }
  });
  const deadline = Date.now() + 5000;
  while (!exited && Date.now() < deadline) {
    if (existsSync(socket)) break;
    await new Promise((r) => setTimeout(r, 25));
  }
  const stop = () => {
    if (stopped) return;
    stopped = true;
    try {
      execFileSync(heather, ["daemon", "stop", "--socket", socket], { stdio: "ignore", timeout: 3000 });
    } catch {}
    if (!exited) {
      try { child.kill("SIGTERM"); } catch {}
    }
    rmSync(socket, { force: true });
    rmSync(`${socket}.fallback.lock`, { force: true });
  };
  if (exited || !existsSync(socket)) {
    stop();
    return null;
  }
  return { socket, child, stop };
}

async function main() {
  const args = process.argv.slice(2);
  const take = (flag) => {
    const index = args.indexOf(flag);
    if (index < 0 || index + 1 === args.length) throw new Error(`missing ${flag}`);
    return args.splice(index, 2)[1];
  };
  const manifest = take("--manifest");
  const timingsPath = take("--timings");
  const baseLane = /test-target-timings-([^.]+)\.tsv$/.exec(timingsPath)?.[1] ?? "custom";
  let gitSha = process.env.HEATHER_TEST_START_SHA;
  if (!gitSha) {
    try {
      gitSha = execFileSync("git", ["rev-parse", "--short", "HEAD"], { encoding: "utf8", timeout: 2000 }).trim();
    } catch { gitSha = ""; }
  }
  const jobsRequested = take("--jobs");
  const optional = (flag) => (args.includes(flag) ? take(flag) : null);
  const membersPath = optional("--members");
  const docPackagesPath = optional("--doc-packages");
  const keepGoingIndex = args.indexOf("--keep-going");
  const keepGoing = keepGoingIndex >= 0;
  if (keepGoing) args.splice(keepGoingIndex, 1);
  const sep = args.indexOf("--");
  const fast = (sep < 0 ? args : args.slice(0, sep)).includes("--fast");
  const libtestArgs = sep < 0 ? [] : args.slice(sep + 1);
  let meminfo = "";
  try { meminfo = readFileSync("/proc/meminfo", "utf8"); } catch {}
  const cgroupMax = readOwnCgroupValue("memory.max");
  const cgroupCurrent = readOwnCgroupValue("memory.current");
  const history = loadHistory(timingsPath);
  const rssHistory = loadTargetRssHistory(timingsPath);
  const manifestText = readFileSync(manifest, "utf8");
  const allArtifacts = parseArtifacts(manifestText);
  const artifacts = selectSuiteArtifacts(allArtifacts, fast);
  if (fast) {
    console.log(`fast lane: omitted ${allArtifacts.length - artifacts.length} acceptance binaries, restricted ${artifacts.filter((a) => a.args).length} mixed binaries (native, library, export and benchmark checks)`);
  }
  const members = membersPath ? parseMembers(readFileSync(membersPath, "utf8")) : new Map();
  const targets = orderTargets(expandFamilies(artifacts, libtestArgs, members), history);
  // The pr lane's selection may leave a family no member its skips keep.
  if (!targets.length && !membersPath) throw new Error("Cargo manifest contained no test executables");
  const sim = parseSimHost(process.env);
  const hostCores = sim.cpus !== null ? Math.min(availableParallelism(), sim.cpus) : availableParallelism();
  const heather = binaryOf(manifestText, "heather");
  const probeDaemon = suiteDaemonConfig({
    heather, targets, jobs: 4, meminfo, cgroupMax, cgroupCurrent, simAvailKib: sim.availKib,
  });
  const bounds = jobBounds(
    jobsRequested,
    meminfo,
    hostCores,
    cgroupMax,
    cgroupCurrent,
    probeDaemon ? probeDaemon.extraReserveKib : 0,
    probeDaemon ? DAEMON_CHILD_BUDGET_KIB : BUDGET_KIB,
    sim.availKib,
  );
  // On small boxes (<=6 CPUs) with the suite daemon running, thin CLI test
  // children spend most of their wall time waiting on the daemon socket at
  // ~50-70 MiB RSS, so allow up to `min(memoryJobs, hostCores)` runner slots
  // when memory permits so fast-lane / local targets overlap with heavy jobs.
  const jobs = probeDaemon && bounds.automatic && hostCores <= 6 && bounds.memoryJobs > bounds.jobs
    ? Math.min(bounds.memoryJobs, hostCores)
    : bounds.jobs;
  const daemonConfig = probeDaemon
    ? suiteDaemonConfig({ heather, targets, jobs, meminfo, cgroupMax, cgroupCurrent, simAvailKib: sim.availKib })
    : null;
  for (const t of targets) {
    t.usesDaemon = Boolean(daemonConfig && (t.label.startsWith("crates/cli/") || t.label.startsWith("heather-cli ")));
    t.weight = targetSlotWeight(rssHistory.get(t.label), jobs, t.usesDaemon);
  }
  console.log(`\n== test targets: ${targets.length} (${artifacts.length} binaries), ${jobs}-way bound (${jobs * LIMIT_KIB / 1024 / 1024} GiB maximum child address space) ==`);
  if (sim.active) {
    const simParts = [];
    if (sim.cpus !== null) simParts.push(`${hostCores} CPUs`);
    if (sim.availKib !== null) simParts.push(`${(sim.availKib / 1024 / 1024).toFixed(1)} GiB available RAM`);
    console.log(`simulated host: ${simParts.join(", ")}`);
  }
  const reserveGib = (bounds.reserveKib / 1024 / 1024).toFixed(1);
  if (bounds.automatic) {
    console.log(`automatic bound: memory ${bounds.memoryJobs}, CPU ${bounds.cpuJobs}; reserving ${reserveGib} GiB for the host${daemonConfig ? " + suite daemon" : ""}`);
  } else if (jobs < bounds.requestedJobs) {
    console.log(`requested ${bounds.requestedJobs} jobs, reduced to ${jobs} by memory/CPU bounds; reserving ${reserveGib} GiB for the host${daemonConfig ? " + suite daemon" : ""}`);
  }

  const declsDir = SUITE_DECLS
    ? (timingsPath.includes("test-target-timings-") ? timingsPath.replace("test-target-timings-", "suite-decls-").replace(/\.tsv$/, "") : `${timingsPath}.decls`)
    : null;
  if (declsDir) {
    rmSync(declsDir, { recursive: true, force: true });
    mkdirSync(declsDir, { recursive: true });
    console.log(`declaration rows per test thread go to ${declsDir}/ (HEATHER_SUITE_DECLS)`);
  }
  const cancellation = new AbortController();
  const daemon = daemonConfig ? await startSuiteDaemon(heather, daemonConfig, sim.cpus, () => {
    cancellation.abort("suite daemon lost");
  }) : null;
  if (daemon) {
    console.log(`suite daemon: ${daemonConfig.workers} worker${daemonConfig.workers === 1 ? "" : "s"}, ${Math.round(daemonConfig.limitKib / 1024 / 1024)} GiB address-space cap, ${daemonConfig.softRssMb} MiB soft RSS, ${daemonConfig.maxWorlds} world slots (${daemon.socket})`);
  }
  const onSignal = (sig) => {
    daemon?.stop();
    process.exit(sig === "SIGINT" ? 130 : 143);
  };
  process.on("SIGINT", onSignal);
  process.on("SIGTERM", onSignal);
  const startAvailKib = availableMemoryKib(meminfo, cgroupMax, cgroupCurrent, sim.availKib);
  const smallHost = hostCores <= 4 || (startAvailKib !== null && startAvailKib < 16 * 1024 * 1024);
  const smallBuildJobs = hostCores >= 4 && (startAvailKib === null || startAvailKib >= 9 * 1024 * 1024) ? "3" : "2";
  const extraEnv = {
    ...(declsDir ? { HEATHER_TIMINGS_DIR: resolve(declsDir) } : {}),
    ...(daemon ? { HEATHER_DAEMON_SOCKET: daemon.socket, HEATHER_SUITE_DAEMON_SOCKET: daemon.socket } : {}),
    ...(!process.env.HEATHER_LIBRARY_BUILD_JOBS && smallHost ? { HEATHER_LIBRARY_BUILD_JOBS: smallBuildJobs } : {}),
  };
  // The fast lane runs library structure checks only, so no images are
  // being built and its remaining readers need no readiness probes.
  const ready = heather && !fast ? (name) => probe(heather, PREREQUISITES.get(name)) : null;
  const sampler = new ProcessSampler({
    cgroupMax,
    cgroupCurrentFn: () => readOwnCgroupValue("memory.current"),
    simAvailKib: sim.availKib,
  });
  if (daemon?.child?.pid) sampler.watch(daemon.child.pid);
  const memoryFloorKib = startAvailKib !== null && startAvailKib >= 16 * 1024 * 1024
    ? 4 * 1024 * 1024
    : startAvailKib !== null && startAvailKib >= 8 * 1024 * 1024
      ? Math.round(startAvailKib * 0.25)
      : 1536 * 1024;
  const canSpawnMore = () => {
    try {
      const liveMeminfo = readFileSync("/proc/meminfo", "utf8");
      const realAvail = availableMemoryKib(liveMeminfo, cgroupMax, readOwnCgroupValue("memory.current"));
      const simAvail = sim.availKib !== null ? Math.max(0, sim.availKib - sampler.lastTotalRssKib) : null;
      const liveAvail = realAvail !== null && simAvail !== null
        ? Math.min(realAvail, simAvail)
        : (simAvail ?? realAvail);
      if (liveAvail !== null && liveAvail < memoryFloorKib) {
        return {
          ok: false,
          reason: `${(liveAvail / 1024 / 1024).toFixed(1)} GiB available < ${(memoryFloorKib / 1024 / 1024).toFixed(1)} GiB floor`,
        };
      }
    } catch {}
    return { ok: true };
  };
  const suiteStarted = process.hrtime.bigint();
  const suiteTimeoutSec = suiteTimeoutSeconds(process.env, baseLane);
  console.log(`suite deadline (${baseLane}): ${suiteTimeoutSec === null ? "disabled" : suiteTimeoutSec + "s"}`);
  let runs;
  let daemonStats = { processes: [], peakRssKib: 0 };
  let daemonFinalStatus = "";
  try {
    runs = await runTargets(
      targets,
      jobs,
      libtestArgs,
      keepGoing,
      extraEnv,
      ready,
      PROBE_SECONDS,
      sampler,
      canSpawnMore,
      daemon ? Math.max(daemonConfig.workers, Math.min(jobs, daemonConfig.workers + 2)) : Infinity,
      suiteTimeoutSec,
      cancellation,
    );
  } finally {
    if (daemon) {
      if (daemon.child?.pid) daemonStats = sampler.stopWithStats(daemon.child.pid);
      try {
        daemonFinalStatus = execFileSync(heather, ["daemon", "status", "--socket", daemon.socket], {
          encoding: "utf8",
          timeout: 1500,
        }).trim();
      } catch {}
      daemon.stop();
    }
    process.off("SIGINT", onSignal);
    process.off("SIGTERM", onSignal);
  }
  const suiteWallSec = Number(process.hrtime.bigint() - suiteStarted) / 1e9;
  const daemonCpu = daemonStats.processes.reduce((sum, p) => sum + (p.cpu || 0), 0);
  // Complete target blocks are emitted in stable label order, never interleaved.
  runs.sort((a, b) => a.target.label.localeCompare(b.target.label));
  for (const run of runs) {
    console.log(`\n     Running ${run.target.label}`);
    process.stdout.write(run.output);
    if (run.output && !run.output.endsWith("\n")) process.stdout.write("\n");
    if (run.truncated) console.log(`[output truncated after ${OUTPUT_LIMIT} bytes]`);
    if (run.signal || run.code !== 0 || run.result.resultLines !== 1) {
      console.log(`[target exit: code=${run.code ?? "none"}, signal=${run.signal ?? "none"}, result-lines=${run.result.resultLines}]`);
    }
  }

  const total = { passed: 0, failed: 0, ignored: 0, duration: 0, resultLines: 0 };
  let incomplete = cancellation.signal.aborted || runs.length !== targets.length;
  for (const run of runs) {
    merge(total, run.result);
    if (targetIncomplete(run) || (run.code !== 0 && !run.result.failed)) incomplete = true;
  }

  // Cargo remains responsible for doctest discovery. Its rustdoc children
  // inherit the same rails, and Cargo runs this phase serially.
  // `heather-elab-unit` is elab's sources again, for its unit tests only
  // (`doctest = false`, which `--doc` does not honour): documenting it would
  // compile a second full O3 rlib of the elaborator after every elab edit,
  // for no doc test (issues/suite-iteration-chokepoints-2026-10.md).
  const docPackages = docPackagesPath ? readFileSync(docPackagesPath, "utf8").split("\n").filter(Boolean) : null;
  const docArgs = docTestArgs(docPackages, libtestArgs);
  const timingRows = runs.map((run) => [run.result.duration || run.wall, run.target.label, run.cpu]);
  if (docArgs && cancellation.signal.aborted) {
    console.log("\n== doc tests skipped after suite cancellation ==");
  } else if (docArgs) {
    console.log("\n== doc tests (serial) ==");
    const doc = await collect(limitedCommand("cargo", docArgs));
    process.stdout.write(doc.output);
    const docResult = parseResults(doc.output);
    merge(total, docResult);
    if (doc.signal || docResult.resultLines === 0 || (doc.code !== 0 && docResult.failed === 0)) incomplete = true;
    timingRows.push([docResult.duration, "doc-tests", parseCpu(doc.output).cpu]);
  } else {
    console.log("\n== doc tests: none selected ==");
  }
  timingRows.sort((a, b) => b[0] - a[0]);
  console.log(`\n== slowest test targets (reported test time; CPU = user+sys of the target and all its children, summed, against the ${CPU_RAIL_SECONDS} s per-process rail) ==`);
  const visible = timingRows.filter(([seconds]) => seconds >= 1).slice(0, 20);
  if (!visible.length) console.log("  (no target took at least 1 second)");
  const cpuCell = (cpu) => cpu === null || cpu === undefined
    ? "".padStart(16)
    : `${cpu.toFixed(1).padStart(7)} CPU-s ${Math.round(100 * cpu / CPU_RAIL_SECONDS).toString().padStart(3)}%`;
  for (const [seconds, label, cpu] of visible) console.log(`${seconds.toFixed(2).padStart(8)}s ${cpuCell(cpu)}  ${label}`);
  const targetSumSec = timingRows.reduce((sum, row) => sum + row[0], 0);
  const targetCpuSec = timingRows.reduce((sum, row) => sum + (row[2] ?? 0), 0);
  console.log(`reported target time: ${targetSumSec.toFixed(2)}s across ${total.resultLines} targets; ` +
    `CPU ${targetCpuSec.toFixed(1)}s${daemon ? ` (+ ${daemonCpu.toFixed(1)}s suite daemon)` : ""}`);
  if (sampler.enabled) {
    const peakTotalGib = (sampler.peakTotalRssKib / 1024 / 1024).toFixed(2);
    const daemonGib = (daemonStats.peakRssKib / 1024 / 1024).toFixed(2);
    const minAvailStr = sampler.minAvailKib === null
      ? "unknown"
      : `${(sampler.minAvailKib / 1024 / 1024).toFixed(2)} GiB`;
    console.log(`memory summary: peak concurrent RSS ${peakTotalGib} GiB` +
      `${daemon ? ` (suite daemon peak ${daemonGib} GiB)` : ""}, min host available ${minAvailStr}`);
    if (daemonFinalStatus) {
      console.log(`suite daemon final: ${daemonFinalStatus}`);
    }
    const heaviest = runs
      .filter((r) => (r.peakRssKib || 0) >= 64 * 1024)
      .sort((a, b) => (b.peakRssKib || 0) - (a.peakRssKib || 0))
      .slice(0, 10);
    if (heaviest.length) {
      console.log(`== heaviest test targets (peak RSS; sampled every ${(PROCESS_SAMPLE_MS / 1000).toFixed(1)} s) ==`);
      for (const r of heaviest) {
        const mib = (r.peakRssKib / 1024).toFixed(0).padStart(6);
        console.log(`${mib} MiB  ${r.target.label}`);
      }
    }
  }
  // The margin nobody could see before: a target past half the rail is
  // named, every run, so its drift has a history before it becomes a kill.
  const nearRail = timingRows.filter(([, , cpu]) => cpu !== null && cpu !== undefined && cpu >= CPU_WARN_FRACTION * CPU_RAIL_SECONDS);
  if (nearRail.length) {
    console.log(`== targets whose summed CPU is past ${Math.round(100 * CPU_WARN_FRACTION)}% of one process's rail (a sum, not a margin: see the processes section) ==`);
    for (const [, label, cpu] of nearRail) console.log(`${cpu.toFixed(1).padStart(8)} CPU-s ${Math.round(100 * cpu / CPU_RAIL_SECONDS).toString().padStart(3)}%  ${label}`);
  }
  // What the rail actually kills: one process past its own share, whatever
  // its target sums to (issues/test-cpu-rail-child-accounting.md).
  const busy = runs.flatMap((run) => processesNearRail(run).map((p) => ({ ...p, label: run.target.label })))
    .sort((a, b) => b.cpu / b.rail - a.cpu / a.rail);
  if (busy.length) {
    console.log(`== processes past ${Math.round(100 * PROCESS_WARN_FRACTION)}% of their own CPU rail (each process has its own; sampled every ${PROCESS_SAMPLE_MS / 1000} s) ==`);
    for (const p of busy) {
      console.log(`${p.cpu.toFixed(1).padStart(8)} CPU-s ${Math.round(100 * p.cpu / p.rail).toString().padStart(3)}% of ${p.rail} s  ${p.label}: ${p.command}`);
    }
  }
  const runId = new Date().toISOString();
  if (declsDir) writeFileSync(`${declsDir}/run.txt`, `${runId}\n`);
  // Row: run, reported seconds, label, CPU seconds (empty when unknown), peak RSS MiB.
  // Older rows have two to four fields and still read (`loadHistory`).
  appendFileSync(timingsPath, runs.map((run) => {
    const rssMib = run.peakRssKib ? (run.peakRssKib / 1024).toFixed(1) : "";
    return `${runId}\t${(run.result.duration || run.wall).toFixed(3)}\t${run.target.label}\t${run.cpu === null ? "" : run.cpu.toFixed(3)}\t${rssMib}`;
  }).join("\n") + "\n");
  trimHistory(timingsPath, 4000);
  // Persistent per-run summary diary (`target/test-run-history.tsv`) tracking
  // wall time, CPU, daemon stats, and peak RSS across runs over time.
  let runDeltaLine = null;
  try {
    const historyPath = join(dirname(timingsPath), "test-run-history.tsv");
    const lane = sim.active ? `${baseLane}-sim` : baseLane;
    const previousRun = loadLastRunSummary(historyPath, lane);
    const currentSummary = {
      run: runId,
      gitSha,
      lane,
      wallSec: suiteWallSec,
      targetSumSec,
      cpuSec: targetCpuSec,
      daemonCpuSec: daemon ? daemonCpu : null,
      peakRssMib: sampler.enabled ? sampler.peakTotalRssKib / 1024 : null,
      daemonPeakRssMib: daemon && sampler.enabled ? daemonStats.peakRssKib / 1024 : null,
      minAvailMib: sampler.minAvailKib !== null ? sampler.minAvailKib / 1024 : null,
    };
    runDeltaLine = formatRunDelta(currentSummary, previousRun);
    const header = "run\tgit_sha\tlane\twall_s\ttarget_sum_s\tcpu_s\tdaemon_cpu_s\tpassed\tfailed\tignored\tjobs\tdaemon_workers\tpeak_rss_mib\tdaemon_peak_rss_mib\tmin_avail_mib\n";
    // A timeout before the first assertion fails used to look like a
    // zero-failure baseline. Keep the actual counts, including partial ones.
    const prior = existsSync(historyPath) ? readFileSync(historyPath, "utf8") : "";
    if (!prior || prior.startsWith(header)) {
      writeFileSync(historyPath, header.trimEnd() + "\toutcome\n" + prior.slice(header.length));
    }
    const row = [
      runId,
      gitSha,
      lane,
      suiteWallSec.toFixed(2),
      targetSumSec.toFixed(2),
      targetCpuSec.toFixed(1),
      daemon ? daemonCpu.toFixed(1) : "",
      total.passed,
      total.failed,
      total.ignored,
      jobs,
      daemonConfig ? daemonConfig.workers : 0,
      sampler.enabled ? (sampler.peakTotalRssKib / 1024).toFixed(1) : "",
      daemon && sampler.enabled ? (daemonStats.peakRssKib / 1024).toFixed(1) : "",
      sampler.minAvailKib !== null ? (sampler.minAvailKib / 1024).toFixed(1) : "",
      incomplete ? "incomplete" : total.failed ? "fail" : "pass",
    ].join("\t");
    appendFileSync(historyPath, `${row}\n`);
    trimHistory(historyPath, 2000, true);
  } catch {}
  if (runDeltaLine) console.log(runDeltaLine);
  if (TEST_TIMES) {
    // The latest run only, overwritten: `scripts/perf snapshot` is what keeps
    // a dated copy. Beside the target history, one per lane.
    const testsPath = timingsPath.includes("test-target-timings-")
      ? timingsPath.replace("test-target-timings-", "test-times-") : `${timingsPath}.tests`;
    const rows = runs.flatMap((run) => run.tests.map(([name, seconds, status]) =>
      `${runId}\t${run.target.label}\t${shardTestName(run.target, name)}\t${seconds === null ? "" : seconds.toFixed(3)}\t${status}`));
    writeFileSync(testsPath, "run\ttarget\ttest\tseconds\tstatus\n" + rows.join("\n") + "\n");
    const slowest = runs.flatMap((run) => run.tests.filter(([, s]) => s !== null).map(([name, s]) => [s, `${run.target.label}::${shardTestName(run.target, name)}`]))
      .sort((a, b) => b[0] - a[0]).slice(0, 15);
    if (slowest.length) {
      console.log(`== slowest tests (seconds inside their binary; all ${rows.length} in ${testsPath}) ==`);
      for (const [seconds, name] of slowest) console.log(`${seconds.toFixed(2).padStart(8)}s  ${name}`);
    }
  }

  if (incomplete) {
    console.log(`\n== suite: INCOMPLETE (${total.passed} passed before death, ${total.failed} failed) ==`);
    process.exitCode = 1;
  } else {
    console.log(`\n== suite: ${total.passed} passed, ${total.failed} failed, ${total.ignored} ignored ==`);
    process.exitCode = total.failed || runs.some((run) => run.code !== 0) ? 1 : 0;
  }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  main().catch((error) => { console.error(`test target runner: ${error.message}`); process.exit(2); });
}
