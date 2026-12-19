import test from "node:test";
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CPU_MARKER, ProcessSampler, availableMemoryKib, binaryOf, cgroupWorkingSet, collect, completionMessage, cpuRail, familyShards, formatRunDelta, jobBounds, limitedCommand, listingArgs, loadLastRunSummary, loadTargetRssHistory, orderTargets, parseArtifacts, parseCpu, parseProcStat, parseResults, parseSimHost, parseTestTimes, PREREQUISITES, probeArgs, processesNearRail, runTargets, selectSuiteArtifacts, shardTestName, suiteDaemonConfig, suiteTimeoutSeconds, targetIncomplete, targetOutcome, targetSlotWeight, timedLibtestArgs } from "./run-test-targets.mjs";

test("artifact discovery keeps test-profile executables once", () => {
  const artifact = { reason: "compiler-artifact", executable: "/tmp/example", profile: { test: true },
    package_id: "path+file:///work/crates/elab#heather-elab@0.0.1",
    target: { name: "surface", kind: ["test"], src_path: "/work/crates/elab/tests/surface.rs" } };
  const found = parseArtifacts(`${JSON.stringify(artifact)}\n${JSON.stringify(artifact)}\nnot json`, "/work");
  assert.deepEqual(found, [{ executable: "/tmp/example", name: "surface",
    label: "crates/elab/tests/surface.rs", exclusive: false }]);
  const smoke = { ...artifact, executable: "/tmp/smoke",
    target: { name: "frontend_bench_smoke", kind: ["test"], src_path: "/work/crates/elab/tests/frontend_bench_smoke.rs" } };
  assert.equal(parseArtifacts(JSON.stringify(smoke), "/work")[0].exclusive, true);
  // The kernel's unit tests build in `heather-kernel-lib` and keep their label.
  const unit = { ...artifact, executable: "/tmp/kernel-unit",
    package_id: "path+file:///work/crates/kernel-lib#heather-kernel-lib@0.0.1",
    target: { name: "heather_kernel", kind: ["lib"], src_path: "/work/crates/kernel-lib/../kernel/src/lib.rs" } };
  assert.equal(parseArtifacts(JSON.stringify(unit), "/work")[0].label, "heather-kernel (crates/kernel/src/lib.rs)");
});

test("only the unfiltered fast lane narrows whole acceptance categories and keeps small controls", () => {
  const labels = [
    "crates/cli/tests/native.rs",
    "crates/cli/tests/native_owned.rs",
    "crates/cli/tests/native_future.rs",
    "crates/elab/tests/native_future.rs",
    "crates/cli/tests/library.rs",
    "heather-cli (crates/cli/src/main.rs)",
    "crates/cli/tests/perf_heatmap.rs",
    "crates/core-kernel/tests/library_sweep.rs",
    "crates/core-kernel/tests/future_sweep.rs",
    "crates/export/tests/library_sweep.rs",
    "crates/kernel/tests/eval_bitfold_fuzz.rs",
    "crates/elab/tests/frontend_bench_smoke.rs",
  ];
  const artifacts = labels.map((label) => ({ label }));
  const fast = selectSuiteArtifacts(artifacts, true);
  const kept = new Map(fast.map((target) => [target.label, target.args ?? []]));
  assert.deepEqual([...kept.keys()], labels.filter((label) => ![
    "crates/cli/tests/native_owned.rs", "crates/cli/tests/native_future.rs", "crates/core-kernel/tests/future_sweep.rs",
  ].includes(label)));
  assert.deepEqual(kept.get("crates/cli/tests/native.rs"), ["--exact",
    "missing_support_library_errors_explicitly", "substituted_support_module_is_refused", "support_dir_flag_and_env_work_out_of_tree"]);
  assert.deepEqual(kept.get("crates/cli/tests/library.rs"), ["--skip", "every_library_module_checks"]);
  assert.deepEqual(kept.get("heather-cli (crates/cli/src/main.rs)"), ["--skip", "native::tests::the_bundled_library_checks"]);
  assert.deepEqual(kept.get("crates/cli/tests/perf_heatmap.rs"), ["--skip", "native_owned_explain_optimizer_pass_impact_and_json"]);
  assert.deepEqual(kept.get("crates/elab/tests/frontend_bench_smoke.rs"), ["--skip", "every_family_builds_validates_and_runs_one_round"]);
  assert.deepEqual(kept.get("crates/core-kernel/tests/library_sweep.rs"), ["--exact", "k0_checks_std_list_closure", "k0_checks_semiring_pruned"]);
  assert.deepEqual(kept.get("crates/export/tests/library_sweep.rs"), ["--exact", "std_list_closure_exports"]);
  assert.deepEqual(kept.get("crates/kernel/tests/eval_bitfold_fuzz.rs"), []);
  // A typo in a smoke name can give a successful zero-test run. Check the
  // actual targets, including on hosts where the native tests are cfg'd out.
  for (const [label, args] of kept) {
    if (!args.length) continue;
    const file = label.startsWith("heather-cli (") ? "crates/cli/src/native.rs" : label;
    const source = readFileSync(new URL(`../${file}`, import.meta.url), "utf8");
    for (const name of args.slice(1)) assert.ok(source.includes(`fn ${name.split("::").at(-1)}(`), `${file} lost ${name}`);
  }
  assert.deepEqual(selectSuiteArtifacts(artifacts, false), labels.map((label) => ({ label })));
});

test("a family binary runs as one shard per member file, labelled as that file", () => {
  const family = { executable: "/tmp/family", name: "family_library",
    label: "crates/elab/tests/families/library.rs", exclusive: false };
  // `lib_std_tree`'s only test was skipped at listing time, so it is absent
  // here and gets no shard; `frontend_bench_smoke` keeps its exclusivity.
  const listing = "lib_std_list::a: test\nlib_std_list::nested::b: test\n" +
    "frontend_bench_smoke::smoke: test\nlib_std_int::c: test\nlib_std_list::d: bench\n\n";
  assert.deepEqual(familyShards(family, listing), [
    { executable: "/tmp/family", name: "lib_std_list", label: "crates/elab/tests/lib_std_list.rs",
      exclusive: false, family: "family_library", args: ["--exact", "lib_std_list::a", "lib_std_list::nested::b"] },
    { executable: "/tmp/family", name: "frontend_bench_smoke", label: "crates/elab/tests/frontend_bench_smoke.rs",
      exclusive: true, family: "family_library", args: ["--exact", "frontend_bench_smoke::smoke"] },
    { executable: "/tmp/family", name: "lib_std_int", label: "crates/elab/tests/lib_std_int.rs",
      exclusive: false, family: "family_library", args: ["--exact", "lib_std_int::c"] },
  ]);
  assert.throws(() => familyShards(family, "stray: test\n"), /not in a member module/);
  // Only the skips decide the listing; under `--exact` they would match
  // whole names only.
  assert.deepEqual(listingArgs(["--format", "terse", "--skip", "slow_acceptance_", "--skip", "x"]),
    ["--skip", "slow_acceptance_", "--skip", "x"]);
  const shard = familyShards(family, listing)[0];
  assert.equal(shardTestName(shard, "lib_std_list::nested::b"), "nested::b");
  assert.equal(shardTestName({ name: "surface" }, "surface::x"), "surface::x");
});

test("libtest summaries aggregate exactly", () => {
  const result = parseResults("test result: ok. 4 passed; 1 failed; 2 ignored; 0 measured; 0 filtered out; finished in 1.25s\n" +
    "test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.50s\n");
  assert.deepEqual(result, { passed: 7, failed: 1, ignored: 2, duration: 1.75, resultLines: 2 });
});

test("automatic job bound reserves host memory and CPUs per child", () => {
  // Memory plans against BUDGET_KIB (1.5 GiB per child without daemon, 1 GiB
  // with daemon under its own reserve): 10 GiB free - 2 GiB reserve = 8 GiB ->
  // 5 jobs; 16 GiB cgroup with 2 GiB used -> 14 - 2 = 12 GiB -> 8 jobs.
  const tenFree = "MemTotal: 33554432 kB\nMemAvailable: 10485760 kB\n";
  const thirtyFree = "MemTotal: 67108864 kB\nMemAvailable: 31457280 kB\n";
  assert.equal(jobBounds("auto", tenFree, 16).jobs, 5);
  assert.equal(jobBounds("auto", thirtyFree, 16).jobs, 8);
  assert.equal(jobBounds("auto", thirtyFree, 8).jobs, 4);
  // Below eight CPUs: three children per four CPUs.
  assert.equal(jobBounds("auto", thirtyFree, 4).jobs, 3);
  assert.equal(jobBounds("auto", thirtyFree, 6).jobs, 4);
  assert.equal(jobBounds("auto", thirtyFree, 2).jobs, 1);
  assert.equal(jobBounds("8", "", 16).jobs, 1);
  assert.equal(jobBounds("auto", thirtyFree, 16, String(16 * 1024 ** 3), String(2 * 1024 ** 3)).jobs, 8);
});

test("ordinary failures are red but only missing summaries are incomplete", () => {
  assert.equal(targetIncomplete({ code: 101, signal: null, result: { resultLines: 1 } }), false);
  assert.equal(targetIncomplete({ code: null, signal: "SIGKILL", result: { resultLines: 0 } }), true);
  assert.equal(targetIncomplete({ code: 1, signal: null, result: { resultLines: 0 } }), true);
});

test("immediate outcomes distinguish passes, failures, termination and incomplete summaries", () => {
  const pass = { code: 0, signal: null, result: { resultLines: 1, passed: 4, failed: 0, ignored: 2 } };
  assert.equal(targetOutcome(pass), "PASS (4 passed, 2 ignored)");
  assert.equal(targetOutcome({ ...pass, code: 101, result: { ...pass.result, failed: 1 } }), "FAIL (exit=101, 1 failed)");
  assert.equal(targetOutcome({ ...pass, code: 1 }), "FAIL (exit=1, 0 failed)");
  assert.equal(targetOutcome({ ...pass, result: { ...pass.result, failed: 1 } }), "FAIL (exit=0, 1 failed)");
  // A signal wins even if the child printed a complete-looking summary.
  assert.equal(targetOutcome({ ...pass, code: null, signal: "SIGKILL" }), "TERMINATED (signal=SIGKILL)");
  assert.equal(targetOutcome({ ...pass, code: null }), "INCOMPLETE (exit=none, result-lines=1)");
  for (const resultLines of [0, 2]) {
    assert.equal(targetOutcome({ ...pass, result: { ...pass.result, resultLines } }),
      `INCOMPLETE (exit=0, result-lines=${resultLines})`);
  }
});

test("completion output bounds failure excerpts and makes truncation visible", () => {
  const run = { code: 101, signal: null, target: { label: "example.rs" }, wall: 1.25, cpu: 2.5,
    result: { resultLines: 1, passed: 3, failed: 1, ignored: 0 }, truncated: false,
    output: "running 4 tests\nfailures:\nthread 'bad' panicked: expected 3, got 4\n" + "x".repeat(200) + "\n" + "detail\n".repeat(30) };
  const message = completionMessage(run, 2, 5);
  assert.match(message, /^\[done  2\/5\] example.rs: FAIL \(exit=101, 1 failed\) \(1.25s, 2.5 CPU-s\)\n/);
  assert.match(message, /expected 3, got 4/);
  assert.match(message, /… buffered log follows after targets finish/);
  assert.ok(message.length < 1600);
  assert.ok(message.split("\n").every((line) => line.length <= 164));
  assert.equal(run.output.split("detail").length, 31, "the grouped log is retained");
  const truncated = completionMessage({ ...run, code: 0, cpu: null, truncated: true,
    result: { ...run.result, resultLines: 0 }, output: "prefix\n" + "noise\n".repeat(100) }, 1, 1);
  assert.match(truncated, /INCOMPLETE/);
  assert.match(truncated, /output truncated after 1048576 bytes/);
  assert.ok(truncated.length < 1600);
  const pass = completionMessage({ ...run, code: 0, output: "ok\n", result: { ...run.result, failed: 0 } }, 1, 1);
  assert.match(pass, /PASS/);
  assert.equal(pass.split("\n").length, 2, "passing completions are one line");
});

test("a killed child gets an immediate signal outcome and available context", async () => {
  const run = await collect(limitedCommand("bash", ["-c", "echo before-kill; kill -9 $$"]));
  const { cpu, output } = parseCpu(run.output);
  const message = completionMessage({ ...run, cpu, output, result: parseResults(output),
    wall: 0.1, target: { label: "killed.rs" } }, 1, 1);
  assert.match(message, /TERMINATED \(signal=SIGKILL\)/);
  assert.match(message, /before-kill/);
});

test("failure reporting arrives while another target is running and keep-going schedules the rest", async () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-outcomes-"));
  const write = process.stdout.write;
  try {
    const gate = join(dir, "release-slow");
    const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
    const targets = [
      { label: "slow.rs", executable: "bash", args: ["-c",
        'for ((i=0; i<500; i++)); do if [[ -f "$1" ]]; then printf "%s\\n" "$2"; exit 0; fi; sleep 0.01; done; exit 1', "slow", gate, summary] },
      { label: "failed.rs", executable: "bash", args: ["-c",
        'printf "%s\\n" "failures:" "thread bad panicked: expected 3, got 4" "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"; exit 101'] },
      { label: "later.rs", executable: "bash", args: ["-c", 'printf "%s\\n" "$1"', "later", summary] },
    ];
    let received = "";
    let immediate = false;
    process.stdout.write = function(chunk, ...args) {
      const message = chunk.toString();
      if (!/^\[(start|done )/.test(message)) return write.call(this, chunk, ...args);
      received += message;
      if (message.includes("failed.rs: FAIL")) {
        immediate = !received.includes("slow.rs: PASS");
        writeFileSync(gate, "release\n");
      }
      return true;
    };
    const runs = await runTargets(targets, 2, [], true);
    assert.ok(immediate, received);
    assert.match(received, /expected 3, got 4/);
    assert.match(received, /later.rs: PASS/);
    assert.match(received, /slow.rs: PASS/);
    assert.equal(runs.length, 3);
    assert.match(runs.find((run) => run.target.label === "failed.rs").output, /expected 3, got 4/);
    received = "";
    const stopped = await runTargets(targets.slice(1), 1, [], false);
    assert.equal(stopped.length, 1, "fail-fast still stops scheduling after a failure");
    assert.match(received, /failed.rs: FAIL/);
    assert.ok(!received.includes("later.rs"));
  } finally {
    process.stdout.write = write;
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a prerequisite starts first and only its readers wait for it", async () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-prerequisite-"));
  const write = process.stdout.write;
  try {
    const built = join(dir, "built");
    const independent = join(dir, "independent");
    const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
    // The gate publishes its store only at the end; a reader that started
    // early would find it missing and fail, and an independent target runs
    // while the gate is still going. Wait for that target's signal rather
    // than assuming it starts within a fixed fraction of a second.
    const targets = orderTargets([
      { name: "native_cat", label: "native_cat.rs", executable: "bash", args: ["-c",
        '[[ -f "$1" ]] && printf "%s\\n" "$2"', "reader", built, summary] },
      { name: "lib_std_list", label: "lib_std_list.rs", executable: "bash", args: ["-c",
        '[[ ! -f "$1" ]] && touch "$3" && printf "%s\\n" "$2"', "independent", built, summary, independent] },
      { name: "library", label: "library.rs", executable: "bash", args: ["-c",
        'for ((i=0; i<500; i++)); do [[ -f "$3" ]] && break; sleep 0.01; done; ' +
        '[[ -f "$3" ]] && touch "$1" && printf "%s\\n" "$2"', "gate", built, summary, independent] },
    ], new Map([["native_cat.rs", 900], ["lib_std_list.rs", 800], ["library.rs", 1]]));
    assert.deepEqual(targets.map((t) => [t.name, t.after]),
      [["library", []], ["native_cat", ["library"]], ["lib_std_list", []]]);
    process.stdout.write = function(chunk, ...args) {
      return /^\[(start|done )/.test(chunk.toString()) ? true : write.call(this, chunk, ...args);
    };
    const runs = await runTargets(targets, 3, [], true);
    for (const run of runs) assert.equal(run.result.passed, 1, `${run.target.label}: ${run.output}`);
    // Without the gate in the run, its readers do not wait for it.
    assert.deepEqual(orderTargets(targets.slice(1)).map((t) => t.after), [[], []]);
  } finally {
    process.stdout.write = write;
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a probe releases a prerequisite's readers before it finishes", async () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-release-"));
  const write = process.stdout.write;
  try {
    const built = join(dir, "built");
    const read = join(dir, "read");
    const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
    // The gate builds what its readers need, then passes only if a reader
    // ran while it was still going; the reader needs that part built.
    const targets = orderTargets([
      { name: "native_tools", label: "native_tools.rs", executable: "bash", args: ["-c",
        '[[ -f "$1" ]] && touch "$2" && printf "%s\\n" "$3"', "reader", built, read, summary] },
      { name: "library", label: "library.rs", executable: "bash", args: ["-c",
        'sleep 0.2; touch "$1"; for _ in $(seq 100); do [[ -f "$2" ]] && break; sleep 0.05; done; [[ -f "$2" ]] && printf "%s\\n" "$3"',
        "gate", built, read, summary] },
    ]);
    let received = "";
    process.stdout.write = function(chunk, ...args) {
      const message = chunk.toString();
      if (!/^\[(start|done |ready)/.test(message)) return write.call(this, chunk, ...args);
      received += message;
      return true;
    };
    const asked = [];
    const ready = async (name) => { asked.push(name); return existsSync(built); };
    const runs = await runTargets(targets, 2, [], true, {}, ready, 0.05);
    for (const run of runs) assert.equal(run.result.passed, 1, `${run.target.label}: ${run.output}`);
    assert.ok(asked.length >= 2 && asked.every((name) => name === "library"), asked.join());
    assert.match(received, /\[ready\] library: lib\/native, lib\/_tests\/native, lib\/lang\/lexer, lib\/lang\/ownership built; native_tools may start/);
    assert.ok(received.indexOf("[ready]") < received.indexOf("library.rs: PASS"), received);
  } finally {
    process.stdout.write = write;
    rmSync(dir, { recursive: true, force: true });
  }
});

test("the probe is the manifest's heather asking the gate's store under the lane's images", () => {
  const manifest = [
    JSON.stringify({ reason: "compiler-artifact", executable: "/t/debug/deps/heather-1", profile: { test: true }, target: { name: "heather", kind: ["bin"] } }),
    JSON.stringify({ reason: "compiler-artifact", executable: "/t/debug/heather", profile: { test: false }, target: { name: "heather", kind: ["bin"] } }),
  ].join("\n");
  assert.equal(binaryOf(manifest, "heather"), "/t/debug/heather");
  assert.equal(binaryOf(manifest, "other"), null);
  const library = PREREQUISITES.get("library");
  assert.deepEqual(probeArgs(library, {}),
    ["check", "--cache-dir", "target/cli-check-images", "--unbuilt", "lib/native", "lib/_tests/native", "lib/lang/lexer", "lib/lang/ownership"]);
  assert.deepEqual(probeArgs(library, { HEATHER_SEMANTIC_IMAGES: "accept-stale" }).slice(3, 4), ["--accept-stale-images"]);
  // A shared cache directory moves the store the probe asks, as it moves the gate's.
  assert.deepEqual(probeArgs(library, { HEATHER_CACHE_DIR: "/lanes/base" }).slice(1, 3), ["--cache-dir", "/lanes/base/cli-check-images"]);
});

test("the wrapper's CPU line is summed and removed from the child's output", () => {
  const libtest = "test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.25s\n";
  const parsed = parseCpu(`${libtest}${CPU_MARKER} user=43.250 sys=1.500\n`);
  assert.equal(parsed.cpu, 44.75);
  assert.equal(parsed.output, libtest);
  assert.deepEqual(parseCpu(libtest), { cpu: null, output: libtest });
});

test("the limited wrapper reports CPU, keeps the exit code, and re-raises a signal", async () => {
  const plain = await collect(limitedCommand("bash", ["-c", "echo out; exit 3"]));
  assert.equal(plain.code, 3);
  assert.equal(plain.signal, null);
  const parsed = parseCpu(plain.output);
  assert.equal(typeof parsed.cpu, "number");
  assert.equal(parsed.output, "out\n");
  // A rail kill reaches the child as SIGKILL; the wrapper dies of the same
  // signal so the runner's `signal=SIGKILL` diagnosis is unchanged — and the
  // CPU the child burnt before the kill is still reported, which is the
  // number a rail kill wants on record.
  const killed = await collect(limitedCommand("bash", ["-c", "kill -9 $$"]));
  assert.equal(killed.signal, "SIGKILL");
  assert.equal(typeof parseCpu(killed.output).cpu, "number");
});

test("per-test times come from the pretty format and leave terse's shape behind", () => {
  assert.deepEqual(timedLibtestArgs(["--format", "terse", "--skip", "slow_acceptance"]),
    ["--format", "pretty", "-Z", "unstable-options", "--report-time", "--skip", "slow_acceptance"]);
  assert.deepEqual(timedLibtestArgs(["--skip", "x"]), ["--skip", "x"]);
  const text = "\nrunning 3 tests\ntest a::fast ... ok <0.013s>\ntest slow ... FAILED <2.500s>\n" +
    "test skipped ... ignored, needs furnace\ntest b has been running for over 60 seconds\n\nfailures:\n" +
    "test result: FAILED. 1 passed; 1 failed; 1 ignored; 0 measured; 0 filtered out; finished in 2.52s\n";
  const { tests, output } = parseTestTimes(text);
  assert.deepEqual(tests, [["a::fast", 0.013, "ok"], ["slow", 2.5, "FAILED"], ["skipped", null, "ignored"]]);
  assert.ok(!output.includes("a::fast") && output.includes("test slow ... FAILED") && output.includes("has been running"));
  assert.equal(parseResults(output).failed, 1);
});

test("the limited wrapper hands the child its extra environment", async () => {
  // Stable libtest honours -Z unstable-options only when the test binary's
  // own environment carries RUSTC_BOOTSTRAP; this checks the wrapper passes it.
  const run = await collect(limitedCommand("bash", ["-c", "echo $RUSTC_BOOTSTRAP"], { RUSTC_BOOTSTRAP: "1" }));
  assert.match(run.output, /^1$/m);
});

test("native tools and the library gate have bounded per-target CPU limits", async () => {
  assert.equal(cpuRail("native_tools"), 900);
  assert.equal(cpuRail("native_cat"), 900);
  assert.equal(cpuRail("library"), 1800);
  assert.equal(cpuRail("library_sweep"), 300);
  const run = await collect(limitedCommand("bash", ["-c", "ulimit -t"], {}, cpuRail("native_tools")));
  assert.match(run.output, /^900$/m);
  const plain = await collect(limitedCommand("bash", ["-c", "ulimit -t"]));
  assert.match(plain.output, /^300$/m);
});

test("a /proc stat line is read after the command name, whatever the name holds", () => {
  const fields = (ppid, utime, stime, start) =>
    `S ${ppid} 1 1 0 -1 4194304 100 0 0 0 ${utime} ${stime} 0 0 20 0 1 0 ${start} 1000 10`;
  assert.deepEqual(parseProcStat(`4242 (heather) ${fields(17, 2500, 120, 9001)}`),
    { ppid: 17, ticks: 2620, start: "9001", rssPages: 10 });
  assert.deepEqual(parseProcStat(`7 (a) (b c)) ${fields(3, 1, 2, 5)}`), { ppid: 3, ticks: 3, start: "5", rssPages: 10 });
  assert.equal(parseProcStat("garbage"), null);
});

test("the sampler keeps each process below a root by its own CPU, not its children's", () => {
  const proc = mkdtempSync(join(tmpdir(), "heather-proc-"));
  const put = (pid, name, ppid, ticks, start, argv) => {
    mkdirSync(join(proc, String(pid)), { recursive: true });
    writeFileSync(join(proc, String(pid), "stat"),
      `${pid} (${name}) S ${ppid} 1 1 0 -1 0 0 0 0 0 ${ticks} 0 0 0 20 0 1 0 ${start} 1000 10`);
    writeFileSync(join(proc, String(pid), "cmdline"), argv.join("\0") + "\0");
  };
  try {
    const sampler = new ProcessSampler({ proc, intervalMs: 60_000 });
    sampler.enabled = true;
    sampler.ticks = 100;
    put(10, "bash", 1, 1, 1, ["bash", "-c", "wrapper"]);
    put(11, "native_branches", 10, 200, 2, ["/t/native_branches-abc", "--format", "terse"]);
    put(12, "heather", 11, 25000, 3, ["/t/heather", "compile-x86", "examples/x86-native/branches.hthr", "nested_true", "-o", "x.s"]);
    put(20, "other", 1, 99999, 4, ["other"]);
    sampler.watch(10);
    // The child exits and its pid comes back as a different, cheap process:
    // both are kept, each with its own reading.
    rmSync(join(proc, "12"), { recursive: true });
    put(12, "heather", 11, 300, 7, ["/t/heather", "compile-x86", "examples/x86-native/branches.hthr", "nested_false"]);
    sampler.sample();
    const seen = sampler.stop(10);
    assert.equal(sampler.timer, null, "the last stop clears the timer");
    assert.deepEqual(seen.map((p) => [p.command, p.cpu, p.root]), [
      ["heather compile-x86 examples/x86-native/branches.hthr nested_true -o", 250, false],
      ["heather compile-x86 examples/x86-native/branches.hthr nested_false", 3, false],
      ["native_branches-abc --format terse", 2, false],
      ["bash -c wrapper", 0.01, true],
    ]);
    const run = { target: { name: "native_branches", label: "crates/cli/tests/native_branches.rs" }, processes: seen,
      code: 0, signal: null, wall: 1, cpu: 255, result: { resultLines: 1, passed: 1, failed: 0, ignored: 0 }, output: "ok\n" };
    assert.deepEqual(processesNearRail(run).map((p) => [p.cpu, p.rail]), [[250, 300]]);
    assert.match(completionMessage(run, 1, 1), /\n  \| process at 83% of its 300 s CPU rail: 250.0 CPU-s, heather compile-x86 .*nested_true/);
    // native_tools' children run under its 900 s rail, so 250 is no warning there.
    assert.deepEqual(processesNearRail({ ...run, target: { name: "native_tools" } }), []);
  } finally {
    rmSync(proc, { recursive: true, force: true });
  }
});

test("a target's spawned child is sampled as a process of its own", { skip: process.platform !== "linux" }, async () => {
  const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
  // A fixed CPU burst can finish between two /proc scans under load.
  // Keep working until the sampler observes the child. The runner's
  // ten-second wall limit still fails the test if sampling breaks.
  const dir = mkdtempSync(join(tmpdir(), "heather-sampled-"));
  const ack = join(dir, "sampled");
  const busy = "const fs = require('node:fs'); while (process.cpuUsage().user < 800000 || !fs.existsSync(process.argv[1])) { for (let i = 0; i < 100000; i++) {} }";
  class AcknowledgingSampler extends ProcessSampler {
    sample() {
      super.sample();
      for (const { seen } of this.roots.values()) {
        for (const p of seen.values()) {
          if (!p.root && p.command.includes("process.cpuUsage") && p.cpu >= 0.8) writeFileSync(ack, "");
        }
      }
    }
  }
  const targets = [{ label: "spawns.rs", name: "spawns", executable: "bash", args: ["-c",
    '"$2" -e "$3" "$4" && printf "%s\n" "$1"', "spawns", summary, process.execPath, busy, ack] }];
  const write = process.stdout.write;
  let runs;
  try {
    // Only the runner's own lines: the test reporter writes here too.
    process.stdout.write = function(chunk, ...args) {
      return /^\[(start|done )/.test(chunk.toString()) ? true : write.call(this, chunk, ...args);
    };
    runs = await runTargets(targets, 1, [], true, {}, null, 10, new AcknowledgingSampler({ intervalMs: 100 }));
  } finally {
    process.stdout.write = write;
    rmSync(dir, { recursive: true, force: true });
  }
  const [run] = runs;
  assert.match(run.output, /test result: ok/);
  const child = run.processes.find((p) => !p.root && p.command.includes("process.cpuUsage"));
  assert.ok(child && child.cpu >= 0.8, JSON.stringify(run.processes));
  assert.ok(run.processes.some((p) => p.root), "the wrapper itself is the root");
  assert.ok(run.cpu >= child.cpu - 0.2, "the target's sum covers its child");
});

test("suite daemon config scales across small, medium, and large hosts and respects opt-outs", () => {
  const cliTargets = [{ label: "crates/cli/tests/native_owned.rs" }];
  const elabOnly = [{ label: "crates/elab/tests/surface.rs" }];
  const thirtyFree = "MemTotal: 67108864 kB\nMemAvailable: 31457280 kB\n";
  const twentyFree = "MemTotal: 67108864 kB\nMemAvailable: 20971520 kB\n";
  const tenFree = "MemTotal: 15728640 kB\nMemAvailable: 10485760 kB\n";
  const sevenFree = "MemTotal: 12582912 kB\nMemAvailable: 7340032 kB\n";
  const fourFree = "MemTotal: 8388608 kB\nMemAvailable: 4194304 kB\n";
  // Large host (>=24 GiB free): 6 workers, 8 GiB reserve.
  const cfg = suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 8, meminfo: thirtyFree, env: {}, platform: "linux", suiteDecls: false });
  assert.deepEqual(cfg, { limitKib: 24 * 1024 * 1024, workers: 6, maxWorlds: 4, softRssMb: 7680, extraReserveKib: 8 * 1024 * 1024 });
  assert.equal(jobBounds("auto", thirtyFree, 16, "", "", cfg.extraReserveKib, 1024 * 1024).jobs, 8);
  // Medium host (16–24 GiB free): 4 workers, 6 GiB reserve.
  const medCfg = suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 6, meminfo: twentyFree, env: {}, platform: "linux", suiteDecls: false });
  assert.equal(medCfg.workers, 4);
  assert.equal(medCfg.maxWorlds, 4);
  assert.equal(jobBounds("auto", twentyFree, 16, "", "", medCfg.extraReserveKib, 1024 * 1024).jobs, 8);
  // Small / cloud host (6–16 GiB free, e.g. 4 cores / 15 GiB box with 10 GiB free):
  // One heavy worker, with three runner jobs so native tests can still overlap.
  const smallCfg = suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 3, meminfo: tenFree, env: {}, platform: "linux", suiteDecls: false });
  assert.equal(smallCfg.workers, 1);
  assert.equal(smallCfg.maxWorlds, 3);
  assert.ok(smallCfg.softRssMb >= 2560 && smallCfg.softRssMb <= 5120, String(smallCfg.softRssMb));
  assert.equal(jobBounds("auto", tenFree, 4, "", "", smallCfg.extraReserveKib, 1024 * 1024).jobs, 3);
  const tinyCfg = suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 3, meminfo: sevenFree, env: {}, platform: "linux", suiteDecls: false });
  assert.equal(tinyCfg.workers, 1);
  assert.equal(tinyCfg.maxWorlds, 3);
  // Simulation cap turns a 30 GiB host into a 10 GiB small host cleanly.
  const sim = parseSimHost({ HEATHER_SIM_CPUS: "4", HEATHER_SIM_AVAIL_GIB: "10" });
  assert.deepEqual(sim, { cpus: 4, availKib: 10 * 1024 * 1024, active: true });
  assert.equal(availableMemoryKib(thirtyFree, "", "", sim.availKib), 10 * 1024 * 1024);
  const simCfg = suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 3, meminfo: thirtyFree, env: {}, platform: "linux", suiteDecls: false, simAvailKib: sim.availKib });
  assert.deepEqual(simCfg, smallCfg);
  assert.equal(jobBounds("auto", thirtyFree, sim.cpus, "", "", simCfg.extraReserveKib, 1024 * 1024, sim.availKib).jobs, 3);
  // Below 6 GiB free or opt-outs: daemon stays off.
  assert.equal(suiteDaemonConfig({ heather: null, targets: cliTargets, jobs: 7, meminfo: thirtyFree, env: {}, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: elabOnly, jobs: 7, meminfo: thirtyFree, env: {}, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 7, meminfo: fourFree, env: {}, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 7, meminfo: thirtyFree, env: { HEATHER_NO_DAEMON: "1" }, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 7, meminfo: thirtyFree, env: { HEATHER_DAEMON: "off" }, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 7, meminfo: thirtyFree, env: { HEATHER_DAEMON_SOCKET: "/tmp/custom.sock" }, platform: "linux", suiteDecls: false }), null);
  assert.equal(suiteDaemonConfig({ heather: "/t/heather", targets: cliTargets, jobs: 7, meminfo: thirtyFree, env: {}, platform: "linux", suiteDecls: true }), null);
});

test("sampler tracks peak RSS per root and globally, and backpressure throttles concurrent spawns", async () => {
  const proc = mkdtempSync(join(tmpdir(), "heather-rss-"));
  const put = (pid, name, ppid, ticks, start, rssPages, argv) => {
    mkdirSync(join(proc, String(pid)), { recursive: true });
    writeFileSync(join(proc, String(pid), "stat"),
      `${pid} (${name}) S ${ppid} 1 1 0 -1 0 0 0 0 0 ${ticks} 0 0 0 20 0 1 0 ${start} 1000 ${rssPages}`);
    writeFileSync(join(proc, String(pid), "cmdline"), argv.join("\0") + "\0");
  };
  try {
    writeFileSync(join(proc, "meminfo"), "MemTotal: 67108864 kB\nMemAvailable: 20971520 kB\n");
    const sampler = new ProcessSampler({ proc, intervalMs: 60_000 });
    sampler.enabled = true;
    sampler.ticks = 100;
    sampler.pageKib = 4;
    put(10, "root", 1, 10, 1, 100, ["root"]);
    put(11, "child", 10, 20, 2, 250, ["child"]);
    sampler.watch(10);
    const stats = sampler.stopWithStats(10);
    assert.equal(stats.peakRssKib, 350 * 4);
    assert.equal(sampler.peakTotalRssKib, 350 * 4);
    assert.equal(sampler.minAvailKib, 20971520);
  } finally {
    rmSync(proc, { recursive: true, force: true });
  }

  // Dynamic backpressure: while blocked, only 1 target runs at a time.
  const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
  const targets = [1, 2].map((i) => ({
    label: `bp-${i}.rs`,
    name: `bp_${i}`,
    executable: "bash",
    args: ["-c", `sleep 0.05; printf "%s\\n" "$1"`, `bp_${i}`, summary],
  }));
  let maxSeenActive = 0;
  const write = process.stdout.write;
  try {
    process.stdout.write = function(chunk, ...args) {
      return /^\[(start|done |memory backpressure)/.test(chunk.toString()) ? true : write.call(this, chunk, ...args);
    };
    const runs = await runTargets(targets, 2, [], true, {}, null, 10, new ProcessSampler({ intervalMs: 60_000 }), (active) => {
      maxSeenActive = Math.max(maxSeenActive, active);
      return { ok: false, reason: "simulated low RAM" };
    });
    assert.equal(runs.length, 2);
    assert.equal(maxSeenActive, 1);
  } finally {
    process.stdout.write = write;
  }
});

test("run-history delta skips failed runs and formats wall/CPU/RSS changes", () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-hist-"));
  const file = join(dir, "test-run-history.tsv");
  writeFileSync(file, [
    "run\tgit_sha\tlane\twall_s\ttarget_sum_s\tcpu_s\tdaemon_cpu_s\tpassed\tfailed\tignored\tjobs\tdaemon_workers\tpeak_rss_mib\tdaemon_peak_rss_mib\tmin_avail_mib\toutcome",
    "2026-12-05T01:00:00Z\taaa1111\tfull\t60.00\t400.00\t250.0\t150.0\t4296\t0\t3\t7\t6\t8192.0\t7168.0\t30000.0",
    "2026-12-05T01:05:00Z\tbbb2222\tfull\t99.00\t500.00\t300.0\t200.0\t4290\t6\t3\t7\t6\t9000.0\t8000.0\t25000.0",
    "2026-12-05T01:10:00Z\tccc3333\tfast\t12.00\t40.00\t30.0\t0.0\t3000\t0\t3\t7\t0\t2048.0\t\t32000.0",
    "2026-12-05T02:00:00Z\tddd4444\tfull\t600\t600\t5.3\t\t0\t0\t1\t1\t0\t3277\t\t3.4",
    "2026-12-05T03:00:00Z\teee5555\tfull\t1800\t1800\t10\t\t99\t0\t1\t1\t0\t3277\t\t3.4\tincomplete",
  ].join("\n") + "\n");
  try {
    const prev = loadLastRunSummary(file, "full");
    assert.equal(prev.gitSha, "aaa1111");
    assert.equal(prev.wallSec, 60);
    const line = formatRunDelta({
      wallSec: 45,
      cpuSec: 240,
      daemonCpuSec: 120,
      peakRssMib: 6144,
      daemonPeakRssMib: 5120,
    }, prev);
    assert.match(line, /^vs prev full \(aaa1111\): wall -15\.0s \(-25%\), cpu -40\.0s \(-10%\), peak RSS -2\.00 GiB \(-25%\) \(daemon -2\.00 GiB \(-29%\)\)$/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("RSS history weights heavy targets and runTargets respects slot budgets", async () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-weight-"));
  const tsv = join(dir, "timings.tsv");
  writeFileSync(tsv, [
    "2026-12-05T01:00:00Z\t1.000\tlight.rs\t0.500\t120.0",
    "2026-12-05T01:00:00Z\t10.000\theavy.rs\t5.000\t970.0",
    "2026-12-05T01:00:00Z\t2.000\tlegacy.rs\t1.000",
  ].join("\n") + "\n");
  try {
    const rss = loadTargetRssHistory(tsv);
    assert.equal(rss.get("light.rs"), 120);
    assert.equal(rss.get("heavy.rs"), 970);
    assert.equal(rss.has("legacy.rs"), false);
    assert.equal(targetSlotWeight(rss.get("light.rs"), 12), 1);
    assert.equal(targetSlotWeight(rss.get("heavy.rs"), 12), 2);
    assert.equal(targetSlotWeight(1500, 12), 3);
    assert.equal(targetSlotWeight(1500, 12, true), 2);
    assert.equal(targetSlotWeight(1000, 12, true), 1);
    assert.equal(targetSlotWeight(1500, 3, true), 1);
    // On a 3-job host, non-daemon heavy targets cap at jobs - 1 = 2 so a light target still runs beside them.
    assert.equal(targetSlotWeight(1500, 3), 2);
    assert.equal(targetSlotWeight(1500, 2), 1);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  const summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s";
  const targets = [
    { label: "heavy-a.rs", name: "heavy_a", weight: 2, executable: "bash", args: ["-c", `sleep 0.05; printf "%s\\n" "$1"`, "a", summary] },
    { label: "heavy-b.rs", name: "heavy_b", weight: 2, executable: "bash", args: ["-c", `sleep 0.05; printf "%s\\n" "$1"`, "b", summary] },
  ];
  let maxConcurrent = 0;
  let current = 0;
  const write = process.stdout.write;
  try {
    process.stdout.write = function(chunk, ...args) {
      const s = chunk.toString();
      if (s.startsWith("[start ")) { current++; maxConcurrent = Math.max(maxConcurrent, current); return true; }
      if (s.startsWith("[done ")) { current--; return true; }
      return write.call(this, chunk, ...args);
    };
    const runs = await runTargets(targets, 3, [], true, {}, null, 10, new ProcessSampler({ intervalMs: 60_000 }));
    assert.equal(runs.length, 2);
    // With jobs=3 and two weight-2 targets, they cannot run simultaneously (2+2 > 3).
    assert.equal(maxConcurrent, 1);
  } finally {
    process.stdout.write = write;
  }
});

test("the exact suite has its own bounded deadline and still accepts explicit overrides", () => {
  assert.equal(suiteTimeoutSeconds({}, "full"), 14400);
  assert.equal(suiteTimeoutSeconds({ CLAUDE_CODE_REMOTE: "true" }, "full"), 14400);
  assert.equal(suiteTimeoutSeconds({ HEATHER_SUITE_TIMEOUT_SECS: "120" }, "full"), 120);
  assert.equal(suiteTimeoutSeconds({}, "pr"), 600);
  assert.equal(suiteTimeoutSeconds({}), 600);
  assert.equal(suiteTimeoutSeconds({ CLAUDE_CODE_REMOTE: "true" }), 1800);
  assert.equal(suiteTimeoutSeconds({ HEATHER_SUITE_TIMEOUT_SECS: "300" }), 300);
  assert.equal(suiteTimeoutSeconds({ HEATHER_SUITE_TIMEOUT_SECS: "0" }), null);
  assert.equal(suiteTimeoutSeconds({ HEATHER_SUITE_TIMEOUT_SECS: "off" }), null);
});

test("a killed zero-failure run stays incomplete in the summary and history", () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-incomplete-"));
  try {
    const executable = join(dir, "interrupted");
    writeFileSync(executable, "#!/bin/sh\nkill -TERM $$\n", { mode: 0o700 });
    const manifest = join(dir, "manifest");
    writeFileSync(manifest, JSON.stringify({
      reason: "compiler-artifact", profile: { test: true }, executable,
      package_id: "test", target: { name: "interrupted", kind: ["test"], src_path: "tests/interrupted.rs" },
    }));
    const docs = join(dir, "docs");
    writeFileSync(docs, "");
    const runner = fileURLToPath(new URL("./run-test-targets.mjs", import.meta.url));
    const run = spawnSync(process.execPath, [runner, "--manifest", manifest, "--jobs", "1",
      "--timings", join(dir, "test-target-timings-full.tsv"), "--doc-packages", docs], {
      cwd: dir, encoding: "utf8", timeout: 15000,
      env: { ...process.env, HEATHER_TEST_START_SHA: "abc123", HEATHER_SUITE_TIMEOUT_SECS: "" },
    });
    assert.equal(run.status, 1, run.stderr);
    assert.match(run.stdout, /suite deadline \(full\): 14400s/);
    assert.match(run.stdout, /== suite: INCOMPLETE .*0 failed/);
    const history = join(dir, "test-run-history.tsv");
    assert.match(readFileSync(history, "utf8"), /\tabc123\tfull\t.*\tincomplete\n/);
    assert.equal(loadLastRunSummary(history, "full"), null);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("runTargets aborts active and pending targets when the suite wall-clock ceiling expires", async () => {
  const dir = mkdtempSync(join(tmpdir(), "heather-suite-timeout-"));
  const sleepScript = join(dir, "slow.sh");
  writeFileSync(sleepScript, "#!/usr/bin/env bash\nsleep 30\n", { mode: 0o755 });
  const write = process.stdout.write;
  let captured = "";
  process.stdout.write = function (chunk, ...args) {
    const s = String(chunk);
    captured += s;
    if (s.startsWith("[")) return true;
    return write.call(this, chunk, ...args);
  };
  try {
    const targets = [
      { executable: sleepScript, name: "slow_a", label: "slow_a", exclusive: false, weight: 1 },
      { executable: sleepScript, name: "slow_b", label: "slow_b", exclusive: false, weight: 1 },
    ];
    const started = Date.now();
    const runs = await runTargets(targets, 1, [], true, {}, null, 5, new ProcessSampler({ enabled: false }), null, Infinity, 0.3);
    const elapsedMs = Date.now() - started;
    assert.ok(elapsedMs < 5000, `expected quick abort after timeout, took ${elapsedMs}ms`);
    assert.equal(runs.length, 1, "second target should stay unstarted");
    assert.ok(captured.includes("suite timeout:"), "timeout banner should be logged");
    assert.ok(captured.includes("slow_a"), "active target should be named in timeout banner");
  } finally {
    process.stdout.write = write;
    rmSync(dir, { recursive: true, force: true });
  }
});

test("losing the daemon kills active groups and cancels queued work even with keep-going", async () => {
  const failure = new AbortController();
  const targets = ["running", "queued"].map((name) => ({
    name, label: name, executable: "bash", args: ["-c", "sleep 15"], usesDaemon: true,
  }));
  const start = () => runTargets(targets, 1, [], true, {}, null, 5,
    new ProcessSampler({ enabled: false }), null, Infinity, 4, failure);
  const write = process.stdout.write;
  let received = "";
  process.stdout.write = function (chunk, ...args) {
    if (!String(chunk).startsWith("[")) return write.call(this, chunk, ...args);
    received += chunk;
    return true;
  };
  try {
    const active = start();
    failure.abort("suite daemon lost");
    const runs = await active;
    assert.equal(runs.length, 1);
    assert.equal(runs[0].signal, "SIGKILL");
    assert.match(received, /suite daemon lost; 0\/2 done, 1 unstarted, killing 1 active: running/);
    assert.deepEqual(await start(), [], "no fallback run if it died during startup");
  } finally {
    process.stdout.write = write;
  }
});

test("the last slot prefers ready local work to another waiting daemon client", async () => {
  const targets = ["client1", "client2", "client3", "local"].map((name) => ({
    name, label: name, executable: "bash", usesDaemon: name !== "local",
    args: ["-c", "echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s'"],
  }));
  const starts = [];
  const write = process.stdout.write;
  process.stdout.write = function (chunk, ...args) {
    if (String(chunk).startsWith("[start ")) starts.push(chunk.trim().split(" ").at(-1));
    return String(chunk).startsWith("[") ? true : write.call(this, chunk, ...args);
  };
  try {
    await runTargets(targets, 3, [], true, {}, null, 5, new ProcessSampler({ enabled: false }));
    assert.deepEqual(starts, ["client1", "client2", "local", "client3"]);
  } finally {
    process.stdout.write = write;
  }
});

test("a warm file cache does not consume the suite's worker budget", () => {
  const stat = "inactive_file 7000\nfile_dirty 400\nfile_writeback 100\nactive_file 2000\n";
  assert.equal(cgroupWorkingSet("10000\n", stat), "3500");
  assert.equal(cgroupWorkingSet("10000", "inactive_file 7000\n"), "10000");
  assert.equal(cgroupWorkingSet("100", stat), "100");
  assert.equal(cgroupWorkingSet("", stat), "");
});
