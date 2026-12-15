//! Integration tests for `heather obj sim` / `heather sim-obj`
//! (Rung 3 Phase B full `M_full(θ)` OoO + cache + MSHR + branch-predictor simulator).
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn heather() -> PathBuf { PathBuf::from(env!("CARGO_BIN_EXE_heather")) }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/perf-sim-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn assemble(s_path: &Path, o_path: &Path) {
    let out = Command::new("as")
        .arg(s_path)
        .arg("-o")
        .arg(o_path)
        .output()
        .expect("GNU `as` should be available");
    assert!(out.status.success(), "as failed: {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn perf_sim_runs_heather_kernels_and_reports_counters() {
    let dir = scratch("heather-kernels");

    // 1. `eytzinger_lower_bound.s` on L1-resident tree with `--hotspots` and `--json`.
    let eytz_o = dir.join("eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--workload", "eytzinger:1023",
            "--queries", "128",
            "--cpu", "zen3",
            "--hotspots",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("perf-sim: eytzinger_lower_bound"), "stdout:\n{stdout}");
    assert!(stdout.contains("top dynamic PC hotspots:"), "stdout:\n{stdout}");
    assert!(stdout.contains("adc"), "expected branchless carry-flag adc hotspot:\n{stdout}");

    // 2. `sparse_has.s` with `--profile-file profiles/llvm/alderlake.json --json`.
    let sparse_o = dir.join("sparse.o");
    assemble(&root().join("crates/linked/generated/sparse_has.s"), &sparse_o);
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "sim-obj", sparse_o.to_str().unwrap(), "sparse_has",
            "--workload", "sparse:1024",
            "--queries", "128",
            "--profile-file", root().join("profiles/llvm/alderlake.json").to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let json = String::from_utf8_lossy(&out.stdout);
    assert!(json.contains("\"schema\": \"heather.perf.sim.v1\""), "json:\n{json}");
    assert!(json.contains("\"profile\": \"alderlake\""), "json:\n{json}");
    assert!(json.contains("\"calls\": 128"), "json:\n{json}");

    // 3. `uf_find.s` concrete pointer-chasing + path-compression writeback simulation.
    let uf_o = dir.join("uf.o");
    assemble(&root().join("crates/linked/generated/uf_find.s"), &uf_o);
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", uf_o.to_str().unwrap(), "uf_find",
            "--workload", "uf:256",
            "--queries", "64",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let uf_out = String::from_utf8_lossy(&out.stdout);
    assert!(uf_out.contains("perf-sim: uf_find"), "stdout:\n{uf_out}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_sim_reproduces_l1_to_l3_speculative_mlp_crossover_against_gcc() {
    let dir = scratch("eytz-crossover");
    let c_branchy = dir.join("branchy.c");
    let c_branchless = dir.join("branchless.c");
    let gcc_branchy_o = dir.join("gcc_branchy.o");
    let gcc_branchless_o = dir.join("gcc_branchless.o");
    // Compare three variants across L1 (8 KiB), L2 (128 KiB), and L3 (4 MiB):
    // 1. Unprefetched branchless GCC (`-O3`): wins L1 & L2 over branchy GCC,
    //    but loses L3 to branchy GCC's speculative MLP (crossover theorem).
    // 2. Branchy GCC (`-O2 -fno-if-conversion -fno-if-conversion2`): flips
    //    ahead of unprefetched branchless GCC in L3 via speculative MLP.
    // 3. Verified Heather `eytzinger_lower_bound.s` (`setb` + `prefetcht0`):
    //    beats branchy GCC across all three tiers, restoring strict L3
    //    dominance via software tree-stride prefetching.
    std::fs::write(&c_branchy, r#"
#include <stdint.h>
uint64_t gcc_eytzinger_branchy(const uint64_t *a, uint64_t a_len, uint64_t x) {
    if (a_len <= 1) return 0;
    uint64_t k = 1;
    while (k < a_len) {
        if (a[k] < x) {
            k = (k << 1) + 1;
        } else {
            k = k << 1;
        }
    }
    uint64_t shift = (uint64_t)__builtin_ctzll(~k) + 1;
    return shift < 64 ? (k >> shift) : 0;
}
"#).unwrap();
    std::fs::write(&c_branchless, r#"
#include <stdint.h>
uint64_t gcc_eytzinger_branchless(const uint64_t *a, uint64_t a_len, uint64_t x) {
    if (a_len <= 1) return 0;
    uint64_t k = 1;
    while (k < a_len) {
        k = (k << 1) + (uint64_t)(a[k] < x);
    }
    uint64_t shift = (uint64_t)__builtin_ctzll(~k) + 1;
    return shift < 64 ? (k >> shift) : 0;
}
"#).unwrap();
    let cc1 = Command::new("gcc")
        .args([
            "-O2", "-fno-if-conversion", "-fno-if-conversion2",
            "-mpopcnt", "-mbmi", "-c", c_branchy.to_str().unwrap(), "-o", gcc_branchy_o.to_str().unwrap(),
        ])
        .output();
    let Ok(cc1) = cc1 else { return; };
    if !cc1.status.success() { return; }
    let cc2 = Command::new("gcc")
        .args([
            "-O3", "-mpopcnt", "-mbmi", "-c", c_branchless.to_str().unwrap(), "-o", gcc_branchless_o.to_str().unwrap(),
        ])
        .output();
    let Ok(cc2) = cc2 else { return; };
    if !cc2.status.success() { return; }

    let eytz_o = dir.join("eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    // Run L1 (8 KiB), L2 (128 KiB), and L3 (4 MiB) sweeps under calibrated Zen 3 profile parameters.
    let prof = dir.join("zen3_cal.json");
    std::fs::write(&prof, r#"{
        "name": "zen3-cal",
        "load_l1_lat": 4,
        "load_l2_lat": 12,
        "load_l3_lat": 45,
        "branch_mispredict_cost": 17
    }"#).unwrap();

    // (A) Unprefetched branchless GCC vs branchy GCC: L1/L2 branchless win -> L3 speculative-MLP flip.
    let out_gcc = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim",
            gcc_branchless_o.to_str().unwrap(), "gcc_eytzinger_branchless",
            "--workload", "eytzinger-sweep",
            "--queries", "256",
            "--profile-file", prof.to_str().unwrap(),
            "--compare", gcc_branchy_o.to_str().unwrap(),
            "--compare-symbol", "gcc_eytzinger_branchy",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_gcc.status.success(), "stderr: {}", String::from_utf8_lossy(&out_gcc.stderr));
    let stderr_gcc = String::from_utf8_lossy(&out_gcc.stderr);
    assert!(!stderr_gcc.contains("checksum mismatch"), "GCC variants must agree bit-for-bit:\n{stderr_gcc}");
    let json_gcc = String::from_utf8_lossy(&out_gcc.stdout);
    let cycs_gcc: Vec<f64> = json_gcc
        .lines()
        .filter_map(|l| l.trim().strip_prefix("\"cycles_per_call\": "))
        .map(|rest| rest.trim_end_matches(',').parse::<f64>().unwrap())
        .collect();
    assert_eq!(cycs_gcc.len(), 6, "expected 3 workloads x 2 binaries, got {cycs_gcc:?}\n{json_gcc}");
    let (bl_l1, br_l1, bl_l2, br_l2, bl_l3, br_l3) =
        (cycs_gcc[0], cycs_gcc[1], cycs_gcc[2], cycs_gcc[3], cycs_gcc[4], cycs_gcc[5]);
    assert!(br_l1 > bl_l1 * 1.2, "expected branchless GCC win in L1: branchless={bl_l1}, branchy={br_l1}");
    assert!(br_l2 > bl_l2 * 1.05, "expected branchless GCC win in L2: branchless={bl_l2}, branchy={br_l2}");
    assert!(br_l3 < bl_l3, "expected speculative-MLP crossover in L3: branchless={bl_l3}, branchy={br_l3}");

    // (B) Verified Heather (`setb` + `prefetcht0`) vs branchy GCC: restores strict dominance in L1, L2, AND L3!
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim",
            eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--workload", "eytzinger-sweep",
            "--queries", "256",
            "--profile-file", prof.to_str().unwrap(),
            "--compare", gcc_branchy_o.to_str().unwrap(),
            "--compare-symbol", "gcc_eytzinger_branchy",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("checksum mismatch"), "Heather & GCC must agree bit-for-bit:\n{stderr}");

    let json = String::from_utf8_lossy(&out.stdout);
    let cycs: Vec<f64> = json
        .lines()
        .filter_map(|l| l.trim().strip_prefix("\"cycles_per_call\": "))
        .map(|rest| rest.trim_end_matches(',').parse::<f64>().unwrap())
        .collect();
    assert_eq!(cycs.len(), 6, "expected 3 workloads x 2 binaries, got {cycs:?}\n{json}");
    let (h_l1, g_l1, h_l2, g_l2, h_l3, g_l3) = (cycs[0], cycs[1], cycs[2], cycs[3], cycs[4], cycs[5]);

    assert!(g_l1 > h_l1 * 1.2, "expected prefetched branchless Heather win in L1: heather={h_l1}, gcc_branchy={g_l1}");
    assert!(g_l2 > h_l2 * 1.2, "expected prefetched branchless Heather win in L2: heather={h_l2}, gcc_branchy={g_l2}");
    assert!(g_l3 > h_l3 * 1.5, "expected verified PREFETCHT0 Heather to beat branchy GCC in L3: heather={h_l3}, gcc_branchy={g_l3}");

    let _ = std::fs::remove_dir_all(&dir);
}

fn parse_json_f64(json: &str, key: &str) -> f64 {
    let prefix = format!("\"{key}\": ");
    json.lines()
        .find_map(|l| l.trim().strip_prefix(&prefix))
        .map(|rest| rest.trim_end_matches(',').parse::<f64>().unwrap())
        .unwrap_or_else(|| panic!("missing JSON key `{key}` in:\n{json}"))
}

fn parse_json_u64(json: &str, key: &str) -> u64 {
    let prefix = format!("\"{key}\": ");
    json.lines()
        .find_map(|l| l.trim().strip_prefix(&prefix))
        .map(|rest| rest.trim_end_matches(',').parse::<u64>().unwrap())
        .unwrap_or_else(|| panic!("missing JSON key `{key}` in:\n{json}"))
}

#[test]
fn perf_sim_runs_swiss_and_swiss_miss_workloads() {
    let dir = scratch("swiss-workloads");
    let swiss_o = dir.join("swiss_flat_get_or.o");
    assemble(&root().join("crates/linked/generated/swiss_flat_get_or.s"), &swiss_o);

    // 1. `swiss:1024` (75% load, all present keys)
    let hit_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", swiss_o.to_str().unwrap(), "swiss_flat_get_or",
            "--workload", "swiss:1024",
            "--queries", "128",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(hit_out.status.success(), "stderr: {}", String::from_utf8_lossy(&hit_out.stderr));
    let hit_json = String::from_utf8_lossy(&hit_out.stdout);
    assert!(hit_json.contains("\"workload\": \"swiss(cap=1024)\""), "json:\n{hit_json}");
    assert_eq!(parse_json_u64(&hit_json, "calls"), 128);
    let hit_cyc = parse_json_f64(&hit_json, "cycles_per_call");
    let hit_ins = parse_json_f64(&hit_json, "insns_per_call");
    assert!(hit_cyc > 20.0 && hit_cyc < 80.0, "unexpected swiss:1024 cycles/call={hit_cyc}\n{hit_json}");
    assert!(hit_ins > 70.0 && hit_ins < 150.0, "unexpected swiss:1024 insns/call={hit_ins}\n{hit_json}");
    let hit_ck = parse_json_u64(&hit_json, "checksum");
    let all_fallback = 128u64.wrapping_mul(0xdead_beef);
    assert_ne!(hit_ck, all_fallback, "swiss:1024 hit queries should return mapped values, not fallback");

    // 2. `swiss-miss:1024` (75% load, all absent keys -> every call returns fallback 0xdeadbeef)
    let miss_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", swiss_o.to_str().unwrap(), "swiss_flat_get_or",
            "--workload", "swiss-miss:1024",
            "--queries", "128",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(miss_out.status.success(), "stderr: {}", String::from_utf8_lossy(&miss_out.stderr));
    let miss_json = String::from_utf8_lossy(&miss_out.stdout);
    assert!(miss_json.contains("\"workload\": \"swiss-miss(cap=1024)\""), "json:\n{miss_json}");
    assert_eq!(parse_json_u64(&miss_json, "calls"), 128);
    assert_eq!(
        parse_json_u64(&miss_json, "checksum"),
        all_fallback,
        "every swiss-miss query must return fallback 0xdeadbeef:\n{miss_json}"
    );

    // 3. `--workload auto` selects `swiss(cap=1024)` for `swiss_flat_get_or`.
    let auto_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", swiss_o.to_str().unwrap(), "swiss_flat_get_or",
            "--queries", "64",
        ])
        .output()
        .unwrap();
    assert!(auto_out.status.success(), "stderr: {}", String::from_utf8_lossy(&auto_out.stderr));
    let auto_stdout = String::from_utf8_lossy(&auto_out.stdout);
    assert!(auto_stdout.contains("workload=swiss(cap=1024)"), "stdout:\n{auto_stdout}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_sim_fixed_depth_loop_predictor_and_push_mem_prefetch() {
    let dir = scratch("loop-pred-and-isa");

    // 1. Fixed-depth top-tested loop (`eytzinger:1023`, 10 iters/call):
    //    Zen 3-style polarity-aware loop predictor eliminates exit mispredicts (~0.00/call).
    let eytz_o = dir.join("eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--workload", "eytzinger:1023",
            "--queries", "256",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let json = String::from_utf8_lossy(&out.stdout);
    let brm = parse_json_f64(&json, "branch_misses_per_call");
    assert!(brm < 0.05, "expected ~0.00 loop-exit br_miss/call on eytzinger:1023, got {brm}\n{json}");

    // 2. `ff /6` (`push qword ptr [rsp + 8]`) old-RSP semantics + `0f 18 /1` (`prefetcht0 [mem]`)
    //    non-faulting L1 prefetch into cache model.
    let probe_s = dir.join("push_pref.s");
    let probe_o = dir.join("push_pref.o");
    std::fs::write(&probe_s, r#"
	.intel_syntax noprefix
	.text
	.globl scan_push_pref
	.type scan_push_pref, @function
scan_push_pref:
	sub rsp, 16
	mov qword ptr [rsp + 8], 0x1234
	push qword ptr [rsp + 8]
	pop rax
	add rsp, 16
	xor r8, r8
	prefetcht0 [rdi]
	prefetcht0 [rsi + 0x100000]
.Lloop:
	cmp r8, rsi
	jae .Ldone
	lea r9, [r8 + 256]
	prefetcht0 [rdi + r9*1]
	movzx rcx, byte ptr [rdi + r8*1]
	add rax, rcx
	add r8, 64
	jmp .Lloop
.Ldone:
	ret
	.size scan_push_pref, .-scan_push_pref
	.att_syntax prefix
"#).unwrap();
    assemble(&probe_s, &probe_o);

    let probe_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", probe_o.to_str().unwrap(), "scan_push_pref",
            "--workload", "scan:65536",
            "--queries", "4",
            "--cpu", "zen3",
            "--hotspots",
        ])
        .output()
        .unwrap();
    assert!(probe_out.status.success(), "stderr: {}", String::from_utf8_lossy(&probe_out.stderr));
    let probe_stdout = String::from_utf8_lossy(&probe_out.stdout);
    assert!(probe_stdout.contains("perf-sim: scan_push_pref"), "stdout:\n{probe_stdout}");
    assert!(!probe_stdout.contains("pref=0/0 useful"), "expected prefetcht0 to issue L1 prefetches:\n{probe_stdout}");

    // Also verify exact old-RSP value pushed by `push qword ptr [rsp + 8]` via `--json` checksum:
    // 4 calls * (0x1234 + sum of 1024 sampled bytes).
    let probe_json_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", probe_o.to_str().unwrap(), "scan_push_pref",
            "--workload", "scan:65536",
            "--queries", "4",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(probe_json_out.status.success(), "stderr: {}", String::from_utf8_lossy(&probe_json_out.stderr));
    let probe_json = String::from_utf8_lossy(&probe_json_out.stdout);
    let mut expected_one = 0x1234u64;
    for off in (0usize..65536).step_by(64) {
        expected_one += if off % 37 == 0 { b'\n' as u64 } else { b'a' as u64 };
    }
    assert_eq!(parse_json_u64(&probe_json, "checksum"), expected_one * 4, "json:\n{probe_json}");

    // 3. Shimmed leaf kernel vs unshimmed leaf kernel: realistic stack/call/ret modeling.
    let sparse_o = dir.join("sparse.o");
    assemble(&root().join("crates/linked/generated/sparse_has.s"), &sparse_o);
    let shimmed_s = dir.join("sparse_shimmed.s");
    let shimmed_o = dir.join("sparse_shimmed.o");
    let orig_s = std::fs::read_to_string(root().join("crates/linked/generated/sparse_has.s")).unwrap();
    let patched_s = orig_s.replace(
        "sparse_has:\n.Lsparse_has_program:\n.Lsparse_has_entry:",
        "sparse_has:\n\tpush rbp\n\tpush rbx\n\tpush r12\n\tpush r13\n\tpush r14\n\tpush r15\n\tmovabs rax, 1048576\n\tmov rbp, rsp\n\tsub rbp, rax\n\tcall .Lsparse_has_entry\n\tpop r15\n\tpop r14\n\tpop r13\n\tpop r12\n\tpop rbx\n\tpop rbp\n\tret\n\t.p2align 4\n.Lsparse_has_program:\n.Lsparse_has_entry:",
    );
    std::fs::write(&shimmed_s, patched_s).unwrap();
    assemble(&shimmed_s, &shimmed_o);

    let unshimmed_out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "sim", sparse_o.to_str().unwrap(), "sparse_has", "--workload", "sparse:4096", "--queries", "256", "--json"])
        .output()
        .unwrap();
    let shimmed_out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "sim", shimmed_o.to_str().unwrap(), "sparse_has", "--workload", "sparse:4096", "--queries", "256", "--json"])
        .output()
        .unwrap();
    assert!(unshimmed_out.status.success());
    assert!(shimmed_out.status.success());
    let u_json = String::from_utf8_lossy(&unshimmed_out.stdout);
    let s_json = String::from_utf8_lossy(&shimmed_out.stdout);
    assert_eq!(parse_json_u64(&u_json, "checksum"), parse_json_u64(&s_json, "checksum"));
    let u_cyc = parse_json_f64(&u_json, "cycles_per_call");
    let s_cyc = parse_json_f64(&s_json, "cycles_per_call");
    let s_ins = parse_json_f64(&s_json, "insns_per_call");
    assert!(s_cyc > u_cyc, "shimmed leaf kernel ({s_cyc}) must cost more than unshimmed ({u_cyc})");
    assert!(s_ins / s_cyc < 2.5, "shimmed IPC should be realistic (< 2.5), got {:.2}", s_ins / s_cyc);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_sim_separates_sw_prefetch_fills_from_demand_l1d_misses() {
    let dir = scratch("prefetch-vs-demand");

    // 1. Verified Heather `eytzinger_lower_bound.s` (`prefetcht0`) on L3 tree (`eytzinger:65535`):
    //    software prefetches bring lines into L1 before demand loads arrive, so
    //    `l1d_prefetch_fills > 0`, `l1d_total_fills == l1d_demand_misses + l1d_prefetch_fills`,
    //    and software-prefetch fills represent a large share of total L1D fills.
    let eytz_o = dir.join("eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);
    let out_json = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--workload", "eytzinger:65535",
            "--queries", "128",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_json.status.success(), "stderr: {}", String::from_utf8_lossy(&out_json.stderr));
    let json = String::from_utf8_lossy(&out_json.stdout);
    let dem = parse_json_u64(&json, "l1d_demand_misses");
    let swpf = parse_json_u64(&json, "l1d_prefetch_fills");
    let tot = parse_json_u64(&json, "l1d_total_fills");
    assert_eq!(tot, dem + swpf, "total fills must equal demand + sw_prefetch:\n{json}");
    assert!(swpf > 100, "expected substantial software-prefetch L1D fills on L3 eytzinger, got swpf={swpf}:\n{json}");
    assert!(swpf > dem, "expected prefetcht0 fills ({swpf}) to exceed demand misses ({dem}) on eytzinger:\n{json}");
    let dem_pc = parse_json_f64(&json, "l1d_demand_misses_per_call");
    let swpf_pc = parse_json_f64(&json, "l1d_prefetch_fills_per_call");
    let tot_pc = parse_json_f64(&json, "l1d_total_fills_per_call");
    assert!(((dem_pc + swpf_pc) - tot_pc).abs() < 0.01, "per-call sum mismatch:\n{json}");

    // Human table surfaces demand, sw-prefetch, total fills, and splits.
    let out_txt = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--workload", "eytzinger:65535",
            "--queries", "64",
            "--cpu", "zen3",
        ])
        .output()
        .unwrap();
    assert!(out_txt.status.success());
    let txt = String::from_utf8_lossy(&out_txt.stdout);
    assert!(txt.contains("L1_dem="), "stdout:\n{txt}");
    assert!(txt.contains("L1_swpf="), "stdout:\n{txt}");
    assert!(txt.contains("L1_fill="), "stdout:\n{txt}");
    assert!(txt.contains("splits=0"), "aligned eytzinger must have 0 splits:\n{txt}");

    // 2. Unprefetched cold-L1 scan (64 KiB > 32 KiB L1D) with HW prefetcher off:
    //    `l1d_prefetch_fills == 0` and `l1d_demand_misses == l1d_total_fills > 0`.
    let no_pref_s = dir.join("scan_nopref.s");
    let no_pref_o = dir.join("scan_nopref.o");
    std::fs::write(&no_pref_s, r#"
	.intel_syntax noprefix
	.text
	.globl scan_nopref
	.type scan_nopref, @function
scan_nopref:
	xor rax, rax
	xor r8, r8
.Lloop:
	cmp r8, rsi
	jae .Ldone
	movzx rcx, byte ptr [rdi + r8*1]
	add rax, rcx
	add r8, 64
	jmp .Lloop
.Ldone:
	ret
	.size scan_nopref, .-scan_nopref
	.att_syntax prefix
"#).unwrap();
    assemble(&no_pref_s, &no_pref_o);
    let prof_no_hwpf = dir.join("no_hwpf.json");
    std::fs::write(&prof_no_hwpf, r#"{"name": "zen3-nohwpf", "prefetch_depth": 0}"#).unwrap();
    let out_np = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", no_pref_o.to_str().unwrap(), "scan_nopref",
            "--workload", "scan:65536",
            "--queries", "4",
            "--profile-file", prof_no_hwpf.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_np.status.success(), "stderr: {}", String::from_utf8_lossy(&out_np.stderr));
    let np_json = String::from_utf8_lossy(&out_np.stdout);
    let np_dem = parse_json_u64(&np_json, "l1d_demand_misses");
    let np_pf = parse_json_u64(&np_json, "l1d_prefetch_fills");
    let np_tot = parse_json_u64(&np_json, "l1d_total_fills");
    assert_eq!(np_pf, 0, "unprefetched kernel must have 0 sw prefetch fills:\n{np_json}");
    assert!(np_dem > 0, "64 KiB scan must incur L1D demand misses:\n{np_json}");
    assert_eq!(np_tot, np_dem, "total fills must equal demand misses without sw prefetch:\n{np_json}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_sim_models_64b_split_loads_and_stores() {
    let dir = scratch("split-64b");

    // Two kernels with identical instruction counts & dependency chains over a 4 KiB L1-resident buffer:
    //   - `scan_aligned_rw`: 8-byte load + store at offset `r8` (0 mod 64 -> 0 splits)
    //   - `scan_split_rw`:   8-byte load + store at offset `r8 + 60` (60 + 8 = 68 > 64 -> every load & store splits!)
    let aligned_s = dir.join("aligned_rw.s");
    let aligned_o = dir.join("aligned_rw.o");
    std::fs::write(&aligned_s, r#"
	.intel_syntax noprefix
	.text
	.globl scan_aligned_rw
	.type scan_aligned_rw, @function
scan_aligned_rw:
	xor rax, rax
	xor r8, r8
	sub rsi, 128
.Lloop:
	cmp r8, rsi
	jae .Ldone
	mov rcx, qword ptr [rdi + r8*1]
	add rax, rcx
	mov qword ptr [rdi + r8*1], rcx
	add r8, 64
	jmp .Lloop
.Ldone:
	ret
	.size scan_aligned_rw, .-scan_aligned_rw
	.att_syntax prefix
"#).unwrap();
    let split_s = dir.join("split_rw.s");
    let split_o = dir.join("split_rw.o");
    std::fs::write(&split_s, r#"
	.intel_syntax noprefix
	.text
	.globl scan_split_rw
	.type scan_split_rw, @function
scan_split_rw:
	xor rax, rax
	xor r8, r8
	sub rsi, 128
.Lloop:
	cmp r8, rsi
	jae .Ldone
	mov rcx, qword ptr [rdi + r8*1 + 60]
	add rax, rcx
	mov qword ptr [rdi + r8*1 + 60], rcx
	add r8, 64
	jmp .Lloop
.Ldone:
	ret
	.size scan_split_rw, .-scan_split_rw
	.att_syntax prefix
"#).unwrap();
    assemble(&aligned_s, &aligned_o);
    assemble(&split_s, &split_o);

    let out_al = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", aligned_o.to_str().unwrap(), "scan_aligned_rw",
            "--workload", "scan:4096",
            "--queries", "4",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    let out_sp = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", split_o.to_str().unwrap(), "scan_split_rw",
            "--workload", "scan:4096",
            "--queries", "4",
            "--cpu", "zen3",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_al.status.success(), "stderr: {}", String::from_utf8_lossy(&out_al.stderr));
    assert!(out_sp.status.success(), "stderr: {}", String::from_utf8_lossy(&out_sp.stderr));

    let al_json = String::from_utf8_lossy(&out_al.stdout);
    let sp_json = String::from_utf8_lossy(&out_sp.stdout);
    assert_eq!(parse_json_u64(&al_json, "line_splits"), 0, "aligned accesses must have 0 splits:\n{al_json}");
    // (4096 - 128) / 64 = 62 iterations * 2 accesses (load + store) * 4 calls = 496 splits!
    assert_eq!(parse_json_u64(&sp_json, "line_splits"), 496, "expected 496 64B splits:\n{sp_json}");
    let al_cyc = parse_json_f64(&al_json, "cycles_per_call");
    let sp_cyc = parse_json_f64(&sp_json, "cycles_per_call");
    assert!(sp_cyc > al_cyc, "64B split accesses ({sp_cyc}) must cost more cycles than aligned ({al_cyc})");

    // Verify CPU-profile parameterization (`split_access_lat`): 10-cycle penalty > 1-cycle penalty.
    let prof_lo = dir.join("split_lo.json");
    let prof_hi = dir.join("split_hi.json");
    std::fs::write(&prof_lo, r#"{"name": "zen3-sp1", "split_access_lat": 1}"#).unwrap();
    std::fs::write(&prof_hi, r#"{"name": "zen3-sp10", "split_access_lat": 10}"#).unwrap();
    let out_lo = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", split_o.to_str().unwrap(), "scan_split_rw",
            "--workload", "scan:4096",
            "--queries", "4",
            "--profile-file", prof_lo.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    let out_hi = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "sim", split_o.to_str().unwrap(), "scan_split_rw",
            "--workload", "scan:4096",
            "--queries", "4",
            "--profile-file", prof_hi.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_lo.status.success());
    assert!(out_hi.status.success());
    let cyc_lo = parse_json_f64(&String::from_utf8_lossy(&out_lo.stdout), "cycles_per_call");
    let cyc_hi = parse_json_f64(&String::from_utf8_lossy(&out_hi.stdout), "cycles_per_call");
    assert!(cyc_hi > cyc_lo, "higher split_access_lat ({cyc_hi}) must increase simulated cycles over lower ({cyc_lo})");

    let _ = std::fs::remove_dir_all(&dir);
}
