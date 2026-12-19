//! Integration tests for `heather obj perf` / `heather perf-obj`
//! (docs/native/performance-models-design.md §3, §6.6, §7).
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn heather() -> PathBuf { PathBuf::from(env!("CARGO_BIN_EXE_heather")) }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/perf-obj-{name}-{}-{nonce}", std::process::id()));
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
fn perf_obj_analyzes_heather_compiled_kernels() {
    let dir = scratch("heather-kernels");

    // 1. `sparse_has.s`: 100% decoded, loop-free.
    let sparse_o = dir.join("sparse_has.o");
    assemble(&root().join("crates/linked/generated/sparse_has.s"), &sparse_o);
    let out = Command::new(heather())
        .args(["obj", "perf", sparse_o.to_str().unwrap(), "sparse_has", "--cpu", "zen3", "--blocks"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("coverage:     full"), "expected full coverage:\n{stdout}");
    assert!(stdout.contains("basic blocks ("), "expected basic-block dump:\n{stdout}");

    // 2. `eytzinger_lower_bound.s`: 100% decoded, detects the main loop & inner branches.
    let eytz_o = dir.join("eytzinger_lower_bound.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);
    let out = Command::new(heather())
        .args(["perf-obj", eytz_o.to_str().unwrap(), "eytzinger_lower_bound", "--json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let json = String::from_utf8_lossy(&out.stdout);
    assert!(json.contains("\"profile\": \"zen3\""), "json:\n{json}");
    assert!(json.contains("\"symbol\": \"eytzinger_lower_bound\""), "json:\n{json}");
    assert!(json.contains("\"loops\": [{"), "expected detected loop in json:\n{json}");

    // 3. Custom JSON `--profile-file` override changes predicted cost cleanly.
    let prof = dir.join("custom.json");
    std::fs::write(&prof, r#"{ "name": "zen3-custom", "branch_mispredict_cost": 20, "load_l1_lat": 6 }"#).unwrap();
    let out = Command::new(heather())
        .args(["obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound", "--profile-file", prof.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let custom_out = String::from_utf8_lossy(&out.stdout);
    assert!(custom_out.contains("profile=zen3-custom"), "stdout:\n{custom_out}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_obj_compares_heather_against_gcc() {
    let dir = scratch("compare-gcc");
    let c_src = dir.join("ref.c");
    let gcc_o = dir.join("gcc.o");
    std::fs::write(&c_src, r#"
#include <stdint.h>
uint64_t eytzinger_lower_bound(const uint64_t *a, uint64_t cap, uint64_t x) {
    if (cap <= 1) return 0;
    uint64_t i = 1;
    while (i < cap) {
        i = (i << 1) + (a[i] < x);
    }
    uint64_t sh = (uint64_t)__builtin_ctzll(~i) + 1;
    return sh < 64 ? (i >> sh) : 0;
}
"#).unwrap();
    let cc = Command::new("gcc")
        .args(["-O3", "-mpopcnt", "-mbmi", "-c", c_src.to_str().unwrap(), "-o", gcc_o.to_str().unwrap()])
        .output();
    let Ok(cc) = cc else { return; };
    if !cc.status.success() { return; }

    let eytz_o = dir.join("heather_eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    let out = Command::new(heather())
        .args([
            "obj", "perf",
            eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--compare", gcc_o.to_str().unwrap(),
            "--compare-symbol", "eytzinger_lower_bound",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("perf-obj compare"), "stdout:\n{stdout}");
    assert!(stdout.contains("hot loop #0:"), "expected hot-loop diff:\n{stdout}");
    assert!(stdout.contains("loop_exp50_cyc"), "stdout:\n{stdout}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_obj_loads_llvm_profiles_and_distinguishes_uarchs() {
    let dir = scratch("llvm-profiles");
    let eytz_o = dir.join("eytzinger_lower_bound.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    for (slug, expected_name) in [
        ("zen2", "zen2"),
        ("zen3", "zen3"),
        ("zen4", "zen4"),
        ("skylake", "skylake"),
        ("icelake", "icelake"),
        ("alderlake", "alderlake"),
        ("sapphire-rapids", "sapphire_rapids"),
    ] {
        let out = Command::new(heather())
            .current_dir(root())
            .args(["obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound", "--cpu", slug, "--json"])
            .output()
            .unwrap();
        assert!(out.status.success(), "profile `{slug}` failed: {}", String::from_utf8_lossy(&out.stderr));
        let json = String::from_utf8_lossy(&out.stdout);
        assert!(json.contains(&format!("\"profile\": \"{expected_name}\"")), "missing profile `{expected_name}` in:\n{json}");
    }

    // Loading `profiles/llvm/alderlake.json` directly via `--profile-file` gives different
    // critical-path latency (L1=5, tzcnt=3, setcc=2u) than `profiles/llvm/zen3.json` (L1=4, tzcnt=2, setcc=1u).
    let zen3_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--profile-file", root().join("profiles/llvm/zen3.json").to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(zen3_out.status.success(), "stderr: {}", String::from_utf8_lossy(&zen3_out.stderr));
    let adl_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--profile-file", root().join("profiles/llvm/alderlake.json").to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(adl_out.status.success(), "stderr: {}", String::from_utf8_lossy(&adl_out.stderr));
    let zen3_json = String::from_utf8_lossy(&zen3_out.stdout);
    let adl_json = String::from_utf8_lossy(&adl_out.stdout);
    assert!(zen3_json.contains("\"critical_path_cyc\": 13"), "zen3 json:\n{zen3_json}");
    assert!(adl_json.contains("\"critical_path_cyc\": 15"), "alderlake json:\n{adl_json}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_fit_round_trips_into_perf_obj() {
    // Skip gracefully if `gcc` is unavailable on this host.
    let has_gcc = Command::new("gcc").arg("--version").output().is_ok_and(|o| o.status.success());
    if !has_gcc {
        return;
    }

    let dir = scratch("fit-roundtrip");
    let fitted_json = dir.join("host_calibrated.json");
    let fit_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "fit",
            "--cpu", "zen3",
            "--quick",
            "--bursts", "5",
            "--out", fitted_json.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(fit_out.status.success(), "perf-fit failed: {}", String::from_utf8_lossy(&fit_out.stderr));
    let fit_stdout = String::from_utf8_lossy(&fit_out.stdout);
    assert!(fit_stdout.contains("perf-fit:"), "stdout:\n{fit_stdout}");
    assert!(fit_stdout.contains("branch_mispredict_cost"), "stdout:\n{fit_stdout}");

    let json_text = std::fs::read_to_string(&fitted_json).unwrap();
    assert!(json_text.contains("\"name\": \"zen3-calibrated\""), "json:\n{json_text}");
    assert!(json_text.contains("\"measurements\":"), "json:\n{json_text}");

    // Feed the freshly fitted profile straight back into `heather obj perf`.
    let eytz_o = dir.join("eytzinger_lower_bound.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);
    let perf_out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "perf",
            eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--profile-file", fitted_json.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(perf_out.status.success(), "perf-obj failed: {}", String::from_utf8_lossy(&perf_out.stderr));
    let perf_json = String::from_utf8_lossy(&perf_out.stdout);
    assert!(perf_json.contains("\"profile\": \"zen3-calibrated\""), "perf json:\n{perf_json}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_obj_decodes_swiss_flat_insert_and_prefetcht0() {
    let dir = scratch("swiss-insert-prefetch");

    // 1. The generated entry loads the first stack argument into r10.
    //    Keep full decoding coverage and exercise push separately below.
    let swiss_ins_o = dir.join("swiss_flat_insert.o");
    assemble(&root().join("crates/linked/generated/swiss_flat_insert.s"), &swiss_ins_o);
    let out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", swiss_ins_o.to_str().unwrap(), "swiss_flat_insert", "--cpu", "zen3"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("coverage:     full"), "expected 100% decode on swiss_flat_insert:\n{stdout}");

    let hm_out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", swiss_ins_o.to_str().unwrap(), "swiss_flat_insert", "--heatmap"])
        .output()
        .unwrap();
    assert!(hm_out.status.success(), "stderr: {}", String::from_utf8_lossy(&hm_out.stderr));
    let hm_stdout = String::from_utf8_lossy(&hm_out.stdout);
    assert!(
        hm_stdout.contains("mov r10, [rsp + 0x8]"),
        "expected the stack argument load in the heatmap:\n{hm_stdout}"
    );

    // 2. Synthetic fixture covering `ff /6` (`push qword ptr [rsp + disp8/disp32]`)
    //    and `0f 18 /1` (`prefetcht0 [mem]` with simple, REX+SIB, and disp addressing).
    let probe_s = dir.join("probe.s");
    let probe_o = dir.join("probe.o");
    std::fs::write(&probe_s, r#"
	.intel_syntax noprefix
	.text
	.globl decode_probe
	.type decode_probe, @function
decode_probe:
	push qword ptr [rsp + 8]
	push qword ptr [rsp + 0x100]
	prefetcht0 [rdi]
	prefetcht0 [rdi + r8*8]
	prefetcht0 [r8 + r9*8 + 0x40]
	add rsp, 16
	ret
	.size decode_probe, .-decode_probe
	.att_syntax prefix
"#).unwrap();
    assemble(&probe_s, &probe_o);

    let probe_out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", probe_o.to_str().unwrap(), "decode_probe", "--cpu", "zen3"])
        .output()
        .unwrap();
    assert!(probe_out.status.success(), "stderr: {}", String::from_utf8_lossy(&probe_out.stderr));
    let probe_stdout = String::from_utf8_lossy(&probe_out.stdout);
    assert!(probe_stdout.contains("coverage:     full"), "expected full coverage:\n{probe_stdout}");

    let probe_hm = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", probe_o.to_str().unwrap(), "decode_probe", "--heatmap-json"])
        .output()
        .unwrap();
    assert!(probe_hm.status.success(), "stderr: {}", String::from_utf8_lossy(&probe_hm.stderr));
    let probe_hm_out = String::from_utf8_lossy(&probe_hm.stdout);
    assert!(probe_hm_out.contains("\"push qword ptr [rsp + 0x8]\""), "heatmap json:\n{probe_hm_out}");
    assert!(probe_hm_out.contains("\"push qword ptr [rsp + 0x100]\""), "heatmap json:\n{probe_hm_out}");
    assert!(probe_hm_out.contains("\"prefetcht0 [rdi]\""), "heatmap json:\n{probe_hm_out}");
    assert!(probe_hm_out.contains("\"prefetcht0 [rdi + r8*8]\""), "heatmap json:\n{probe_hm_out}");
    assert!(probe_hm_out.contains("\"prefetcht0 [r8 + r9*8 + 0x40]\""), "heatmap json:\n{probe_hm_out}");

    let _ = std::fs::remove_dir_all(&dir);
}
