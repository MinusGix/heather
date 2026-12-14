//! Integration tests for Assembly Performance Heatmaps (`heather obj perf --heatmap*`)
//! and Optimizer Pass-Impact attribution (`heather native owned --explain-optimizer[=json]`).
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn heather() -> PathBuf { PathBuf::from(env!("CARGO_BIN_EXE_heather")) }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/perf-heatmap-{name}-{}-{nonce}", std::process::id()));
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
fn perf_obj_heatmap_terminal_on_eytzinger() {
    let dir = scratch("terminal");
    let eytz_o = dir.join("eytzinger_lower_bound.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    let out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound", "--heatmap"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);

    // Redirected stdout must be plain (no ANSI escape bytes).
    assert!(!stdout.contains('\x1b'), "redirected heatmap must not contain ANSI escapes:\n{stdout}");
    assert!(stdout.contains("heatmap: eytzinger_lower_bound.o::eytzinger_lower_bound"), "{stdout}");
    assert!(stdout.contains("[profile=zen3, misp=50%]"), "{stdout}");
    assert!(stdout.contains("BB0"), "missing basic-block header:\n{stdout}");
    assert!(stdout.contains("[LOOP #0 depth=1]"), "missing loop marker:\n{stdout}");
    assert!(stdout.contains("CRIT"), "missing critical-path marker:\n{stdout}");
    assert!(stdout.contains("0 spills"), "eytzinger_lower_bound should have 0 spills:\n{stdout}");
    assert!(stdout.contains("BR"), "missing branch marker:\n{stdout}");
    assert!(stdout.contains("mov r10, [rdi + r8*8]"), "missing indexed load disasm:\n{stdout}");
    assert!(stdout.contains("cmp r10, rdx"), "missing cmp disasm:\n{stdout}");
    assert!(stdout.contains("setb r10b"), "missing branchless setb disasm:\n{stdout}");
    assert!(stdout.contains("tzcnt rcx, rcx"), "missing tzcnt disasm:\n{stdout}");
    assert!(stdout.contains("shr rdx, cl"), "missing guarded shift disasm:\n{stdout}");
    assert!(stdout.contains('█'), "missing heat bar blocks:\n{stdout}");

    // Also confirm `SPILL` marker rendering on a multi-register routine (`swiss_flat_get_or.s`).
    let swiss_o = dir.join("swiss_flat_get_or.o");
    assemble(&root().join("crates/linked/generated/swiss_flat_get_or.s"), &swiss_o);
    let swiss_out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", swiss_o.to_str().unwrap(), "swiss_flat_get_or", "--heatmap"])
        .output()
        .unwrap();
    assert!(swiss_out.status.success(), "stderr: {}", String::from_utf8_lossy(&swiss_out.stderr));
    let swiss_stdout = String::from_utf8_lossy(&swiss_out.stdout);
    assert!(swiss_stdout.contains("SPILL"), "missing spill marker on swiss_flat_get_or:\n{swiss_stdout}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_obj_heatmap_json_schema_v1() {
    let dir = scratch("json");
    let eytz_o = dir.join("eytzinger_lower_bound.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    let out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "perf", eytz_o.to_str().unwrap(), "eytzinger_lower_bound", "--heatmap-json"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let doc: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));

    assert_eq!(doc["schema"], "heather.perf.heatmap.v1");
    assert_eq!(doc["profile"]["name"], "zen3");
    assert_eq!(doc["misp_rate_pct"], 50);
    assert_eq!(doc["symbol"], "eytzinger_lower_bound");
    assert_eq!(doc["summary"]["full_coverage"], true);
    assert_eq!(doc["summary"]["critical_path_cyc"], 15);
    assert_eq!(doc["summary"]["spills"], 0);
    assert!(doc["summary"]["loop_count"].as_u64().unwrap() >= 1);

    let blocks = doc["blocks"].as_array().expect("blocks array");
    let loops = doc["loops"].as_array().expect("loops array");
    let insns = doc["instructions"].as_array().expect("instructions array");
    assert!(!blocks.is_empty());
    assert!(!loops.is_empty());
    assert!(!insns.is_empty());

    let mut any_crit = false;
    let mut any_non_crit = false;
    let mut saw_indexed_load = false;
    let mut saw_inner_setb = false;
    let mut saw_loop_jcc = false;
    for insn in insns {
        assert!(insn["offset"].is_u64());
        assert!(insn["bytes_hex"].is_string());
        assert!(insn["disasm"].is_string());
        assert!(insn["block_id"].is_u64());
        assert!(insn["loop_depth"].is_u64());
        assert!(insn["latency"].is_u64());
        assert!(insn["uops"].is_u64());
        assert!(insn["ports"].is_array());
        let crit = insn["on_critical_path"].as_bool().expect("on_critical_path bool");
        if crit { any_crit = true; } else { any_non_crit = true; }
        assert!(insn["is_spill"].is_boolean());
        assert!(insn["is_cond_branch"].is_boolean());
        assert!(insn["expected_misp_cyc"].is_f64());
        let h_norm = insn["heat_norm"].as_f64().expect("heat_norm f64");
        assert!((0.0..=1.0).contains(&h_norm), "heat_norm out of range: {h_norm}");

        let dis = insn["disasm"].as_str().unwrap();
        if dis == "mov r10, [rdi + r8*8]" {
            saw_indexed_load = true;
            assert_eq!(insn["loop_depth"], 1);
            assert_eq!(insn["latency"], 4);
            assert_eq!(insn["on_critical_path"], true);
            assert_eq!(insn["ports"], serde_json::json!(["LD"]));
        }
        if dis == "setb r10b" {
            saw_inner_setb = true;
            assert_eq!(insn["is_cond_branch"], false);
            assert_eq!(insn["loop_depth"], 1);
        }
        if insn["is_cond_branch"].as_bool() == Some(true) && insn["loop_depth"].as_u64() == Some(1) {
            saw_loop_jcc = true;
            assert!(insn["expected_misp_cyc"].as_f64().unwrap() > 0.0);
        }
    }
    assert!(any_crit && any_non_crit, "expected selective DAG critical-path marking");
    assert!(saw_indexed_load, "expected `mov r10, [rdi + r8*8]` in instructions");
    assert!(saw_inner_setb, "expected branchless `setb r10b` in loop instructions");
    assert!(saw_loop_jcc, "expected conditional loop branch in instructions");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn perf_obj_compare_heatmap_html_presentation() {
    let dir = scratch("compare-html");
    let eytz_o = dir.join("heather_eytz.o");
    assemble(&root().join("crates/linked/generated/eytzinger_lower_bound.s"), &eytz_o);

    let c_src = dir.join("ref.c");
    let gcc_o = dir.join("gcc_eytz.o");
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

    let (other_o, other_sym) = match cc {
        Ok(o) if o.status.success() => (gcc_o, "eytzinger_lower_bound"),
        _ => {
            let sparse_o = dir.join("sparse_has.o");
            assemble(&root().join("crates/linked/generated/sparse_has.s"), &sparse_o);
            (sparse_o, "sparse_has")
        }
    };

    let html_path = dir.join("eytz_compare.html");
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "obj", "perf",
            eytz_o.to_str().unwrap(), "eytzinger_lower_bound",
            "--compare", other_o.to_str().unwrap(),
            "--compare-symbol", other_sym,
            "--heatmap",
            "--heatmap-html", html_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("heatmap compare"), "{stdout}");
    assert!(stdout.contains("=== A:"), "{stdout}");
    assert!(stdout.contains("=== B:"), "{stdout}");

    let html = std::fs::read_to_string(&html_path).expect("HTML file should be written");
    assert!(html.starts_with("<!DOCTYPE html>"), "must start with DOCTYPE");
    assert!(html.contains("</html>"), "must close html tag");
    assert!(html.contains("<style>") && html.contains("<script>"), "must be self-contained");
    assert!(!html.contains("http://") && !html.contains("https://"), "must have zero external CDN dependencies");
    assert!(html.contains("heather.perf.heatmap.v1"));
    assert!(html.contains("eytzinger_lower_bound"));

    // Extract and parse embedded JSON payload.
    let marker = r#"<script id="heatmap-data" type="application/json">"#;
    let start = html.find(marker).expect("embedded heatmap-data script") + marker.len();
    let end = html[start..].find("</script>").expect("closing script tag") + start;
    let raw_json = html[start..end].replace("<\\/", "</");
    let embedded: Value = serde_json::from_str(&raw_json).unwrap_or_else(|e| panic!("embedded JSON invalid: {e}"));
    assert_eq!(embedded["schema"], "heather.perf.heatmap.v1");
    assert_eq!(embedded["symbols"].as_array().unwrap().len(), 2);
    assert!(embedded["comparison"].is_object(), "comparison block missing in embedded HTML JSON");
    assert!(embedded["comparison"]["delta_a_minus_b"]["code_bytes"].is_i64());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn native_owned_explain_optimizer_pass_impact_and_json() {
    let _slot = heather_cli::showcase::bounded_compile_slot();

    // 1. Text mode on `word_scheduling.hthr::step_twice` (exercises both word passes & replay rules).
    let out = Command::new(heather())
        .current_dir(root())
        .args([
            "native", "owned",
            "examples/owned-native/word_scheduling.hthr", "step_twice",
            "--no-certify",
            "--no-daemon",
            "--accept-stale-images",
            "--kernel-workers", "1",
            "--explain-optimizer",
        ])
        .args(heather_cli::showcase::native_image_args())
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("optimizer for `step_twice`"), "{stdout}");
    assert!(stdout.contains("pass impact (zen3, misp=50%"), "{stdout}");
    assert!(stdout.contains("unoptimized"), "{stdout}");
    assert!(stdout.contains("loop + word passes"), "{stdout}");
    assert!(stdout.contains("replay rules"), "{stdout}");
    assert!(stdout.contains("short jumps (final)"), "{stdout}");
    assert!(stdout.contains("total delta:"), "{stdout}");
    assert!(stdout.contains("top hotspots (zen3, misp=50%"), "{stdout}");

    // 2. JSON mode (`--explain-optimizer=json`) on `word_scheduling.hthr::step_twice`.
    let out_json = Command::new(heather())
        .current_dir(root())
        .args([
            "native", "owned",
            "examples/owned-native/word_scheduling.hthr", "step_twice",
            "--no-certify",
            "--no-daemon",
            "--accept-stale-images",
            "--kernel-workers", "1",
            "--explain-optimizer=json",
        ])
        .args(heather_cli::showcase::native_image_args())
        .output()
        .unwrap();
    assert!(out_json.status.success(), "stderr: {}", String::from_utf8_lossy(&out_json.stderr));
    let json_text = String::from_utf8_lossy(&out_json.stdout);
    let doc: Value = serde_json::from_str(&json_text)
        .unwrap_or_else(|e| panic!("invalid explain JSON: {e}\n{json_text}"));

    assert_eq!(doc["schema"], "heather.perf.explain.v1");
    assert_eq!(doc["function"], "step_twice");
    assert_eq!(doc["optimized"], true);
    assert_eq!(doc["certified"], false);
    assert_eq!(doc["profile"]["name"], "zen3");
    assert!(doc["optimizer"]["counts"]["word_passes"].as_u64().unwrap() >= 2, "json:\n{json_text}");
    assert!(doc["optimizer"]["counts"]["rules"].as_u64().unwrap() >= 2, "json:\n{json_text}");

    let stages = doc["passes"]["stages"].as_array().expect("waterfall stages");
    assert_eq!(stages.len(), 4);
    assert_eq!(stages[0]["stage"], "unoptimized");
    assert_eq!(stages[0]["measured"], true);
    assert_eq!(stages[3]["stage"], "short_jumps_final");
    assert_eq!(stages[3]["measured"], true);
    // Optimizer should strictly reduce bytes or uops on `step_twice`.
    let delta_uops = doc["passes"]["total_delta"]["uops"].as_i64().unwrap();
    let delta_bytes = doc["passes"]["total_delta"]["code_bytes"].as_i64().unwrap();
    assert!(delta_uops < 0 || delta_bytes < 0, "expected real reduction on step_twice: bytes={delta_bytes}, uops={delta_uops}");

    let insns = doc["heatmap"]["instructions"].as_array().expect("heatmap instructions");
    assert!(!insns.is_empty());
    assert!(insns.iter().any(|i| i["on_critical_path"] == true));

    // 3. Also verify `arith.hthr::div32` with `--explain-optimizer=json`.
    let out_arith = Command::new(heather())
        .current_dir(root())
        .args([
            "native", "owned",
            "examples/owned-native/arith.hthr", "div32",
            "--no-certify",
            "--no-daemon",
            "--accept-stale-images",
            "--kernel-workers", "1",
            "--explain-optimizer=json",
        ])
        .args(heather_cli::showcase::native_image_args())
        .output()
        .unwrap();
    assert!(out_arith.status.success(), "stderr: {}", String::from_utf8_lossy(&out_arith.stderr));
    let arith_doc: Value = serde_json::from_str(&String::from_utf8_lossy(&out_arith.stdout))
        .expect("arith explain JSON should parse");
    assert_eq!(arith_doc["schema"], "heather.perf.explain.v1");
    assert_eq!(arith_doc["function"], "div32");
    assert!(!arith_doc["heatmap"]["instructions"].as_array().unwrap().is_empty());
}
