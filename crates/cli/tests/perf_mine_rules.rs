//! Integration tests for `heather obj mine-rules` (`crates/cli/src/perf_mine_rules.rs`):
//! corpus-wide `--explain-optimizer=json` ingestion, alpha-normalization, deduplication,
//! 3-bucket classification, `perf_superopt` synthesis + subsumption filtering,
//! terminal rendering, and `heather.perf.mine_rules.v1` JSON round-trip.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn heather() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_heather"))
}

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = root().join(format!("target/perf-mine-rules-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn sample_explain_rh() -> &'static str {
    r#"{
  "schema": "heather.perf.explain.v1",
  "module": "robin_hood_native",
  "function": "rh_get_or",
  "signature": "rh_get_or(meta: &[u64], kv: &[u64], key: u64, fallback: u64) -> u64",
  "program_bytes": 266,
  "certified": true,
  "optimizer": {
    "counts": {"prunes": 3, "rejected": 6},
    "blocked_opportunities": [
      {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t42 = (t19 >> 3) << 3", "blocked_rules": ["align_mask"], "known_facts": "", "est_cyc_impact": 48.0, "suggestion": ""},
      {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t44 = t21 * 9", "blocked_rules": ["mul_strength"], "known_facts": "", "est_cyc_impact": 32.0, "suggestion": ""},
      {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t45 = t22 + 0", "blocked_rules": ["add_identity"], "known_facts": "", "est_cyc_impact": 24.0, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 1, "expr": "t80 = t60 < t55", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 60.0, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 0, "expr": "t8 = t1 == 0", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 7.5, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 0, "expr": "t16 = (t1 & (t1 - 1)) == 0", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 7.5, "suggestion": ""}
    ]
  }
}"#
}

fn sample_explain_swiss() -> &'static str {
    r#"{
  "schema": "heather.perf.explain.v1",
  "module": "swiss_native",
  "function": "swiss_flat_get_or",
  "signature": "swiss_flat_get_or(ctrl: &[u64], kv: &[u64], key: u64, fallback: u64) -> u64",
  "program_bytes": 528,
  "certified": false,
  "optimizer": {
    "counts": {"prunes": 2, "rejected": 5},
    "blocked_opportunities": [
      {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t99 = (t77 >> 3) << 3", "blocked_rules": ["align_mask"], "known_facts": "", "est_cyc_impact": 40.0, "suggestion": ""},
      {"routine": 0, "kind": "rule_miss", "loop_depth": 1, "expr": "t101 = (t81 & (t82 - 1)) < t82", "blocked_rules": ["below_yes", "below_no"], "known_facts": "", "est_cyc_impact": 35.0, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 1, "expr": "t110 = (t72 + 1) < t69", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 60.0, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 1, "expr": "t146 = (((t71 << 3) + (t140.ctz(t140) >> 3)) << 1) < t67", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 60.0, "suggestion": ""},
      {"routine": 0, "kind": "unpruned_branch", "loop_depth": 0, "expr": "t8 = t1 == 0", "blocked_rules": ["prune_branch"], "known_facts": "", "est_cyc_impact": 7.5, "suggestion": ""}
    ]
  }
}"#
}

#[test]
fn mine_rules_help_and_error_paths() {
    let help = Command::new(heather())
        .current_dir(root())
        .args(["obj", "mine-rules", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success(), "stderr: {}", String::from_utf8_lossy(&help.stderr));
    let text = String::from_utf8_lossy(&help.stdout);
    assert!(text.contains("mine-rules"), "{text}");
    assert!(text.contains("--budget"), "{text}");
    assert!(text.contains("--verify"), "{text}");
    assert!(text.contains("--json"), "{text}");

    // Bad schema should exit non-zero cleanly.
    let dir = scratch("bad-schema");
    let bad = dir.join("bad.json");
    std::fs::write(&bad, r#"{"schema":"wrong.v0"}"#).unwrap();
    let out = Command::new(heather())
        .current_dir(root())
        .args(["obj", "mine-rules", bad.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("unsupported schema"), "{stderr}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn mine_rules_multi_file_dedup_buckets_superopt_subsumption_and_json_roundtrip() {
    let dir = scratch("corpus");
    let f1 = dir.join("rh.json");
    let f2 = dir.join("swiss.json");
    std::fs::write(&f1, sample_explain_rh()).unwrap();
    std::fs::write(&f2, sample_explain_swiss()).unwrap();

    // 1. JSON output
    let out_json = Command::new(heather())
        .current_dir(root())
        .args([
            "obj",
            "mine-rules",
            f1.to_str().unwrap(),
            f2.to_str().unwrap(),
            "--budget",
            "6",
            "--max-len",
            "2",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let json_text = String::from_utf8_lossy(&out_json.stdout);
    let v: Value = serde_json::from_str(&json_text)
        .unwrap_or_else(|e| panic!("invalid JSON ({e}):\n{json_text}"));

    assert_eq!(v["schema"], "heather.perf.mine_rules.v1");
    assert_eq!(v["profile"], "zen3");
    assert_eq!(v["summary"]["functions_analyzed"], 2);
    assert_eq!(v["summary"]["total_blockers"], 11);
    assert!(
        v["summary"]["existing_rules_loaded"].as_u64().unwrap() >= 50,
        "expected function_ir_rules.hthr to be loaded automatically: {v}"
    );

    // Bucket 1: `(x >> 3) << 3` deduplicated across BOTH rh_get_or and swiss_flat_get_or!
    let b1 = v["missing_rules"].as_array().unwrap();
    assert_eq!(b1[0]["canonical"], "(x >> 3) << 3");
    assert_eq!(b1[0]["occurrences"], 2);
    assert!((b1[0]["total_est_cyc_impact"].as_f64().unwrap() - 88.0).abs() < 1e-6);
    assert_eq!(b1[0]["routines"].as_array().unwrap().len(), 2);

    // Bucket 2: missing loop-carried invariants (`t80 = t60 < t55`, `t110 = (t72 + 1) < t69`)
    let b2 = v["missing_loop_invariants"].as_array().unwrap();
    assert_eq!(b2.len(), 2, "bucket 2: {b2:?}");
    assert!(b2.iter().any(|g| g["loop_param"] == "t60" && g["bound_param"] == "t55"));
    assert!(b2.iter().any(|g| g["loop_param"] == "t72" && g["bound_param"] == "t69"));

    // Bucket 3: missing caller preconditions (`Required`)
    let b3 = v["missing_preconditions"].as_array().unwrap();
    assert!(
        b3.iter()
            .any(|g| g["required_contract"] == "Required: 16 * ctrl.len() <= kv.len()"),
        "expected Swiss cross-slice Required contract in bucket 3: {b3:?}"
    );
    assert!(
        b3.iter()
            .any(|g| g["required_contract"] == "Required: meta.len() > 0"),
        "expected meta.len() > 0 in bucket 3: {b3:?}"
    );
    assert!(
        b3.iter()
            .any(|g| g["required_contract"] == "Required: ctrl.len() > 0"),
        "expected ctrl.len() > 0 in bucket 3: {b3:?}"
    );

    // Synthesized non-subsumed rules: `(x >> 3) << 3 -> (x & 0xfffffffffffffff8)` AND `x * 9 -> ((x << 3) + x)`
    let synth = v["synthesized_rules"].as_array().unwrap();
    assert!(
        synth.iter().any(|r| r["target"] == "((x >> 3) << 3)" && r["rewrite"].as_str().unwrap().contains('&')),
        "expected shift-roundtrip rewrite in synthesized_rules: {synth:?}"
    );
    assert!(
        synth.iter().any(|r| r["target"] == "(x * 9)" && r["rewrite"].as_str().unwrap().contains("<< 3")),
        "expected mul-by-9 LEA rewrite in synthesized_rules: {synth:?}"
    );
    for r in synth {
        let skel = r["rule_skeleton"].as_str().unwrap();
        assert!(skel.contains("rule theorem "), "{skel}");
        assert!(skel.contains("by bv_decide()"), "{skel}");
        assert!(r["subsumed_by"].is_null());
    }

    // Subsumption filter: `x + 0 -> x` (`add_zero`) AND `(x & (y - 1)) < y -> 1` (`below_and_sub_one`)
    // MUST be filtered out against real `lib/native/function_ir/function_ir_rules.hthr`!
    let sub = v["subsumed_rules"].as_array().unwrap();
    assert!(
        sub.iter().any(|r| r["subsumed_by"] == "add_zero"),
        "expected add_zero subsumption: {sub:?}"
    );
    assert!(
        sub.iter().any(|r| r["subsumed_by"] == "below_and_sub_one"),
        "expected below_and_sub_one subsumption: {sub:?}"
    );

    // 2. Human terminal table output (piped => plain, no ANSI escapes)
    let out_human = Command::new(heather())
        .current_dir(root())
        .args([
            "obj",
            "mine-rules",
            f1.to_str().unwrap(),
            f2.to_str().unwrap(),
            "--budget",
            "6",
            "--max-len",
            "2",
        ])
        .output()
        .unwrap();
    assert!(out_human.status.success());
    let human = String::from_utf8_lossy(&out_human.stdout);
    assert!(!human.contains('\x1b'), "piped output must be plain:\n{human}");
    assert!(human.contains("1. Missing algebraic/range rule"), "{human}");
    assert!(human.contains("2. Missing loop-carried invariant"), "{human}");
    assert!(human.contains("3. Missing caller precondition (Required)"), "{human}");
    assert!(human.contains("Synthesized rule theorem skeletons"), "{human}");
    assert!(human.contains("rule theorem "), "{human}");
    assert!(human.contains("16 * ctrl.len() <= kv.len()"), "{human}");
    assert!(human.contains("subsumed by `add_zero`"), "{human}");

    // 3. Budget cap enforcement (`--budget 1` feeds only top-1 candidate to superopt)
    let out_b1 = Command::new(heather())
        .current_dir(root())
        .args([
            "obj",
            "mine-rules",
            f1.to_str().unwrap(),
            f2.to_str().unwrap(),
            "--budget",
            "1",
            "--max-len",
            "2",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_b1.status.success());
    let vb1: Value = serde_json::from_slice(&out_b1.stdout).unwrap();
    assert_eq!(vb1["summary"]["budget"], 1);
    assert_eq!(vb1["summary"]["superopt_attempted"], 1);
    assert_eq!(vb1["synthesized_rules"].as_array().unwrap().len(), 1);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn mine_rules_accepts_stdin_json_array() {
    let mut child = Command::new(heather())
        .current_dir(root())
        .args(["obj", "mine-rules", "-", "--budget", "2", "--max-len", "2", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let stdin = child.stdin.as_mut().unwrap();
        let payload = format!("[{}, {}]", sample_explain_rh(), sample_explain_swiss());
        stdin.write_all(payload.as_bytes()).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["schema"], "heather.perf.mine_rules.v1");
    assert_eq!(v["summary"]["functions_analyzed"], 2);
}
