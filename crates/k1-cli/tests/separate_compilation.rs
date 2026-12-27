//! Upfront per-function separate compilation & caching (`chosen_routines::u_*`) decoupled from
//! proved cost-model optimizer inlining (`lib/native/optimize/placing.hthr`).
mod place;
use place::Place;
use std::process::Command;

/// Extract the disassembled body of a single ELF symbol from `objdump -d`.
fn disassembly_of(at: &Place, obj: &str, symbol: &str) -> String {
    let out = Command::new("objdump").args(["-d", obj]).current_dir(&at.0).output().unwrap();
    assert!(out.status.success(), "objdump failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let header = format!("<{symbol}>:");
    let (_, after) = text.split_once(&header).unwrap_or_else(|| panic!("missing symbol `{symbol}` in:\n{text}"));
    after.split("\n\n").next().unwrap_or(after).to_owned()
}

/// Modules that actually ran elaboration (cache miss) in a `--profile` JSON trace.
fn elaborated_modules(at: &Place, profile_file: &str) -> Vec<String> {
    let profile: serde_json::Value = serde_json::from_str(&at.read(profile_file)).unwrap();
    profile["jobs"].as_array().unwrap().iter()
        .filter(|job| {
            job["kind"] == "module"
                && job["phases"].as_array().is_some_and(|ps| ps.iter().any(|p| p[0] == "elaborate"))
        })
        .map(|job| job["name"].as_str().unwrap().to_owned())
        .collect()
}

/// Multi-module upfront per-function splitting and independent caching:
/// - Both looping helpers (`mod_a::sum_scaled`, `mod_b::xor_scaled`) are split upfront on cold build
///   without 90M/100M trial timeouts.
/// - A warm rebuild does zero compilation work.
/// - Editing only `mod_b` recompiles `mod_b` and `entry::combined`, while getting a cache hit on
///   `mod_a` and `mod_a::sum_scaled`'s per-function `chosen_routines::u_*` unit.
#[test]
fn upfront_per_function_splitting_caches_helpers_independently() {
    let at = Place::new("sep-cache");
    // Run-unique constants so each test run exercises a genuine cold miss on its first build.
    let salt = 1_000_000 + std::time::UNIX_EPOCH.elapsed().unwrap().subsec_nanos() as u64;
    let mod_a = format!(
        "import std::word;\n\n\
         fn sum_scaled(xs: List<u8>, k: u64) → u64 {{\n\
         \x20   let mut acc: u64 := {salt};\n\
         \x20   for b in xs {{ acc := acc + b.resize(64) * k; }}\n\
         \x20   acc\n\
         }}\n"
    );
    let mod_b = |delta: u64| format!(
        "import std::word;\n\n\
         fn xor_scaled(xs: List<u8>, k: u64) → u64 {{\n\
         \x20   let mut acc: u64 := {};\n\
         \x20   for b in xs {{ acc := (acc ⊕ b.resize(64)) + k; }}\n\
         \x20   acc\n\
         }}\n",
        salt + delta
    );
    let entry = "import std::word;\nimport mod_a;\nimport mod_b;\n\n\
                 fn combined(xs: List<u8>, a, b: u64) → u64 {\n\
                 \x20   sum_scaled(xs, a) + xor_scaled(xs, b)\n\
                 }\n";

    at.write("mod_a.hthr", &mod_a);
    at.write("mod_b.hthr", &mod_b(1));
    at.write("entry.hthr", entry);

    let build = ["build", "entry.hthr", "--export", "combined", "--obj", "out.o", "--proof", "proof.hthr"];

    // 1. Cold build splits both helpers upfront ("since it has a loop") and produces a checkable proof.
    let cold_said = at.beside(&[&build[..], &["--report", "--profile", "cold.json"]].concat());
    assert!(cold_said.contains("sum_scaled is a routine of its own, since it has a loop"), "{cold_said}");
    assert!(cold_said.contains("xor_scaled is a routine of its own, since it has a loop"), "{cold_said}");
    at.beside(&["check", "proof.hthr"]);
    let syms = at.symbols("out.o");
    assert!(syms.iter().any(|s| s == "T combined") && syms.iter().any(|s| s == "t mod_a::sum_scaled") && syms.iter().any(|s| s == "t mod_b::xor_scaled"), "{syms:?}");

    let worked_out = |file: &str| -> Vec<String> {
        let profile: serde_json::Value = serde_json::from_str(&at.read(file)).unwrap();
        profile["jobs"].as_array().unwrap().iter()
            .filter(|job| job["kind"] == "work out")
            .map(|job| job["name"].as_str().unwrap().to_owned())
            .collect()
    };

    // 2. Warm rebuild hits the cache completely.
    at.beside(&[&build[..], &["--profile", "warm.json"]].concat());
    assert!(worked_out("warm.json").is_empty(), "{:?}", worked_out("warm.json"));

    // 3. Edit ONLY `mod_b`: `mod_a` and its `chosen_routines::u_*` unit must NOT be re-elaborated or re-compiled.
    at.write("mod_b.hthr", &mod_b(2));
    at.beside(&[&build[..], &["--profile", "inc.json"]].concat());
    let checked = elaborated_modules(&at, "inc.json");
    assert!(checked.iter().any(|n| n == "mod_b"), "expected mod_b to re-elaborate: {checked:?}");
    assert!(!checked.iter().any(|n| n == "mod_a"), "mod_a should stay cached: {checked:?}");
    let u_checked: Vec<_> = checked.iter().filter(|n| n.starts_with("chosen_routines::u_")).collect();
    assert_eq!(u_checked.len(), 1, "only mod_b::xor_scaled's per-function unit should re-elaborate, got {u_checked:?} (all elaborated: {checked:?})");

    let worked = worked_out("inc.json");
    let compiled_routines: Vec<_> = worked.iter().filter(|n| n.contains("outcome_")).collect();
    assert_eq!(compiled_routines.len(), 2, "only xor_scaled and combined should recompile (sum_scaled cached): {compiled_routines:?}");

    at.beside(&["check", "proof.hthr"]);
}

/// Proved cost-model inlining decouples separate compilation from runtime inlining:
/// a medium non-looping leaf helper (>12 ops, so legacy `tiny` would NOT inline it) is split
/// upfront into its own cached `Native(f)` unit, then re-inlined into a hot loop caller (0 `call`
/// instructions in x86-64 disassembly) while staying out-of-line at a cold multi-call site.
#[test]
fn cost_model_inlines_split_leaf_into_hot_loop_but_keeps_cold_multi_call() {
    let at = Place::new("cost-inline");
    let source = r#"import std::word;

fn byte_at(xs: List<u8>, idx: u64) → u8 {
    if h: idx.to_nat() < xs.len() { xs[idx] } else { 0 }
}

// Medium UTF-8-style leaf helper (~55 AST exprs, ~35 IR ops: above `tiny_budget = 12`
// and above `UPFRONT_SIZE = 45`, within `loop_single_budget = 64`).
fn utf8_width(xs: List<u8>, i, n: u64) → u64 {
    let b0 := byte_at(xs, i);
    if b0 < 0x80 {
        1
    } else if b0 < 0xc2 {
        0
    } else if b0 < 0xe0 {
        if i + 1 < n && (byte_at(xs, i + 1) & 0xc0) = 0x80 { 2 } else { 0 }
    } else if b0 < 0xf0 {
        let b1 := byte_at(xs, i + 1);
        let b2 := byte_at(xs, i + 2);
        let ok1 := if b0 = 0xe0 { 0xa0 <= b1 && b1 <= 0xbf } else if b0 = 0xed { 0x80 <= b1 && b1 <= 0x9f } else { (b1 & 0xc0) = 0x80 };
        if i + 2 < n && ok1 && (b2 & 0xc0) = 0x80 { 3 } else { 0 }
    } else {
        0
    }
}

fn hot_scan(xs: List<u8>, n: u64, fits: n.to_nat() <= xs.len()) → Bool {
    let mut i: u64 := 0;
    let mut fuel: u64 := n;
    while i < n && 0 < fuel decreasing fuel.to_nat() {
        let w := utf8_width(xs, i, n);
        if w = 0 {
            return false;
        }
        i := i + w;
        fuel := fuel - 1;
    }
    i = n
}

fn cold_pair(xs: List<u8>, i, j, n: u64) → u64 {
    utf8_width(xs, i, n) + utf8_width(xs, j, n)
}
"#;
    at.write("scan.hthr", source);
    let said = at.beside(&[
        "build", "scan.hthr",
        "--export", "hot_scan",
        "--export", "cold_pair",
        "--obj", "scan.o",
        "--proof", "proof.hthr",
        "--report",
    ]);
    assert!(said.contains("utf8_width is a routine of its own, since it is large enough for a routine of its own"), "{said}");
    at.beside(&["check", "proof.hthr"]);

    // Hot loop caller (`scan::hot_scan` behind the precondition guard) must have re-inlined `utf8_width`
    // (zero `call` instructions in the entire loop body!).
    let hot_asm = disassembly_of(&at, "scan.o", "scan::hot_scan");
    assert!(!hot_asm.contains("\tcall"), "expected scan::hot_scan to inline utf8_width into its loop:\n{hot_asm}");

    // Cold multi-call caller must keep `utf8_width` out-of-line (at least two `call` instructions).
    let cold_asm = disassembly_of(&at, "scan.o", "cold_pair");
    let cold_calls = cold_asm.lines().filter(|l| l.contains("\tcall")).count();
    assert!(cold_calls >= 2, "expected cold_pair to keep out-of-line calls to utf8_width:\n{cold_asm}");
}
