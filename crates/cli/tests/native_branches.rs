//! Native execution of both recursive branch shapes through ordinary export.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::process::Command;

#[test]
fn source_nested_conditionals_execute() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root.join(format!("target/native-branches-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let names = ["nested_true", "repeated_guard", "nested_false", "unsigned_threshold", "take_threshold", "keep_twice", "nudged", "composed", "either", "calls_either"];
    let queue = std::sync::Mutex::new((0..names.len()).collect::<std::collections::VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(idx) = queue.lock().unwrap().pop_front() else { break };
                let name = names[idx];
                let _slot = heather_cli::showcase::bounded_compile_slot();
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
                cmd.arg("compile-x86");
                if name == "repeated_guard" { cmd.arg("--explain-optimizer"); }
                let result = cmd.current_dir(&root)
                    .args(["examples/x86-native/branches.hthr", name, "-o"])
                    .arg(dir.join(format!("{name}.s"))).args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"])
                    .output().unwrap();
                assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
                let certificate = std::fs::read_to_string(dir.join(format!("{name}.certificate.hthr"))).unwrap();
                // Both reflectors feed the same checked translation and
                // placement proof for the entire program.
                for claim in ["_translation()", "_placed()", "_lowers()", "_agrees(", "_bytes()", "_entry_at()",
                    "_returns<M>", "_sysv_entry<M>(", "word_dag_complete(", "placed_word_computes<M>("] {
                    assert!(certificate.contains(claim), "missing {claim}: {}", String::from_utf8_lossy(&result.stderr));
                }
                if name == "repeated_guard" {
                    let report = String::from_utf8_lossy(&result.stdout);
                    assert!(report.contains("bytes-level optimization") && report.contains("pruned a branch"), "{report}");
                    assert!(certificate.contains("Edit::Prune") && certificate.contains("placed_replayed_runs_below("));
                    assert_eq!(certificate.matches("CmpRR(").count(), 1, "the second comparison should be gone");
                }
                // A runtime fn's program and agreement are its generator's, from
                // the `Compile` instances (docs/native/runtime-fn-setups-design.md §16.9).
                // The three whose tests call the Bool helper `unequal` are not
                // runtime fns yet: they agree through the decision tree the Rust
                // reflector compiles, spelled in source operations, made the source
                // by `split_all`.
                let reflected = matches!(name, "composed" | "either" | "calls_either");
                if reflected {
                    assert!(certificate.contains("_expands(") && certificate.contains("split_all"), "{name}: expansion route");
                } else {
                    assert!(certificate.contains(&format!("branches::{name}::agrees(")) && !certificate.contains("_expands("), "{name}: its Compile route");
                }
                assert!(certificate.contains(&format!("branches::{name}(")));
                assert!(!certificate.contains("StructuredArtifact"), "no per-function artifact");
                // A comparison only the branch reads is a CMP and a Jcc on its
                // flags, no SETcc bit; nudged's small constants are ADD immediates.
                if matches!(name, "unsigned_threshold" | "take_threshold" | "nudged") {
                    assert!(certificate.contains("CmpRR(") && !certificate.contains("SetBelow("), "{name}: compare-and-jump");
                }
                if name == "nudged" {
                    assert!(certificate.contains("AddRI32(Rdi"), "nudged: imm32 add");
                }
            });
        }
    });
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <stdio.h>
extern uint64_t repeated_guard(uint64_t, uint64_t);
extern uint64_t nested_true(uint64_t, uint64_t);
extern uint64_t nested_false(uint64_t, uint64_t);
extern uint64_t unsigned_threshold(uint64_t, uint64_t);
extern uint64_t take_threshold(uint64_t, uint64_t);
extern uint64_t keep_twice(uint64_t, uint64_t);
extern uint64_t nudged(uint64_t, uint64_t);
extern uint64_t composed(uint64_t, uint64_t);
extern uint64_t either(uint64_t, uint64_t);
extern uint64_t calls_either(uint64_t, uint64_t);
static uint64_t keep_below(uint64_t a, uint64_t b) { return a < (UINT64_C(1) << 32) ? a : a - (UINT64_C(1) << 32) + b; }
static int check(uint64_t a, uint64_t b) {
    uint64_t t = a < b ? (b < 10 ? a + b : b ^ a) : a - b;
    uint64_t f = a < b ? b + a : (a < 10 ? a | b : b - a);
    uint64_t u = a < (UINT64_C(1) << 32) ? a + b : a - b;
    uint64_t k = a < (UINT64_C(1) << 32) ? a + b : a - (UINT64_C(1) << 32) + b;
    return repeated_guard(a,b) == (a < b ? a + b : a - b) && nested_true(a,b) == t && nested_false(a,b) == f && unsigned_threshold(a,b) == u && take_threshold(a,b) == k && keep_twice(a,b) == keep_below(keep_below(a, b), b)
        && nudged(a,b) == (a < b ? a + 16 + (b - 1) : a + 65536 + (UINT64_C(1) << 31))
        && composed(a,b) == (a != b ? a + b : a - b)
        && either(a,b) == (a < b || (b == 7 && !((int64_t)a < (int64_t)b)) ? (b != a + b ? b - a : a) : (a ^ b))
        && calls_either(a,b) == either(b, a) + a;
}
int main(void) {
    uint64_t edges[] = {0, 1, 7, 9, 10, 11, (UINT64_C(1) << 32) - 1, UINT64_C(1) << 32, (UINT64_C(1) << 32) + 1, UINT64_MAX};
    for (unsigned i=0; i<10; ++i) for (unsigned j=0; j<10; ++j)
        if (!check(edges[i], edges[j])) return 1;
    uint64_t state = 1;
    for (unsigned i=0; i<10000; ++i) {
        state = state * UINT64_C(6364136223846793005) + 1;
        uint64_t a = state;
        state = state * UINT64_C(6364136223846793005) + 1;
        if (!check(a, state)) return 2;
    }
    puts("10100 pairs passed for every branch shape");
    return 0;
}
"#).unwrap();
    let binary = dir.join("branches");
    let linked = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(driver).arg(dir.join("repeated_guard.s")).arg(dir.join("nested_true.s")).arg(dir.join("nested_false.s")).arg(dir.join("unsigned_threshold.s")).arg(dir.join("take_threshold.s")).arg(dir.join("keep_twice.s")).arg(dir.join("nudged.s")).arg(dir.join("composed.s")).arg(dir.join("either.s")).arg(dir.join("calls_either.s"))
        .arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let result = Command::new(binary).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stdout));
    std::fs::remove_dir_all(dir).unwrap();
}
