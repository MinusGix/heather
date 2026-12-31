//! Integration tests for `heather inspect --audit` (automatic zero-axiom x86-64
//! foreign object-code verification) and `--emit-proof` -> `--proof` round-trip.
//!
//! Compiles real C (`gcc -O2`) and x86-64 assembly (`as`) `.o` files covering:
//! - Acyclic leaf & conditional-move (`cmov` feature discovery)
//! - Callee-saved register spills, stack frames (`leave`), and System V red zone
//! - Pure register loops & infinite spin loops (`pause; jmp`, partial safety `∀ k`)
//! - Bounded read-only & 2x-unrolled mutating buffer loops (`u8` / `u64`, terminating)
//! - Adversarial negative controls (unbounded pointer store, unresolved call relocation,
//!   callee-saved register clobber, unbalanced `rsp`, return-slot overwrite)
//! - End-to-end tamper resistance (1-bit `.o` flip & stripped `func_in_object` binding)
//! - Real native linking with Heather `extern C fn` + `--replay` kernel wire check.
mod place;
use place::{Place, ROOT};
use std::{fs, process::Command};

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run_inspect(at: &Place, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .arg("inspect")
        .args(args)
        .args(["--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
        .env("HEATHER_LIB_DIR", format!("{ROOT}/lib"))
        .current_dir(&at.0)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

const C_SUITE: &str = r#"
#include <stdint.h>

uint64_t c_add(uint64_t a, uint64_t b) { return a + b; }

uint64_t c_clamp(uint64_t x, uint64_t lo, uint64_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

uint64_t c_mix_loop(uint64_t x, uint64_t n) {
    for (uint64_t i = 0; i < n; i++) {
        x = (x ^ (i * 0x9e3779b97f4a7c15ULL)) + 1;
    }
    return x;
}

uint64_t c_sum_u64(const uint64_t *p, uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s += p[i];
    return s;
}

uint64_t c_sum_u8(const uint8_t *p, uint64_t n) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < n; i++) s += p[i];
    return s;
}

void c_xor_u8(uint8_t *p, uint64_t n, uint8_t k) {
    for (uint64_t i = 0; i < n; i++) p[i] ^= k;
}

void c_xor_u64(uint64_t *p, uint64_t n, uint64_t k) {
    for (uint64_t i = 0; i < n; i++) p[i] ^= k;
}

void c_fill_u8(uint8_t *p, uint64_t n, uint8_t v) {
    for (uint64_t i = 0; i < n; i++) p[i] = v;
}

/* Negative controls */
void c_bad_write(uint64_t *p) { *p = 42; }

extern uint64_t ext_helper(uint64_t);
uint64_t c_bad_call(uint64_t x) { return ext_helper(x) + 1; }
"#;

const C_FRAME: &str = r#"
#include <stdint.h>

uint64_t c_with_frame(uint64_t a, uint64_t b) {
    volatile uint64_t x = a;
    volatile uint64_t y = b;
    volatile uint64_t z = x + y;
    return z;
}
"#;

const ASM_CASES: &str = r#"
.text
.globl asm_spills
.type asm_spills, @function
asm_spills:
    push %r12
    push %rbx
    mov %rdi, %r12
    mov %rsi, %rbx
    lea (%r12,%rbx,1), %rax
    pop %rbx
    pop %r12
    ret
.size asm_spills, .-asm_spills

.globl asm_leave_frame
.type asm_leave_frame, @function
asm_leave_frame:
    push %rbp
    mov %rsp, %rbp
    sub $16, %rsp
    mov %rdi, -8(%rbp)
    mov %rsi, -16(%rbp)
    mov -8(%rbp), %rax
    add -16(%rbp), %rax
    leave
    ret
.size asm_leave_frame, .-asm_leave_frame

.globl asm_spin
.type asm_spin, @function
asm_spin:
    pause
    jmp asm_spin
.size asm_spin, .-asm_spin

/* Negative controls */
.globl asm_bad_clobber_rbx
.type asm_bad_clobber_rbx, @function
asm_bad_clobber_rbx:
    mov %rdi, %rbx
    mov %rbx, %rax
    ret
.size asm_bad_clobber_rbx, .-asm_bad_clobber_rbx

.globl asm_bad_unbalanced_rsp
.type asm_bad_unbalanced_rsp, @function
asm_bad_unbalanced_rsp:
    sub $8, %rsp
    ret
.size asm_bad_unbalanced_rsp, .-asm_bad_unbalanced_rsp

.globl asm_bad_overwrite_ret
.type asm_bad_overwrite_ret, @function
asm_bad_overwrite_ret:
    mov %rdi, (%rsp)
    ret
.size asm_bad_overwrite_ret, .-asm_bad_overwrite_ret
"#;

#[test]
fn foreign_audit_gcc_o2_all_classes_and_emit_proof_roundtrip() {
    if !has_tool("gcc") {
        return;
    }
    let at = Place::new("foreign_audit_gcc");
    at.write("suite.c", C_SUITE);
    at.run("gcc", &["-O2", "-fno-tree-vectorize", "-fno-builtin", "-c", "suite.c", "-o", "suite.o"]);

    let (ok, stdout, stderr) = run_inspect(
        &at,
        &["suite.o", "--audit", "--emit-proof", "suite_audit.hthr", "--json"],
    );
    assert!(ok, "audit suite.o failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    let audit = &j["audit"];
    assert_eq!(audit["audited_count"].as_u64(), Some(10));
    assert_eq!(audit["verified_count"].as_u64(), Some(8), "{audit}");
    assert_eq!(audit["refused_count"].as_u64(), Some(2), "{audit}");
    assert_eq!(audit["emitted_proof"].as_str(), Some("suite_audit.hthr"));

    let funcs = audit["functions"].as_array().unwrap();
    let find = |name: &str| funcs.iter().find(|f| f["name"].as_str() == Some(name)).unwrap();

    for name in ["c_add", "c_clamp", "c_mix_loop", "c_sum_u64", "c_sum_u8", "c_xor_u8", "c_xor_u64", "c_fill_u8"] {
        let f = find(name);
        assert_eq!(f["status"].as_str(), Some("VERIFIED"), "{name}: {f}");
        assert_eq!(f["kernel_axioms"].as_u64(), Some(0), "{name}: must have 0 axioms");
    }
    assert!(
        find("c_clamp")["required_features"].as_array().unwrap().iter().any(|v| v.as_str() == Some("cmov")),
        "c_clamp should detect cmov feature: {}",
        find("c_clamp"),
    );
    assert_eq!(find("c_mix_loop")["terminates"].as_bool(), Some(false));
    for name in ["c_add", "c_clamp", "c_sum_u64", "c_sum_u8", "c_xor_u8", "c_xor_u64", "c_fill_u8"] {
        assert_eq!(find(name)["terminates"].as_bool(), Some(true), "{name} should prove termination");
    }
    assert_eq!(find("c_xor_u8")["writable_contract"].as_str(), Some("buf(rdi, 1*rsi)"));
    assert_eq!(find("c_xor_u64")["writable_contract"].as_str(), Some("buf(rdi, 8*rsi)"));
    assert_eq!(find("c_fill_u8")["writable_contract"].as_str(), Some("buf(rdi, 1*rsi)"));

    // Negative controls must be refused with clear diagnostics.
    assert_eq!(find("c_bad_write")["status"].as_str(), Some("REFUSED"));
    assert!(find("c_bad_write")["refusal_reason"].as_str().unwrap().contains("escapes callee stack frame"));
    assert_eq!(find("c_bad_call")["status"].as_str(), Some("REFUSED"));
    assert!(find("c_bad_call")["refusal_reason"].as_str().unwrap().contains("unresolved relocation"));

    // Round-trip: verify emitted certificate byte-for-byte with --proof!
    let (ok, stdout, stderr) = run_inspect(&at, &["suite.o", "--proof", "suite_audit.hthr", "--json"]);
    assert!(ok, "inspect --proof suite_audit.hthr failed:\n{stdout}{stderr}");
    let vj: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    let v = &vj["verification"];
    assert_eq!(v["status"].as_str(), Some("VERIFIED"));
    assert_eq!(v["kind"].as_str(), Some("foreign-audit"));
    assert_eq!(v["target_decl"].as_str(), Some("ForeignAudit::object_bytes"));
    assert_eq!(v["bytes_matched"].as_bool(), Some(true));
    assert_eq!(v["kernel_axioms"].as_u64(), Some(0));
    let thms: Vec<&str> = v["theorems"].as_array().unwrap().iter().map(|t| t.as_str().unwrap()).collect();
    for name in ["c_add", "c_clamp", "c_mix_loop", "c_sum_u64", "c_sum_u8", "c_xor_u8", "c_xor_u64", "c_fill_u8"] {
        assert!(thms.iter().any(|t| t.contains(&format!("ForeignAudit::{name}::func_in_object"))), "missing func_in_object for {name}");
        assert!(thms.iter().any(|t| t.contains(&format!("ForeignAudit::{name}::code_bytes"))), "missing code_bytes for {name}");
        assert!(thms.iter().any(|t| t.contains(&format!("ForeignAudit::{name}::code_right"))), "missing code_right for {name}");
    }

    // Tamper test 1: 1-bit flip in suite.o is rejected with BYTE MISMATCH.
    let mut tampered = fs::read(at.0.join("suite.o")).unwrap();
    tampered[64] ^= 0x01;
    fs::write(at.0.join("suite_tampered.o"), &tampered).unwrap();
    let (ok, stdout, stderr) = run_inspect(&at, &["suite_tampered.o", "--proof", "suite_audit.hthr"]);
    assert!(!ok, "tampered suite.o must fail --proof:\n{stdout}{stderr}");
    assert!(format!("{stdout}{stderr}").contains("BYTE MISMATCH"));

    // Tamper test 2: stripping `func_in_object` from certificate must be rejected (prevents ELF-slice spoofing).
    let cert_text = at.read("suite_audit.hthr");
    let stripped: String = cert_text
        .lines()
        .filter(|l| !l.contains("theorem func_in_object:"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    at.write("suite_audit_noslice.hthr", &stripped);
    let (ok, stdout, stderr) = run_inspect(&at, &["suite.o", "--proof", "suite_audit_noslice.hthr"]);
    assert!(!ok, "certificate missing func_in_object must be refused:\n{stdout}{stderr}");
    assert!(format!("{stdout}{stderr}").contains("func_in_object"), "{stdout}{stderr}");
}

#[test]
fn foreign_audit_stack_frames_spills_redzone_spin_and_adversarial_asm() {
    if !has_tool("gcc") || !has_tool("as") {
        return;
    }
    let at = Place::new("foreign_audit_frames");

    // 1. Real GCC frame-pointer + red-zone function (`c_with_frame`) passes --audit --strict + --emit-proof round-trip.
    at.write("frame.c", C_FRAME);
    at.run("gcc", &["-O2", "-fno-omit-frame-pointer", "-fno-stack-protector", "-c", "frame.c", "-o", "frame.o"]);
    let (ok, stdout, stderr) = run_inspect(
        &at,
        &["frame.o", "--audit", "--strict", "--emit-proof", "frame_audit.hthr", "--json"],
    );
    assert!(ok, "frame.o --audit --strict failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["audit"]["verified_count"].as_u64(), Some(1));
    assert_eq!(j["audit"]["refused_count"].as_u64(), Some(0));
    let f = &j["audit"]["functions"][0];
    assert_eq!(f["name"].as_str(), Some("c_with_frame"));
    assert_eq!(f["status"].as_str(), Some("VERIFIED"));
    assert!(f["stack_depth"].as_u64().unwrap() >= 24, "{f}");

    let (ok, stdout, stderr) = run_inspect(&at, &["frame.o", "--proof", "frame_audit.hthr"]);
    assert!(ok, "frame.o --proof failed:\n{stdout}{stderr}");
    assert!(stdout.contains("VERIFIED (foreign-audit, 0 axioms"), "{stdout}");

    // 2. Hand-written x86-64 assembly: spills, leave frame, infinite spin, and 3 adversarial negative controls.
    at.write("cases.s", ASM_CASES);
    at.run("as", &["cases.s", "-o", "cases.o"]);
    let (ok, stdout, stderr) = run_inspect(&at, &["cases.o", "--audit", "--json"]);
    assert!(ok, "cases.o --audit failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["audit"]["audited_count"].as_u64(), Some(6));
    assert_eq!(j["audit"]["verified_count"].as_u64(), Some(3), "{j}");
    assert_eq!(j["audit"]["refused_count"].as_u64(), Some(3), "{j}");
    let funcs = j["audit"]["functions"].as_array().unwrap();
    let find = |name: &str| funcs.iter().find(|f| f["name"].as_str() == Some(name)).unwrap();

    assert_eq!(find("asm_spills")["status"].as_str(), Some("VERIFIED"));
    assert_eq!(find("asm_spills")["stack_depth"].as_u64(), Some(16));
    assert_eq!(find("asm_leave_frame")["status"].as_str(), Some("VERIFIED"));
    assert_eq!(find("asm_leave_frame")["stack_depth"].as_u64(), Some(24));
    assert_eq!(find("asm_spin")["status"].as_str(), Some("VERIFIED"));
    assert_eq!(find("asm_spin")["terminates"].as_bool(), Some(false));

    assert_eq!(find("asm_bad_clobber_rbx")["status"].as_str(), Some("REFUSED"));
    assert!(find("asm_bad_clobber_rbx")["refusal_reason"].as_str().unwrap().contains("callee-saved"));
    assert_eq!(find("asm_bad_unbalanced_rsp")["status"].as_str(), Some("REFUSED"));
    assert!(find("asm_bad_unbalanced_rsp")["refusal_reason"].as_str().unwrap().contains("unbalanced rsp"));
    assert_eq!(find("asm_bad_overwrite_ret")["status"].as_str(), Some("REFUSED"));
    assert!(find("asm_bad_overwrite_ret")["refusal_reason"].as_str().unwrap().contains("escapes callee stack frame"));

    // --audit-fn succeeds on verified symbol and fails on refused symbol; --strict fails when any symbol is refused.
    let (ok, stdout, stderr) = run_inspect(&at, &["cases.o", "--audit-fn", "asm_spills"]);
    assert!(ok, "--audit-fn asm_spills should exit 0:\n{stdout}{stderr}");
    let (ok, stdout, stderr) = run_inspect(&at, &["cases.o", "--audit-fn", "asm_bad_clobber_rbx"]);
    assert!(!ok, "--audit-fn asm_bad_clobber_rbx must fail:\n{stdout}{stderr}");
    let (ok, stdout, stderr) = run_inspect(&at, &["cases.o", "--audit", "--strict"]);
    assert!(!ok, "--audit --strict on cases.o must fail:\n{stdout}{stderr}");
}

#[test]
fn foreign_audit_replays_and_links_with_extern_c_fn() {
    if !has_tool("gcc") {
        return;
    }
    let at = Place::new("foreign_audit_link");

    // 1. Compile real C `c_add` with gcc -O2, audit & emit zero-axiom certificate, and replay in k1-arena!
    at.write("c_add.c", "#include <stdint.h>\nuint64_t c_add(uint64_t a, uint64_t b) { return a + b; }\n");
    at.run("gcc", &["-O2", "-c", "c_add.c", "-o", "c_add.o"]);

    let (ok, stdout, stderr) = run_inspect(
        &at,
        &["c_add.o", "--audit", "--strict", "--emit-proof", "c_add_audit.hthr"],
    );
    assert!(ok, "c_add.o audit failed:\n{stdout}{stderr}");
    assert!(stdout.contains("[VERIFIED] c_add"), "{stdout}");

    let (ok, stdout, stderr) = run_inspect(
        &at,
        &["c_add.o", "--proof", "c_add_audit.hthr", "--replay"],
    );
    assert!(ok, "c_add.o --proof --replay failed:\n{stdout}{stderr}");
    assert!(stdout.contains("VERIFIED (foreign-audit, 0 axioms, byte-for-byte match to `ForeignAudit::object_bytes`, replayed)"), "{stdout}");

    // 2. Link the audited `c_add.o` with a Heather `extern C fn` caller and run the native binary!
    at.write(
        "caller.hthr",
        "import std::word;\nextern C fn c_add(a, b: u64) → u64;\nfn plus_ten(a, b: u64) → u64 { c_add(a, b) + 10 }\n",
    );
    at.beside(&[
        "build", "caller.hthr", "--export", "plus_ten", "--obj", "caller.o", "--header", "caller.h",
    ]);
    at.write(
        "main.c",
        "#include \"caller.h\"\nint main(void) { return plus_ten(19, 13) == 42 ? 0 : 1; }\n",
    );
    at.run("cc", &["-O2", "main.c", "caller.o", "c_add.o", "-o", "app"]);
    at.run("./app", &[]);
}
