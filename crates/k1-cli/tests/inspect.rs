//! Integration tests for `heather inspect`:
//! - Structural ELF64 + security + `.note.heather` inspection across `ET_EXEC`,
//!   static PIE (`--pie`), `--stack segment`, `.o`, `.a`, and linked C executables.
//! - Honest epistemic labeling (`UNVERIFIED CLAIM` without `--proof`, `VERIFIED` /
//!   `VERIFIED WITH AXIOMS` with kernel-checked `--proof` + byte-for-byte identity).
//! - Tamper detection (1-bit flip rejected with exact differing offset),
//!   axiom gating (`extern C fn` requires `--allow-axioms`), `--replay`, and `--strict`.
mod place;
use place::{Place, ROOT};
use std::{fs, process::Command};

fn run_inspect(at: &Place, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .arg("inspect")
        .args(args)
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

fn run_inspect_checked(at: &Place, args: &[&str]) -> (bool, String, String) {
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

#[test]
fn inspect_executables_pie_notes_proof_and_tamper_detection() {
    let at = Place::new("inspect_exec_pie");
    at.write(
        "echo.hthr",
        "import std::std;\nimport std::world::output;\nfn main(out: &mut Output) → u8 { match out.write(b\"ok\\n\") { Ok(_) => 0, Err(_) => 1 } }\n",
    );

    // 1. ET_EXEC with --note and --proof
    at.beside(&[
        "build", "echo.hthr", "--note", "--out", "echo_exec", "--proof", "echo_exec.proof.hthr",
    ]);

    let (ok, stdout, stderr) = run_inspect(&at, &["echo_exec", "--notes", "--strict"]);
    assert!(ok, "inspect echo_exec failed:\n{stdout}{stderr}");
    assert!(stdout.contains("UNVERIFIED CLAIM"), "must mark embedded note unverified without --proof:\n{stdout}");
    assert!(stdout.contains("valid (deep code 0)"), "{stdout}");
    assert!(stdout.contains("ET_EXEC"), "{stdout}");
    assert!(stdout.contains("W^X=clean"), "{stdout}");
    assert!(stdout.contains("NX-stack=yes"), "{stdout}");
    assert!(stdout.contains("NT_HEATHER_CONTRACT"), "{stdout}");
    assert!(stdout.contains("NT_HEATHER_PROOF"), "{stdout}");

    // 2. Kernel-checked --proof + byte-for-byte verification (note: dotted filename `echo_exec.proof.hthr`!)
    let (ok, stdout, stderr) = run_inspect_checked(&at, &["echo_exec", "--proof", "echo_exec.proof.hthr"]);
    assert!(ok, "inspect --proof echo_exec failed:\n{stdout}{stderr}");
    assert!(stdout.contains("VERIFIED (executable, 0 axioms, byte-for-byte match to `Proof::file`)"), "{stdout}");
    assert!(stdout.contains("Proof::made : Native::Standalone::MadeWithNotes"), "{stdout}");
    assert!(stdout.contains("checked:  notes"), "{stdout}");

    // 3. Static PIE with --stack segment + --note + --proof + JSON + --replay
    at.beside(&[
        "build", "echo.hthr", "--pie", "--stack", "segment", "--note", "--out", "echo_pie", "--proof", "echo_pie_proof.hthr",
    ]);
    let (ok, stdout, stderr) = run_inspect_checked(&at, &["echo_pie", "--json", "--notes", "--proof", "echo_pie_proof.hthr", "--replay"]);
    assert!(ok, "inspect --pie --proof --replay failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["valid"].as_bool(), Some(true));
    assert_eq!(j["deep_error"].as_u64(), Some(0));
    assert_eq!(j["header"]["e_type"].as_u64(), Some(3)); // ET_DYN
    assert_eq!(j["security"]["wx_clean"].as_bool(), Some(true));
    assert_eq!(j["security"]["has_nx_stack"].as_bool(), Some(true));
    assert_eq!(j["security"]["has_interp"].as_bool(), Some(false));
    assert_eq!(j["security"]["is_static_pie"].as_bool(), Some(true));
    assert_eq!(j["has_heather_note"].as_bool(), Some(true));
    assert_eq!(j["verification"]["status"].as_str(), Some("VERIFIED"));
    assert_eq!(j["verification"]["kind"].as_str(), Some("executable"));
    assert_eq!(j["verification"]["bytes_matched"].as_bool(), Some(true));
    assert_eq!(j["verification"]["replayed"].as_bool(), Some(true));
    assert_eq!(j["verification"]["kernel_axioms"].as_u64(), Some(0));
    assert_eq!(j["verification"]["notes_proved"].as_bool(), Some(true));
    assert!(j["heather_contract"].is_object());
    assert!(j["heather_proof_receipt"].is_string());

    // 4. 1-bit tamper detection: flipping 1 bit in echo_exec must be rejected with exact offset!
    let mut tampered = fs::read(at.0.join("echo_exec")).unwrap();
    let flip_pos = 128usize.min(tampered.len() - 1);
    tampered[flip_pos] ^= 0x01;
    fs::write(at.0.join("echo_exec_tampered"), &tampered).unwrap();
    let (ok, stdout, stderr) = run_inspect_checked(&at, &["echo_exec_tampered", "--proof", "echo_exec.proof.hthr"]);
    assert!(!ok, "tampered binary must fail --proof:\n{stdout}{stderr}");
    let combined = format!("{stdout}{stderr}");
    assert!(combined.contains("BYTE MISMATCH"), "{combined}");
    assert!(combined.contains(&format!("0x{flip_pos:x}")), "expected offset 0x{flip_pos:x} in:\n{combined}");
}

#[test]
fn inspect_object_archive_linked_c_and_extern_c_axioms() {
    let at = Place::new("inspect_obj_arch");
    at.write(
        "math.hthr",
        "import std::word;\nfn add_one(x: u64) → u64 { x + 1 }\n",
    );

    // 1. Build .o + .a + .h + .rs + --note + --proof
    at.beside(&[
        "build",
        "math.hthr",
        "--export", "add_one",
        "--obj", "math.o",
        "--archive", "libmath.a",
        "--header", "math.h",
        "--rust", "math.rs",
        "--note",
        "--proof", "math_proof.hthr",
    ]);

    // Verify .o with --proof --json
    let (ok, stdout, stderr) = run_inspect_checked(&at, &["math.o", "--proof", "math_proof.hthr", "--json"]);
    assert!(ok, "inspect math.o --proof failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["verification"]["status"].as_str(), Some("VERIFIED"));
    assert_eq!(j["verification"]["kind"].as_str(), Some("object"));
    assert_eq!(j["verification"]["notes_proved"].as_bool(), Some(true));
    assert_eq!(j["verification"]["header_abi_proved"].as_bool(), Some(true));
    assert_eq!(j["verification"]["rust_abi_proved"].as_bool(), Some(true));
    assert_eq!(j["has_heather_note"].as_bool(), Some(true));

    // Verify .a archive both unverified and with --proof
    let (ok, stdout, stderr) = run_inspect(&at, &["libmath.a", "--strict"]);
    assert!(ok, "inspect libmath.a failed:\n{stdout}{stderr}");
    assert!(stdout.contains("GNU/SysV ar"), "{stdout}");
    assert!(stdout.contains("add_one"), "{stdout}");

    let (ok, stdout, stderr) = run_inspect_checked(&at, &["libmath.a", "--proof", "math_proof.hthr"]);
    assert!(ok, "inspect libmath.a --proof failed:\n{stdout}{stderr}");
    assert!(stdout.contains("VERIFIED (archive, 0 axioms, byte-for-byte match to `Proof::archive`)"), "{stdout}");
    assert!(stdout.contains("Proof::archive_symtab_sound : Native::ArchiveSound"), "{stdout}");

    // Link math.o into a C executable and verify `.note.heather` survives linking!
    at.write(
        "main.c",
        "#include \"math.h\"\nint main(void) { return add_one(41) == 42 ? 0 : 1; }\n",
    );
    at.run("cc", &["-O2", "main.c", "math.o", "-o", "linked_app"]);
    let (ok, stdout, stderr) = run_inspect(&at, &["linked_app", "--notes", "--strict"]);
    assert!(ok, "inspect linked_app failed:\n{stdout}{stderr}");
    assert!(stdout.contains("UNVERIFIED CLAIM"), "linked C binary note must be labeled UNVERIFIED CLAIM:\n{stdout}");
    assert!(stdout.contains("NT_HEATHER_CONTRACT"), "{stdout}");

    // 2. extern C fn object: --proof refuses without --allow-axioms and accepts with --allow-axioms
    at.write(
        "ext.hthr",
        "import std::word;\nextern C fn c_double(x: u64) → u64;\nfn quad(x: u64) → u64 { c_double(c_double(x)) }\n",
    );
    at.beside(&[
        "build",
        "ext.hthr",
        "--export", "quad",
        "--obj", "ext.o",
        "--note",
        "--proof", "ext_proof.hthr",
    ]);

    let (ok, stdout, stderr) = run_inspect_checked(&at, &["ext.o", "--proof", "ext_proof.hthr"]);
    assert!(!ok, "extern C fn proof must be refused without --allow-axioms:\n{stdout}{stderr}");
    let combined = format!("{stdout}{stderr}");
    assert!(combined.contains("rests on axioms") && combined.contains("c_double"), "{combined}");

    let (ok, stdout, stderr) = run_inspect_checked(&at, &["ext.o", "--proof", "ext_proof.hthr", "--allow-axioms", "--json"]);
    assert!(ok, "extern C fn proof with --allow-axioms failed:\n{stdout}{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["verification"]["status"].as_str(), Some("VERIFIED_WITH_AXIOMS"));
    assert_eq!(j["verification"]["bytes_matched"].as_bool(), Some(true));
    assert!(j["verification"]["axioms"].as_array().unwrap().iter().any(|v| v.as_str() == Some("ext::c_double") || v.as_str() == Some("c_double")), "{j}");
}

#[test]
fn inspect_malformed_elf_and_strict_mode() {
    let at = Place::new("inspect_malformed");
    fs::write(at.0.join("bad.elf"), b"not an elf file at all").unwrap();

    // Malformed ELF exits non-zero while still emitting structured JSON with the exact error code.
    let (ok, stdout, stderr) = run_inspect(&at, &["bad.elf", "--json"]);
    assert!(!ok, "inspect bad.elf must exit non-zero:\n{stdout}{stderr}");
    assert!(stderr.contains("ERR_TOO_SHORT") || stderr.contains("code 1"), "{stderr}");
    let j: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(j["valid"].as_bool(), Some(false));
    assert_eq!(j["base_error"].as_u64(), Some(1)); // too short (< 64 bytes)

    // Valid `.o` built from raw assembly without `.note.GNU-stack`: passes normal inspect, rejected by --strict!
    at.write("no_nx.s", ".text\n.globl f\n.type f, @function\nf:\n  ret\n.size f, .-f\n");
    at.run("as", &["no_nx.s", "-o", "no_nx.o"]);
    let (ok, stdout, stderr) = run_inspect(&at, &["no_nx.o"]);
    assert!(ok, "valid no_nx.o should pass normal inspect:\n{stdout}{stderr}");
    assert!(stdout.contains("NX-stack=no"), "{stdout}");
    let (ok, stdout, stderr) = run_inspect(&at, &["no_nx.o", "--strict"]);
    assert!(!ok, "no_nx.o without .note.GNU-stack must fail --strict:\n{stdout}{stderr}");

    // Help text works cleanly.
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).args(["help", "inspect"]).output().unwrap();
    assert!(out.status.success());
    let help = String::from_utf8(out.stdout).unwrap();
    assert!(help.contains("--proof") && help.contains("--audit") && help.contains("--emit-proof"), "{help}");
}
