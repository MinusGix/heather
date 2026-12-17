//! Integration tests for `heather export-k0` (`crates/cli/src/export_k0.rs`).

use std::path::{Path, PathBuf};
use std::process::Command;

use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::wire::decode;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn heather(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("run heather");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("heather-export-k0-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn export_to_file_and_stdout_and_prune_root() {
    let dir = temp_dir("basic");
    let src = dir.join("sample.hthr");
    let full_out = dir.join("full.k0");
    let pruned_out = dir.join("pruned.k0");
    std::fs::write(
        &src,
        "fn add(a: Nat, b: Nat) → Nat { match a { Zero => b, Succ(k) => Succ(add(k, b)) } }\n\
         fn double(n: Nat) → Nat { add(n, n) }\n\
         theorem double_two(): double(2) = 4 { refl }\n\
         theorem add_zero_l(n: Nat): add(0, n) = n { refl }\n",
    )
    .expect("write sample.hthr");

    // 1. Export full closure to file with --strict (isolated with -L <dir>).
    let (code, stdout, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--strict",
        "-o",
        full_out.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert!(stdout.is_empty(), "expected empty stdout with -o, got: {stdout}");
    assert!(stderr.contains("export-k0:"), "stderr: {stderr}");
    assert!(stderr.contains("k0-check:"), "stderr: {stderr}");

    let wire = std::fs::read_to_string(&full_out).expect("read full.k0");
    let full_decls = decode(&wire).expect("decode full.k0");
    assert!(full_decls.iter().any(|d| d.name == "sample::double_two"));
    assert!(full_decls.iter().any(|d| d.name == "sample::add_zero_l"));

    // 2. Export to stdout (omitting -o) produces clean decodable .k0 on stdout.
    let (code, stdout, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--root",
        "sample::double_two",
        "--strict",
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert!(stdout.starts_with("k0 1\n"), "stdout: {stdout}");
    assert!(stderr.contains("export-k0:"), "stderr: {stderr}");
    let stdout_decls = decode(&stdout).expect("decode stdout .k0");
    assert!(stdout_decls.iter().any(|d| d.name == "sample::double_two"));
    assert!(!stdout_decls.iter().any(|d| d.name == "sample::add_zero_l"));
    assert!(stdout_decls.len() < full_decls.len());

    // 3. Export pruned root to file and independently check via K0.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--root",
        "sample::double_two",
        "-o",
        pruned_out.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    let pruned_wire = std::fs::read_to_string(&pruned_out).expect("read pruned.k0");
    let pruned_decls = decode(&pruned_wire).expect("decode pruned.k0");
    let report = check_env(
        &pruned_decls,
        CheckConfig {
            fuel_per_decl: 5_000_000,
            allow_axioms: false,
            max_level: None,
        },
    );
    assert_eq!(report.verified_count(), pruned_decls.len());
    let root_idx = pruned_decls
        .iter()
        .position(|d| d.name == "sample::double_two")
        .unwrap();
    assert_eq!(report.statuses[root_idx], DeclStatus::Verified);

    // 4. Missing --root fails cleanly.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--root",
        "sample::does_not_exist",
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("not found"), "stderr: {stderr}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn refused_decls_require_root_or_allow_refused() {
    let dir = temp_dir("refused");
    let src = dir.join("poly.hthr");
    let out = dir.join("poly.k0");
    // Codata (`M`-types) sit outside K0's inductive fragment.
    std::fs::write(
        &src,
        "fn keep(n: Nat) → Nat { Succ(n) }\n\
         theorem keep_ok(): keep(1) = 2 { refl }\n\
         codata Stream { SCons(head: Nat, tail: Stream) }\n\
         fn id_stream(s: Stream) → Stream { s }\n",
    )
    .expect("write poly.hthr");

    // Without --root or --allow-refused, bridge refusal fails.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "-o",
        out.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("bridge refused"), "stderr: {stderr}");
    assert!(stderr.contains("poly::id_stream"), "stderr: {stderr}");

    // With --allow-refused, supported declarations export and check cleanly.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--allow-refused",
        "--strict",
        "-o",
        out.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert!(stderr.contains("1 refused"), "stderr: {stderr}");

    // With --root pointing at a supported declaration, unrelated refused decls are tolerated.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--root",
        "poly::keep_ok",
        "--strict",
        "-o",
        out.to_str().unwrap(),
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");

    // With --root pointing at the refused declaration, fails with the refusal reason.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--root",
        "poly::id_stream",
        src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("was refused by the K0 bridge"), "stderr: {stderr}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn fuel_skipping_and_axiom_rejection() {
    let dir = temp_dir("check_modes");
    let fuel_src = dir.join("fuel.hthr");
    let axiom_src = dir.join("ax.hthr");
    let cache_dir = dir.join("cache");
    let out = dir.join("out.k0");

    std::fs::write(
        &fuel_src,
        "fn add(a: Nat, b: Nat) → Nat { match a { Zero => b, Succ(k) => Succ(add(k, b)) } }\n\
         theorem big(): add(20, 20) = 40 { refl }\n",
    )
    .expect("write fuel.hthr");
    std::fs::write(&axiom_src, "axiom nope(): Nat;\n").expect("write ax.hthr");

    // Exhausting fuel: a declaration the core kernel did not finish is not
    // checked, so `--check` fails as `--strict` does.
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--cache-dir",
        cache_dir.to_str().unwrap(),
        "--root",
        "fuel::big",
        "--check",
        "--fuel",
        "1",
        "-o",
        out.to_str().unwrap(),
        fuel_src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("0 rejected"), "stderr: {stderr}");
    assert!(stderr.contains("skipped-fuel"), "stderr: {stderr}");

    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--cache-dir",
        cache_dir.to_str().unwrap(),
        "--root",
        "fuel::big",
        "--strict",
        "--fuel",
        "1",
        "-o",
        out.to_str().unwrap(),
        fuel_src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("skipped-fuel"), "stderr: {stderr}");

    // Bodyless axiom is rejected when --check is enabled (allow_axioms: false).
    let (code, _, stderr) = heather(&[
        "export-k0",
        "-L",
        dir.to_str().unwrap(),
        "--check",
        "-o",
        out.to_str().unwrap(),
        axiom_src.to_str().unwrap(),
    ]);
    assert_eq!(code, Some(1), "stderr: {stderr}");
    assert!(stderr.contains("rejected"), "stderr: {stderr}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn usage_and_help_exit_codes() {
    // Help is the command's product, so it goes to stdout (`heather_cli::args`).
    let (code, stdout, stderr) = heather(&["export-k0", "--help"]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert!(stdout.contains("usage: heather export k0"), "stdout: {stdout}");

    let (code, _, stderr) = heather(&["export-k0"]);
    assert_eq!(code, Some(2), "stderr: {stderr}");
    assert!(stderr.contains("usage: heather export k0"), "stderr: {stderr}");

    let (code, _, stderr) = heather(&["export-k0", "--unknown-flag", "foo.hthr"]);
    assert_eq!(code, Some(2), "stderr: {stderr}");
    assert!(stderr.contains("unknown option"), "stderr: {stderr}");
}

#[test]
fn exports_stdlib_world_squash_strict() {
    let dir = temp_dir("world");
    let out = dir.join("world.k0");
    let (code, _, stderr) = heather(&[
        "export-k0",
        "--root",
        "world::Squash::exit",
        "--strict",
        "-o",
        out.to_str().unwrap(),
        "lib/std/core/world.hthr",
    ]);
    assert_eq!(code, Some(0), "stderr: {stderr}");
    assert!(stderr.contains("0 rejected"), "stderr: {stderr}");
    let wire = std::fs::read_to_string(&out).expect("read world.k0");
    let decls = decode(&wire).expect("decode world.k0");
    assert!(decls.iter().any(|d| d.name == "world::Squash::exit"));
    let _ = std::fs::remove_dir_all(&dir);
}
