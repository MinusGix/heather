//! Exercise the actual exported bytes through the host assembler and linker.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::process::Command;

#[test]
fn source_to_native_binary() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = root.join(format!("target/native-integration-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&output).unwrap();
    let assembly = output.join("mix.s");
    let tsv = output.join("timings.tsv");
    let result = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["compile-x86", "examples/x86-native/word_mix.hthr", "mix", "-o"])
        .arg(&assembly).args(heather_cli::showcase::native_image_args())
        .arg("--item-timings").arg(&tsv)
        .output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    item_timings_cover_the_certificate(&tsv, &output.join("mix.certificate.hthr"));
    assert!(!output.join("mix.certificate.unchecked.hthr").exists(), "a published certificate has no unchecked copy");
    assert!(!output.join("timings.open.tsv").exists(), "and a finished build no open scopes");
    let binary = output.join("mix");
    let linked = Command::new("cc").current_dir(&root)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "examples/x86-native/main.c"])
        .arg(&assembly).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let native = Command::new(&binary).output().unwrap();
    assert!(native.status.success(), "{}", String::from_utf8_lossy(&native.stdout));
    assert!(String::from_utf8_lossy(&native.stdout).contains("10005 native cases passed"));
    std::fs::remove_dir_all(output).unwrap();
}

/// `--item-timings` is attribution, so its table must account for every
/// declaration of the certificate it was asked about — a table that silently
/// omits the expensive ones would mislead exactly where it is consulted.
///
/// The certificate goes through the semantic session, so a run at an
/// unchanged compiler replays its image from `target/native-test-images`:
/// then nothing was elaborated and the module row, carrying the replay's
/// decode and recheck, is the whole account. The per-declaration check runs
/// whenever the certificate was elaborated — every first run after a change
/// to the compiler or the generator.
fn item_timings_cover_the_certificate(tsv: &std::path::Path, certificate: &std::path::Path) {
    let table = std::fs::read_to_string(tsv).unwrap();
    let mut lines = table.lines();
    let header: Vec<&str> = lines.next().unwrap().split('\t').collect();
    assert_eq!(&header[..5], ["scope", "module", "item", "total_ns", "other_ns"]);
    assert!(header.contains(&"kernel_gate_ns"), "the gate keeps a column of its own");
    assert!(header.contains(&"conv_misses"), "the kernel's counters are columns too");
    let column = |name: &str| header.iter().position(|h| *h == name).unwrap();
    let (decode, recheck) = (column("image_decode_ns"), column("image_recheck_ns"));
    let mut rows = std::collections::HashSet::new();
    let mut replayed = None;
    for line in lines {
        let cells: Vec<&str> = line.split('\t').collect();
        assert_eq!(cells.len(), header.len(), "row {line:?}");
        cells[3].parse::<u64>().unwrap();
        if cells[0] == "item" && cells[1] == "mix_native_certificate" {
            rows.insert(cells[2].to_string());
        }
        if cells[0] == "module" && cells[1] == "mix_native_certificate" {
            replayed = Some(cells[decode] != "0" && cells[recheck] != "0");
        }
    }
    let replayed = replayed.expect("the certificate has a module row");
    if rows.is_empty() {
        assert!(replayed, "an elaborated certificate has item rows; this one has none and no replay either");
        return;
    }
    let source = std::fs::read_to_string(certificate).unwrap();
    let mut declarations = 0;
    for line in source.lines() {
        let Some(rest) = line.strip_prefix("theorem ").or_else(|| line.strip_prefix("fn ")) else { continue };
        let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        assert!(rows.contains(&name), "no timing row for `{name}`");
        declarations += 1;
    }
    assert!(declarations > 1, "the certificate declares more than one item");
    let mut imports = std::collections::HashSet::new();
    // Import rows name the module, even for selective imports such as
    // `bytes_level::{Program, Routine}`.
    for import in heather_syntax::leading_imports(&source) {
        let module = import.module;
        assert!(rows.contains(&format!("import {module}")), "no timing row for `import {module}`");
        imports.insert(module);
    }
    assert!(!imports.is_empty());
    assert!(rows.len() >= declarations + imports.len(), "{} rows for {declarations} declarations", rows.len());
    assert!(rows.iter().any(|name| name == "mix_native_bytes"));
}

/// A certificate is a theorem about the source function, so an axiom the
/// function's body reaches is a premise of it. `compile-x86` publishes
/// neither the bytes nor the certificate for such a program, and names the
/// axiom (issues/compile-x86-certifies-over-axioms.md).
#[test]
fn a_program_that_rests_on_an_axiom_is_not_certified() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let output = root.join(format!("target/native-assumed-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&output).unwrap();
    let assembly = output.join("mix.s");
    let result = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["compile-x86", "crates/cli/tests/fixtures/assumed_mix.hthr", "mix", "-o"])
        .arg(&assembly).args(heather_cli::showcase::native_image_args())
        .output().unwrap();
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "certified over an axiom: {stderr}");
    assert!(stderr.contains("rests on the axiom `assumed_mix::sum_keeps_order`"), "{stderr}");
    assert!(!assembly.exists(), "no bytes are published");
    assert!(!output.join("mix.certificate.hthr").exists(), "and no certificate");
    std::fs::remove_dir_all(output).unwrap();
}

/// Running `compile-x86` outside a checkout without `--support-dir`,
/// `HEATHER_LIB_DIR`, or an installed `share/heather/lib` fails with an
/// explicit missing-library error rather than silently assuming a dev tree.
#[test]
fn missing_support_library_errors_explicitly() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = std::env::temp_dir().join(format!("heather-no-support-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&work).unwrap();
    let src = work.join("p.hthr");
    std::fs::write(&src, "import logic;\n").unwrap();
    let out = work.join("p.s");
    let result = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&work)
        .env_remove("HEATHER_LIB_DIR")
        .args(["compile-x86", "--no-daemon"])
        .arg(&src)
        .args(["f", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "expected failure without support library: {stderr}");
    assert!(stderr.contains("native support library not found"), "{stderr}");
    assert!(stderr.contains("--support-dir"), "{stderr}");
    assert!(stderr.contains("HEATHER_LIB_DIR"), "{stderr}");
    std::fs::remove_dir_all(&work).unwrap();
}

/// A source closure cannot silently substitute a modified module for one in
/// the selected native support library: both an imported sibling `logic.hthr`
/// (ambiguous against the support root) and a root `logic.hthr` with different
/// bytes are refused before any checking or code generation runs.
#[test]
fn substituted_support_module_is_refused() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = std::env::temp_dir().join(format!("heather-sub-support-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&work).unwrap();
    let tampered = work.join("logic.hthr");
    std::fs::write(&tampered, "// tampered logic module\n").unwrap();
    let src = work.join("p.hthr");
    std::fs::write(&src, "import logic;\n").unwrap();
    let out = work.join("p.s");

    // 1. Imported sibling attempting to shadow `logic` is refused.
    let imported = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&work)
        .env_remove("HEATHER_LIB_DIR")
        .args(["compile-x86", "--no-daemon", "--support-dir"])
        .arg(root.join("lib"))
        .arg(&src)
        .args(["f", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    let imported_err = String::from_utf8_lossy(&imported.stderr);
    assert!(!imported.status.success(), "expected refusal for imported logic.hthr: {imported_err}");
    assert!(
        imported_err.contains("two files claim the module name `logic`")
            || imported_err.contains("differs from the selected native support library"),
        "expected substitution refusal, got: {imported_err}"
    );
    assert!(!out.exists(), "no output published on imported substitution refusal");

    // 2. Root module named `logic` with differing bytes is refused by content check.
    let direct = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&work)
        .env_remove("HEATHER_LIB_DIR")
        .args(["compile-x86", "--no-daemon", "--support-dir"])
        .arg(root.join("lib"))
        .arg(&tampered)
        .args(["f", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    let direct_err = String::from_utf8_lossy(&direct.stderr);
    assert!(!direct.status.success(), "expected refusal for direct logic.hthr: {direct_err}");
    assert!(
        direct_err.contains("differs from the selected native support library"),
        "expected content-mismatch refusal, got: {direct_err}"
    );
    assert!(!out.exists(), "no output published on direct substitution refusal");

    std::fs::remove_dir_all(&work).unwrap();
}

/// `HEATHER_LIB_DIR` and `--support-dir` both locate the support corpus when
/// invoked outside the repository root (verified via `warm-native --list`,
/// which runs the full discovery + loader path without a cold certificate).
#[test]
fn support_dir_flag_and_env_work_out_of_tree() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let lib = root.join("lib");
    let example = root.join("examples/x86-native/word_mix.hthr");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = std::env::temp_dir().join(format!("heather-oot-support-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&work).unwrap();

    // Via --support-dir
    let by_flag = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&work)
        .env_remove("HEATHER_LIB_DIR")
        .args(["warm-native"])
        .arg(&example)
        .args(["--list", "--support-dir"])
        .arg(&lib)
        .output()
        .unwrap();
    assert!(by_flag.status.success(), "{}", String::from_utf8_lossy(&by_flag.stderr));
    assert!(String::from_utf8_lossy(&by_flag.stdout).contains("word_mix"));

    // Via HEATHER_LIB_DIR
    let by_env = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&work)
        .env("HEATHER_LIB_DIR", &lib)
        .args(["warm-native"])
        .arg(&example)
        .arg("--list")
        .output()
        .unwrap();
    assert!(by_env.status.success(), "{}", String::from_utf8_lossy(&by_env.stderr));
    assert!(String::from_utf8_lossy(&by_env.stdout).contains("word_mix"));

    std::fs::remove_dir_all(&work).unwrap();
}

#[test]
fn warm_through_includes_the_whole_cycle_and_stops_before_its_client() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root.join(format!("target/native-warm-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Keep the expensive support images shared, with a fresh cycle for each run.
    std::fs::write(dir.join("warm_a.hthr"), format!("import warm_b; fn a_value() -> Nat {{ b_value_{nonce}() }}")).unwrap();
    std::fs::write(dir.join("warm_b.hthr"), format!("import warm_a; fn b_value_{nonce}() -> Nat {{ 1 }}")).unwrap();
    let client = dir.join("warm_c.hthr");
    std::fs::write(&client, "import warm_a; fn c_value() -> Nat { a_value() }").unwrap();
    let warm = |flags: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args(["native", "warm"]).arg(&client).arg("-L").arg(&dir)
            .args(heather_cli::showcase::native_image_args()).args(flags)
            .output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stdout).unwrap()
    };
    assert_eq!(warm(&["--unbuilt"]), "warm_a\nwarm_b\nwarm_c\n");
    warm(&["--through", "warm_a"]);
    assert_eq!(warm(&["--unbuilt"]), "warm_c\n");
    warm(&[]);
    assert_eq!(warm(&["--unbuilt"]), "");
    std::fs::remove_dir_all(dir).unwrap();
}
