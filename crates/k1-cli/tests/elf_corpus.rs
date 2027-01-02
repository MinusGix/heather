//! External ELF64 structural test corpus and native hillclimbing harness.
//!
//! Verifies provenance and `readelf` agreement across `vendor/elf-tests/` (vendored
//! permissively licensed upstream binaries from `m4b/goblin`, `cole14/rust-elf`, and
//! `golang/go` plus deterministic synthetic edge-case and malformed binaries), then
//! compiles Heather's own proved ELF64 Layer 1 + Layer 2 validators and entry counters
//! directly from `lib/native/elf/parse.hthr` to native x86-64 machine code via
//! `heather build` and runs them over the entire corpus, live `gcc`/`clang` outputs,
//! and Heather's own binaries.
mod place;
use place::{Place, ROOT};
use std::{collections::BTreeSet, fs, path::{Path, PathBuf}, process::Command};

/// C99 harness linked against Heather's proved `elf_val.o` + `elf_val.h`.
const C_HARNESS: &str = r#"
#include "elf_val.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (validate_elf64_u64(NULL, 0) != 1) {
        fprintf(stderr, "NULL/0 buffer: validate_elf64_u64 did not return 1\n");
        return 1;
    }
    if (validate_elf64_deep_u64(NULL, 0) != 1) {
        fprintf(stderr, "NULL/0 buffer: validate_elf64_deep_u64 did not return 1\n");
        return 1;
    }
    if (count_symbols_u64(NULL, 0) != 0 || count_relas_u64(NULL, 0) != 0 || count_dynamic_u64(NULL, 0) != 0
        || count_notes_u64(NULL, 0) != 0 || count_groups_u64(NULL, 0) != 0
        || wx_clean_u64(NULL, 0) != 0 || has_nx_stack_u64(NULL, 0) != 0 || has_interp_u64(NULL, 0) != 0
        || is_static_pie_u64(NULL, 0) != 0 || has_heather_note_u64(NULL, 0) != 0) {
        fprintf(stderr, "NULL/0 buffer: Layer 2 counters or security queries did not return 0\n");
        return 1;
    }
    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        if (!f) {
            perror(argv[i]);
            return 2;
        }
        if (fseek(f, 0, SEEK_END) != 0) {
            perror("fseek");
            fclose(f);
            return 2;
        }
        long sz = ftell(f);
        if (sz < 0) {
            perror("ftell");
            fclose(f);
            return 2;
        }
        if (fseek(f, 0, SEEK_SET) != 0) {
            perror("fseek");
            fclose(f);
            return 2;
        }
        uint8_t *buf = sz > 0 ? (uint8_t *)malloc((size_t)sz) : NULL;
        if (sz > 0 && !buf) {
            fprintf(stderr, "out of memory for %s\n", argv[i]);
            fclose(f);
            return 2;
        }
        if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
            perror("fread");
            free(buf);
            fclose(f);
            return 2;
        }
        fclose(f);
        uint64_t base = validate_elf64_u64(buf, (uint64_t)sz);
        uint64_t deep = validate_elf64_deep_u64(buf, (uint64_t)sz);
        uint64_t syms = count_symbols_u64(buf, (uint64_t)sz);
        uint64_t relas = count_relas_u64(buf, (uint64_t)sz);
        uint64_t dyn = count_dynamic_u64(buf, (uint64_t)sz);
        uint64_t notes = count_notes_u64(buf, (uint64_t)sz);
        uint64_t groups = count_groups_u64(buf, (uint64_t)sz);
        uint64_t wx = wx_clean_u64(buf, (uint64_t)sz);
        uint64_t nx = has_nx_stack_u64(buf, (uint64_t)sz);
        uint64_t interp = has_interp_u64(buf, (uint64_t)sz);
        uint64_t spie = is_static_pie_u64(buf, (uint64_t)sz);
        uint64_t hnote = has_heather_note_u64(buf, (uint64_t)sz);
        printf("%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%s\n",
            (unsigned long long)base,
            (unsigned long long)deep,
            (unsigned long long)syms,
            (unsigned long long)relas,
            (unsigned long long)dyn,
            (unsigned long long)notes,
            (unsigned long long)groups,
            (unsigned long long)wx,
            (unsigned long long)nx,
            (unsigned long long)interp,
            (unsigned long long)spie,
            (unsigned long long)hnote,
            argv[i]);
        free(buf);
    }
    return 0;
}
"#;

/// Small C program compiled with local toolchains in multiple ELF64 layouts
/// (`.o`, `-no-pie`, `-pie`, `-static`, `-s`).
const SAMPLE_C: &str = r#"
static int initialized_data = 42;
static int bss_buffer[1024];
static const char ro_banner[] = "heather-elf64-corpus";

int compute(int a, int b) {
    return a + b + initialized_data + bss_buffer[0] + (int)ro_banner[0];
}

int main(void) {
    return compute(1, 2) == 0 ? 1 : 0;
}
"#;

struct Fixture {
    path: String,
    origin: String,
    license: String,
    expected_valid: bool,
    expected_error: u64,
    expected_deep_error: u64,
    expected_e_type: Option<u64>,
    expected_e_machine: Option<u64>,
    expected_phnum: Option<u64>,
    expected_shnum: Option<u64>,
    notes: String,
}

fn corpus_root() -> PathBuf {
    Path::new(ROOT).join("vendor/elf-tests")
}

fn load_manifest() -> Vec<Fixture> {
    let text = fs::read_to_string(corpus_root().join("manifest.json")).unwrap();
    let json: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(json["schema_version"].as_u64(), Some(1), "unexpected manifest schema_version");
    json["fixtures"].as_array().unwrap().iter().map(|entry| {
        let expected_error = entry["expected_error"].as_u64().unwrap();
        let expected_deep_error = entry["expected_deep_error"].as_u64().unwrap_or(expected_error);
        Fixture {
            path: entry["path"].as_str().unwrap().to_owned(),
            origin: entry["origin"].as_str().unwrap().to_owned(),
            license: entry["license"].as_str().unwrap().to_owned(),
            expected_valid: entry["expected_valid"].as_bool().unwrap(),
            expected_error,
            expected_deep_error,
            expected_e_type: entry["expected_e_type"].as_u64(),
            expected_e_machine: entry["expected_e_machine"].as_u64(),
            expected_phnum: entry["expected_phnum"].as_u64(),
            expected_shnum: entry["expected_shnum"].as_u64(),
            notes: entry["notes"].as_str().unwrap().to_owned(),
        }
    }).collect()
}

fn has_tool(name: &str) -> bool {
    Command::new(name).arg("--version").output().is_ok_and(|out| out.status.success())
}

fn readelf_field<'a>(output: &'a str, key: &str) -> Option<&'a str> {
    output.lines().find_map(|line| {
        let (k, v) = line.split_once(':')?;
        (k.trim() == key).then_some(v.trim())
    })
}

fn assert_readelf_matches(path: &Path, e_type: Option<u64>, e_machine: Option<u64>, phnum: Option<u64>, shnum: Option<u64>) {
    let out = Command::new("readelf").env("LC_ALL", "C").args(["-h", "-l", "-S"]).arg(path).output().unwrap();
    assert!(out.status.success(), "readelf failed on {}: {}", path.display(), String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert_eq!(readelf_field(&stdout, "Class"), Some("ELF64"), "{}", path.display());
    assert!(readelf_field(&stdout, "Data").is_some_and(|d| d.contains("little endian")), "{}\n{stdout}", path.display());

    if let Some(t) = e_type {
        let tag = match t {
            0 => "NONE",
            1 => "REL",
            2 => "EXEC",
            3 => "DYN",
            4 => "CORE",
            other => panic!("unexpected expected_e_type {other} for {}", path.display()),
        };
        let got = readelf_field(&stdout, "Type").unwrap_or("");
        assert!(got.starts_with(tag), "{}: expected Type starting with `{tag}`, got `{got}`", path.display());
    }
    if let Some(m) = e_machine {
        let got = readelf_field(&stdout, "Machine").unwrap_or("");
        let expected_part = match m {
            62 => Some("X86-64"),
            183 => Some("AArch64"),
            243 => Some("RISC-V"),
            _ => None,
        };
        if let Some(part) = expected_part {
            assert!(got.contains(part), "{}: expected Machine containing `{part}`, got `{got}`", path.display());
        }
    }
    if let Some(expected_ph) = phnum {
        let got_ph = readelf_field(&stdout, "Number of program headers")
            .and_then(|v| v.split_whitespace().next())
            .and_then(|v| v.parse::<u64>().ok());
        assert_eq!(got_ph, Some(expected_ph), "{}: phnum mismatch", path.display());
    }
    if let Some(expected_sh) = shnum {
        let got_sh = readelf_field(&stdout, "Number of section headers")
            .and_then(|v| v.split_whitespace().next())
            .and_then(|v| v.parse::<u64>().ok());
        assert_eq!(got_sh, Some(expected_sh), "{}: shnum mismatch", path.display());
    }
}

fn parse_contains_count(line: &str) -> Option<u64> {
    let (_, after) = line.split_once(" contains ")?;
    after.split_whitespace().next()?.parse::<u64>().ok()
}

fn readelf_layer2_counts(path: &Path) -> (u64, u64, u64, u64, u64) {
    let out = Command::new("readelf").env("LC_ALL", "C").args(["-sW", "-rW", "-dW", "-n", "-g"]).arg(path).output().unwrap();
    assert!(
        out.status.success(),
        "readelf -sW -rW -dW -n -g failed on {}: {}",
        path.display(),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let (mut syms, mut relas, mut dyn_entries, mut notes, mut groups) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut in_notes_block = false;
    let mut in_notes_table = false;
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("Symbol table ") {
            in_notes_block = false;
            in_notes_table = false;
            syms += parse_contains_count(trimmed)
                .unwrap_or_else(|| panic!("bad Symbol table line `{trimmed}` for {}", path.display()));
        } else if trimmed.starts_with("Relocation section ") {
            in_notes_block = false;
            in_notes_table = false;
            relas += parse_contains_count(trimmed)
                .unwrap_or_else(|| panic!("bad Relocation section line `{trimmed}` for {}", path.display()));
        } else if trimmed.starts_with("Dynamic section ") {
            in_notes_block = false;
            in_notes_table = false;
            dyn_entries += parse_contains_count(trimmed)
                .unwrap_or_else(|| panic!("bad Dynamic section line `{trimmed}` for {}", path.display()));
        } else if trimmed.contains("group section [") && trimmed.contains(" contains ") {
            in_notes_block = false;
            in_notes_table = false;
            groups += 1;
        } else if trimmed.starts_with("Displaying notes found") {
            in_notes_block = true;
            in_notes_table = false;
        } else if in_notes_block && !in_notes_table && line.starts_with("  Owner") {
            in_notes_table = true;
        } else if in_notes_table {
            if trimmed.is_empty() || !line.starts_with("  ") {
                in_notes_block = false;
                in_notes_table = false;
            } else if line.as_bytes().get(2).is_some_and(|b| !b.is_ascii_whitespace()) {
                notes += 1;
            }
        }
    }
    (syms, relas, dyn_entries, notes, groups)
}

#[test]
fn elf_corpus_manifest_and_provenance() {
    let root = corpus_root();
    assert!(root.join("LICENSE").is_file(), "missing vendor/elf-tests/LICENSE");
    assert!(root.join("README.md").is_file(), "missing vendor/elf-tests/README.md");
    assert!(!fs::read_to_string(root.join("LICENSE")).unwrap().trim().is_empty());

    let fixtures = load_manifest();
    assert!(fixtures.len() >= 65, "expected >= 65 fixtures, got {}", fixtures.len());

    let mut seen_paths = BTreeSet::new();
    let mut seen_base_errors = BTreeSet::new();
    let mut seen_deep_errors = BTreeSet::new();
    let mut valid_count = 0usize;
    let mut invalid_count = 0usize;

    for fx in &fixtures {
        assert!(seen_paths.insert(fx.path.clone()), "duplicate manifest path: {}", fx.path);
        let full = root.join(&fx.path);
        assert!(full.is_file(), "manifest fixture missing on disk: {}", full.display());
        assert!(!fx.origin.trim().is_empty(), "empty origin for {}", fx.path);
        assert!(!fx.notes.trim().is_empty(), "empty notes for {}", fx.path);
        assert!(
            ["MIT", "Apache-2.0", "BSD-3-Clause", "BSD-2-Clause"].iter().any(|lic| fx.license.contains(lic)),
            "unexpected non-permissive license `{}` for {}",
            fx.license,
            fx.path,
        );
        if fx.expected_valid {
            assert_eq!(fx.expected_error, 0, "valid fixture {} must expect base error 0", fx.path);
            assert_eq!(fx.expected_deep_error, 0, "valid fixture {} must expect deep error 0", fx.path);
            assert!(fx.expected_e_type.is_some() && fx.expected_e_machine.is_some() && fx.expected_phnum.is_some() && fx.expected_shnum.is_some(),
                "valid fixture {} must record expected_e_type/e_machine/phnum/shnum", fx.path);
            valid_count += 1;
        } else {
            assert!(
                fx.expected_error != 0 || fx.expected_deep_error != 0,
                "invalid fixture {} must expect non-zero base or deep error code",
                fx.path,
            );
            invalid_count += 1;
        }
        seen_base_errors.insert(fx.expected_error);
        seen_deep_errors.insert(fx.expected_deep_error);
    }

    assert!(valid_count >= 26, "expected >= 26 valid fixtures, got {valid_count}");
    assert!(invalid_count >= 38, "expected >= 38 malformed/negative fixtures, got {invalid_count}");
    for code in 0..=15 {
        assert!(seen_base_errors.contains(&code), "corpus does not cover base error code {code}");
    }
    for code in 0..=25 {
        assert!(seen_deep_errors.contains(&code), "corpus does not cover deep error code {code}");
    }
}

#[test]
fn elf_corpus_valid_fixtures_match_readelf() {
    if !has_tool("readelf") {
        return;
    }
    let root = corpus_root();
    let fixtures = load_manifest();
    for fx in fixtures.iter().filter(|fx| fx.expected_valid) {
        assert_readelf_matches(&root.join(&fx.path), fx.expected_e_type, fx.expected_e_machine, fx.expected_phnum, fx.expected_shnum);
    }
}

struct Target {
    path: PathBuf,
    expected_base: u64,
    expected_deep: u64,
    check_readelf_counts: bool,
    label: String,
}

#[test]
fn proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains() {
    let at = Place::new("elf-corpus");
    let parse_hthr = format!("{ROOT}/lib/native/elf/parse.hthr");
    let said = at.ok(&[
        "build",
        &parse_hthr,
        "--export", "Elf::Raw::validate_elf64_u64",
        "--export", "Elf::Raw::validate_elf64_deep_u64",
        "--export", "Elf::Raw::count_symbols_u64",
        "--export", "Elf::Raw::count_relas_u64",
        "--export", "Elf::Raw::count_dynamic_u64",
        "--export", "Elf::Raw::count_notes_u64",
        "--export", "Elf::Raw::count_groups_u64",
        "--export", "Elf::Raw::wx_clean_u64",
        "--export", "Elf::Raw::has_nx_stack_u64",
        "--export", "Elf::Raw::has_interp_u64",
        "--export", "Elf::Raw::is_static_pie_u64",
        "--export", "Elf::Raw::has_heather_note_u64",
        "--obj", "elf_val.o",
        "--header", "elf_val.h",
    ]);
    assert!(
        said.contains("Compiling for x86-64 (x86-64-v1)") && said.contains("Proved: ") && said.contains("and the header matches the C99/System V ABI."),
        "{said}",
    );

    let header = at.read("elf_val.h");
    for sig in [
        "uint64_t validate_elf64_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t validate_elf64_deep_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t count_symbols_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t count_relas_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t count_dynamic_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t count_notes_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t count_groups_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t wx_clean_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t has_nx_stack_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t has_interp_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t is_static_pie_u64(const uint8_t *file, uint64_t file_length);",
        "uint64_t has_heather_note_u64(const uint8_t *file, uint64_t file_length);",
    ] {
        assert!(header.contains(sig), "missing `{sig}` in header:\n{header}");
    }

    at.write("driver.c", C_HARNESS);
    at.run("cc", &["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "driver.c", "elf_val.o", "-o", "elf_val_run"]);

    // Also build a Heather static PIE executable carrying `.note.heather` so `is_static_pie_u64`
    // and `has_heather_note_u64` are both exercised positively against the corpus harness.
    at.write(
        "pie_hi.hthr",
        "import std::std;\nimport std::world::output;\nfn main(out: &mut Output) → u8 { match out.write(b\"hi\\n\") { Ok(_) => 0, Err(_) => 1 } }\n",
    );
    at.ok(&["build", "pie_hi.hthr", "--pie", "--note", "--out", "pie_hi"]);

    // Compile live C binaries across available local compilers and layouts.
    at.write("sample.c", SAMPLE_C);
    let mut live_bins: Vec<PathBuf> = Vec::new();
    let mut compilers: Vec<&str> = Vec::new();
    for candidate in ["gcc", "clang"] {
        if has_tool(candidate) {
            compilers.push(candidate);
        }
    }
    if compilers.is_empty() {
        compilers.push("cc");
    }

    let use_readelf = has_tool("readelf");
    let modes: &[(&str, &[&str], Option<u64>)] = &[
        ("obj", &["-O2", "-c"], Some(1)),
        ("nopie", &["-O2", "-fno-pie", "-no-pie"], Some(2)),
        ("pie", &["-O2", "-fPIE", "-pie"], Some(3)),
        ("static", &["-O2", "-static"], Some(2)),
        ("stripped", &["-O2", "-s"], None),
    ];
    for compiler in compilers {
        for (tag, flags, expected_type) in modes {
            let out_name = format!("live_{compiler}_{tag}");
            let mut args: Vec<&str> = flags.to_vec();
            args.extend(["sample.c", "-o", &out_name]);
            at.run(compiler, &args);
            let out_path = at.0.join(&out_name);
            if use_readelf {
                assert_readelf_matches(&out_path, *expected_type, Some(62), None, None);
            }
            live_bins.push(out_path);
        }
    }

    // Also self-validate Heather's own proved `.o`, static PIE, the linked C harness, and `heather` itself.
    let self_bins = [
        at.0.join("elf_val.o"),
        at.0.join("pie_hi"),
        at.0.join("elf_val_run"),
        PathBuf::from(env!("CARGO_BIN_EXE_heather")),
    ];

    let root = corpus_root();
    let fixtures = load_manifest();

    let mut targets: Vec<Target> = Vec::new();
    for fx in &fixtures {
        targets.push(Target {
            path: root.join(&fx.path),
            expected_base: fx.expected_error,
            expected_deep: fx.expected_deep_error,
            check_readelf_counts: fx.expected_valid,
            label: format!("{} ({})", fx.path, fx.notes),
        });
    }
    for path in live_bins {
        targets.push(Target {
            label: format!("live toolchain binary {}", path.display()),
            path,
            expected_base: 0,
            expected_deep: 0,
            check_readelf_counts: true,
        });
    }
    for path in self_bins {
        targets.push(Target {
            label: format!("self-check binary {}", path.display()),
            path,
            expected_base: 0,
            expected_deep: 0,
            check_readelf_counts: true,
        });
    }

    let mut cmd = Command::new(at.0.join("elf_val_run"));
    for target in &targets {
        cmd.arg(&target.path);
    }
    let out = cmd.current_dir(&at.0).output().unwrap();
    assert!(out.status.success(), "elf_val_run failed: {}\n{}", out.status, String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), targets.len(), "unexpected line count from elf_val_run:\n{stdout}");

    let mut saw_static_pie = false;
    let mut saw_heather_note = false;
    let mut saw_interp = false;

    for (target, line) in targets.iter().zip(lines) {
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 13, "malformed output line `{line}`");
        let got_base: u64 = cols[0].parse().unwrap_or_else(|e| panic!("bad base code `{}`: {e}", cols[0]));
        let got_deep: u64 = cols[1].parse().unwrap_or_else(|e| panic!("bad deep code `{}`: {e}", cols[1]));
        let got_syms: u64 = cols[2].parse().unwrap_or_else(|e| panic!("bad sym count `{}`: {e}", cols[2]));
        let got_relas: u64 = cols[3].parse().unwrap_or_else(|e| panic!("bad rela count `{}`: {e}", cols[3]));
        let got_dyn: u64 = cols[4].parse().unwrap_or_else(|e| panic!("bad dyn count `{}`: {e}", cols[4]));
        let got_notes: u64 = cols[5].parse().unwrap_or_else(|e| panic!("bad note count `{}`: {e}", cols[5]));
        let got_groups: u64 = cols[6].parse().unwrap_or_else(|e| panic!("bad group count `{}`: {e}", cols[6]));
        let got_wx: u64 = cols[7].parse().unwrap_or_else(|e| panic!("bad wx_clean `{}`: {e}", cols[7]));
        let got_nx: u64 = cols[8].parse().unwrap_or_else(|e| panic!("bad has_nx_stack `{}`: {e}", cols[8]));
        let got_interp: u64 = cols[9].parse().unwrap_or_else(|e| panic!("bad has_interp `{}`: {e}", cols[9]));
        let got_spie: u64 = cols[10].parse().unwrap_or_else(|e| panic!("bad is_static_pie `{}`: {e}", cols[10]));
        let got_hnote: u64 = cols[11].parse().unwrap_or_else(|e| panic!("bad has_heather_note `{}`: {e}", cols[11]));

        assert_eq!(
            got_base, target.expected_base,
            "{}: proved validate_elf64_u64 returned {got_base}, expected {}",
            target.label, target.expected_base,
        );
        assert_eq!(
            got_deep, target.expected_deep,
            "{}: proved validate_elf64_deep_u64 returned {got_deep}, expected {}",
            target.label, target.expected_deep,
        );
        if got_spie == 1 { saw_static_pie = true; }
        if got_hnote == 1 { saw_heather_note = true; }
        if got_interp == 1 { saw_interp = true; }
        if target.expected_deep != 0 {
            assert_eq!(got_syms, 0, "{}: invalid binary must report 0 symbols", target.label);
            assert_eq!(got_relas, 0, "{}: invalid binary must report 0 relas", target.label);
            assert_eq!(got_dyn, 0, "{}: invalid binary must report 0 dynamic entries", target.label);
            assert_eq!(got_notes, 0, "{}: invalid binary must report 0 notes", target.label);
            assert_eq!(got_groups, 0, "{}: invalid binary must report 0 groups", target.label);
            assert_eq!(got_spie, 0, "{}: deep-invalid binary must report is_static_pie=0", target.label);
            assert_eq!(got_hnote, 0, "{}: deep-invalid binary must report has_heather_note=0", target.label);
        } else if use_readelf && target.check_readelf_counts {
            let (exp_syms, exp_relas, exp_dyn, exp_notes, exp_groups) = readelf_layer2_counts(&target.path);
            assert_eq!(
                (got_syms, got_relas, got_dyn, got_notes, got_groups),
                (exp_syms, exp_relas, exp_dyn, exp_notes, exp_groups),
                "{}: Layer 2 counts (syms, relas, dyn, notes, groups) disagreed with readelf -sW -rW -dW -n -g",
                target.label,
            );
        }

        // Differential cross-check: Rust `heather inspect --json` must agree 100% with
        // Heather's proved native `elf_val.o` on every error code, table count, and security query.
        let insp_out = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(["inspect", "--json"])
            .arg(&target.path)
            .output()
            .unwrap();
        assert_eq!(
            insp_out.status.success(),
            got_deep == 0,
            "heather inspect --json exit status disagreed with deep_error={got_deep} on {}: {}",
            target.label,
            String::from_utf8_lossy(&insp_out.stderr),
        );
        let insp_json: serde_json::Value = serde_json::from_slice(&insp_out.stdout).unwrap_or_else(|e| {
            panic!("invalid JSON from heather inspect on {}: {e}\n{}", target.label, String::from_utf8_lossy(&insp_out.stdout))
        });
        assert_eq!(insp_json["base_error"].as_u64(), Some(got_base), "{}: inspect base_error mismatch", target.label);
        assert_eq!(insp_json["deep_error"].as_u64(), Some(got_deep), "{}: inspect deep_error mismatch", target.label);
        assert_eq!(insp_json["counts"]["symbols"].as_u64(), Some(got_syms), "{}: inspect symbols mismatch", target.label);
        assert_eq!(insp_json["counts"]["relas"].as_u64(), Some(got_relas), "{}: inspect relas mismatch", target.label);
        assert_eq!(insp_json["counts"]["dynamic"].as_u64(), Some(got_dyn), "{}: inspect dynamic mismatch", target.label);
        assert_eq!(insp_json["counts"]["notes"].as_u64(), Some(got_notes), "{}: inspect notes mismatch", target.label);
        assert_eq!(insp_json["counts"]["groups"].as_u64(), Some(got_groups), "{}: inspect groups mismatch", target.label);
        assert_eq!(insp_json["security"]["wx_clean"].as_bool(), Some(got_wx == 1), "{}: inspect wx_clean mismatch", target.label);
        assert_eq!(insp_json["security"]["has_nx_stack"].as_bool(), Some(got_nx == 1), "{}: inspect has_nx_stack mismatch", target.label);
        assert_eq!(insp_json["security"]["has_interp"].as_bool(), Some(got_interp == 1), "{}: inspect has_interp mismatch", target.label);
        assert_eq!(insp_json["security"]["is_static_pie"].as_bool(), Some(got_spie == 1), "{}: inspect is_static_pie mismatch", target.label);
        assert_eq!(insp_json["has_heather_note"].as_bool(), Some(got_hnote == 1), "{}: inspect has_heather_note mismatch", target.label);
    }

    assert!(saw_static_pie, "expected at least one static PIE binary (pie_hi) in corpus");
    assert!(saw_heather_note, "expected at least one binary carrying .note.heather (pie_hi) in corpus");
    assert!(saw_interp, "expected at least one dynamically linked binary with PT_INTERP in corpus");
}
