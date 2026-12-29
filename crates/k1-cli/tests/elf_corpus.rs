//! External ELF64 structural test corpus and native hillclimbing harness.
//!
//! Verifies provenance and `readelf` agreement across `vendor/elf-tests/` (vendored
//! permissively licensed upstream binaries from `m4b/goblin`, `cole14/rust-elf`, and
//! `golang/go` plus deterministic synthetic edge-case and malformed binaries), then
//! compiles Heather's own proved ELF64 structural validator (`Elf::Raw::validate_elf64_u64`
//! from `lib/native/elf/parse.hthr`) to native x86-64 machine code via `heather build`
//! and runs it over the entire corpus, live `gcc`/`clang` outputs, and Heather's own
//! binaries.
mod place;
use place::{Place, ROOT};
use std::{collections::BTreeSet, fs, path::{Path, PathBuf}, process::Command};

/// Thin routine-splitting driver so `heather build` compiles `Elf::Raw::validate_elf64_u64`
/// (which lives under `lib/native/elf/`) as a single proved C-callable x86-64 function.
const ELF_DRIVER: &str = r#"import std::word;
import native::native;
import native::forms;
import native::elf::parse;

fn read_u64_le::native → Native(Elf::Raw::read_u64_le) { by read }
register native read_u64_le::native;

fn check_header_at_u64::native → Native(Elf::Raw::check_header_at_u64) { by read }
register native check_header_at_u64::native;

fn check_phdr_u64::native → Native(Elf::Raw::check_phdr_u64) { by read }
register native check_phdr_u64::native;

fn check_phdrs_u64::native → Native(Elf::Raw::check_phdrs_u64) { by read }
register native check_phdrs_u64::native;

fn check_shdr_u64::native → Native(Elf::Raw::check_shdr_u64) { by read }
register native check_shdr_u64::native;

fn check_shdrs_u64::native → Native(Elf::Raw::check_shdrs_u64) { by read }
register native check_shdrs_u64::native;

fn validate_elf64(file: List<u8>) → u64 { Elf::Raw::validate_elf64_u64(file) }
"#;

/// C99 harness linked against Heather's proved `elf_val.o` + `elf_val.h`.
const C_HARNESS: &str = r#"
#include "elf_val.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (validate_elf64(NULL, 0) != 1) {
        fprintf(stderr, "NULL/0 buffer did not return ERR_TRUNCATED_HEADER (1)\n");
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
        uint64_t code = validate_elf64(buf, (uint64_t)sz);
        printf("%llu\t%s\n", (unsigned long long)code, argv[i]);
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
    json["fixtures"].as_array().unwrap().iter().map(|entry| Fixture {
        path: entry["path"].as_str().unwrap().to_owned(),
        origin: entry["origin"].as_str().unwrap().to_owned(),
        license: entry["license"].as_str().unwrap().to_owned(),
        expected_valid: entry["expected_valid"].as_bool().unwrap(),
        expected_error: entry["expected_error"].as_u64().unwrap(),
        expected_e_type: entry["expected_e_type"].as_u64(),
        expected_e_machine: entry["expected_e_machine"].as_u64(),
        expected_phnum: entry["expected_phnum"].as_u64(),
        expected_shnum: entry["expected_shnum"].as_u64(),
        notes: entry["notes"].as_str().unwrap().to_owned(),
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
    let out = Command::new("readelf").args(["-h", "-l", "-S"]).arg(path).output().unwrap();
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

#[test]
fn elf_corpus_manifest_and_provenance() {
    let root = corpus_root();
    assert!(root.join("LICENSE").is_file(), "missing vendor/elf-tests/LICENSE");
    assert!(root.join("README.md").is_file(), "missing vendor/elf-tests/README.md");
    assert!(!fs::read_to_string(root.join("LICENSE")).unwrap().trim().is_empty());

    let fixtures = load_manifest();
    assert!(fixtures.len() >= 40, "expected >= 40 fixtures, got {}", fixtures.len());

    let mut seen_paths = BTreeSet::new();
    let mut seen_errors = BTreeSet::new();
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
            assert_eq!(fx.expected_error, 0, "valid fixture {} must expect error 0", fx.path);
            assert!(fx.expected_e_type.is_some() && fx.expected_e_machine.is_some() && fx.expected_phnum.is_some() && fx.expected_shnum.is_some(),
                "valid fixture {} must record expected_e_type/e_machine/phnum/shnum", fx.path);
            valid_count += 1;
        } else {
            assert_ne!(fx.expected_error, 0, "invalid fixture {} must expect non-zero error code", fx.path);
            invalid_count += 1;
        }
        seen_errors.insert(fx.expected_error);
    }

    assert!(valid_count >= 20, "expected >= 20 valid fixtures, got {valid_count}");
    assert!(invalid_count >= 20, "expected >= 20 malformed/negative fixtures, got {invalid_count}");
    for code in 0..=15 {
        assert!(seen_errors.contains(&code), "corpus does not cover error code {code}");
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

#[test]
fn proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains() {
    let at = Place::new("elf-corpus");
    at.write("elf_driver.hthr", ELF_DRIVER);
    let said = at.ok(&["build", "elf_driver.hthr", "--export", "validate_elf64", "--obj", "elf_val.o", "--header", "elf_val.h"]);
    assert!(
        said.contains("Compiling for x86-64 (x86-64-v1)") && said.contains("Proved: ") && said.contains("and the header matches the C99/System V ABI."),
        "{said}",
    );

    let header = at.read("elf_val.h");
    assert!(header.contains("uint64_t validate_elf64(const uint8_t *file, uint64_t file_length);"), "{header}");

    at.write("driver.c", C_HARNESS);
    at.run("cc", &["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "driver.c", "elf_val.o", "-o", "elf_val_run"]);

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
            if has_tool("readelf") {
                assert_readelf_matches(&out_path, *expected_type, Some(62), None, None);
            }
            live_bins.push(out_path);
        }
    }

    // Also self-validate Heather's own proved `.o`, the linked C harness, and `heather` itself.
    let self_bins = [
        at.0.join("elf_val.o"),
        at.0.join("elf_val_run"),
        PathBuf::from(env!("CARGO_BIN_EXE_heather")),
    ];

    let root = corpus_root();
    let fixtures = load_manifest();

    let mut targets: Vec<(PathBuf, u64, String)> = Vec::new();
    for fx in &fixtures {
        targets.push((root.join(&fx.path), fx.expected_error, format!("{} ({})", fx.path, fx.notes)));
    }
    for path in &live_bins {
        targets.push((path.clone(), 0, format!("live toolchain binary {}", path.display())));
    }
    for path in &self_bins {
        targets.push((path.clone(), 0, format!("self-check binary {}", path.display())));
    }

    let mut cmd = Command::new(at.0.join("elf_val_run"));
    for (path, _, _) in &targets {
        cmd.arg(path);
    }
    let out = cmd.current_dir(&at.0).output().unwrap();
    assert!(out.status.success(), "elf_val_run failed: {}\n{}", out.status, String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), targets.len(), "unexpected line count from elf_val_run:\n{stdout}");

    for ((_, expected_code, label), line) in targets.iter().zip(lines) {
        let (code_str, _) = line.split_once('\t').unwrap_or_else(|| panic!("malformed output line `{line}`"));
        let got_code: u64 = code_str.parse().unwrap_or_else(|e| panic!("bad error code `{code_str}`: {e}"));
        assert_eq!(got_code, *expected_code, "{label}: proved validate_elf64 returned {got_code}, expected {expected_code}");
    }
}
