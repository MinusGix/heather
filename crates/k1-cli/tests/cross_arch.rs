//! Multi-ISA (`Elf::Arch`) ELF64 object, executable, and static PIE emission
//! verified against both Heather's own proved `Elf::Raw::parse_elf_deep` /
//! `Elf::Raw::validate_elf64_deep_u64` validator and real GNU `readelf` across
//! AArch64 (64 KiB & 16 KiB pages) and RISC-V64 (`lp64d`, RVC + double-float ABI).
mod place;
use place::{Place, ROOT};
use std::{fs, path::Path, process::Command};

/// C99 harness linked against Heather's proved native-compiled
/// `Elf::Raw::validate_elf64_deep_u64` (`lib/native/elf/parse.hthr`).
const VALIDATOR_HARNESS_C: &str = r#"
#include "elf_val.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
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
        uint64_t err = validate_elf64_deep_u64(buf, (uint64_t)sz);
        free(buf);
        if (err != 0) {
            fprintf(stderr, "%s: validate_elf64_deep_u64 returned %llu\n",
                argv[i], (unsigned long long)err);
            return 1;
        }
    }
    return 0;
}
"#;

/// Evaluate named `Native::answer`-encoded `ℕ` declarations in a temporary
/// Heather module and decode each back to its exact `Vec<u8>`.
fn eval_named_byte_lists(
    at: &Place,
    module_file: &str,
    imports: &str,
    full_source: &str,
    names: &[&str],
) -> Vec<Vec<u8>> {
    at.write(module_file, imports);
    let own_cache = at.0.join("cache");
    fs::create_dir_all(&own_cache).unwrap();
    let lib = Path::new(ROOT).join("lib");
    let cache = Path::new(ROOT).join("target/k1-cache");
    let roots = heather_k1_modules::files::Roots::new(&at.0, &Ok(lib)).unwrap();
    let entry = roots.start().join(module_file);
    let sources = heather_k1_modules::files::discover_all(&[entry.as_path()], roots).unwrap();
    let module_name = sources.iter().find(|s| s.path == entry).unwrap().name.clone();
    let caches = heather_k1_modules::Caches { own: &own_cache, library: &cache };
    let opened = heather_k1_modules::open_files(caches, &sources).unwrap();
    opened
        .with_client(&module_name, |client| {
            let mut elab = client.elaborate(full_source)?;
            let mut indices = Vec::with_capacity(names.len());
            for &name in names {
                let idx = elab
                    .find(name)
                    .ok_or_else(|| std::io::Error::other(format!("missing declaration `{name}`")))?;
                indices.push(idx);
            }
            // A 64 KiB AArch64 PIE needs ~30M kernel steps for `Native::answer`;
            // 400M gives generous headroom while keeping evaluation fast.
            let requests: Vec<(usize, u64)> = indices.iter().map(|&i| (i, 400_000_000)).collect();
            let results = elab.numbers(&requests);
            let mut out = Vec::with_capacity(results.len());
            for (&name, res) in names.iter().zip(results) {
                let (words, _steps) = res
                    .map_err(|e| std::io::Error::other(format!("`{name}` number evaluation failed: {e:?}")))?
                    .ok_or_else(|| std::io::Error::other(format!("`{name}` did not evaluate to a Nat")))?;
                let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
                while bytes.last() == Some(&0) {
                    bytes.pop();
                }
                assert_eq!(bytes.pop(), Some(1), "missing leading sentinel byte from Native::answer for `{name}`");
                bytes.reverse();
                out.push(bytes);
            }
            Ok(out)
        })
        .unwrap()
}

fn run_stdout(at: &Place, program: &str, args: &[&str]) -> String {
    let out = Command::new(program).env("LC_ALL", "C").args(args).current_dir(&at.0).output().unwrap();
    assert!(
        out.status.success(),
        "{program} {args:?}: {}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(out.stderr.is_empty(), "{program} {args:?} stderr: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

fn parse_hex_u64(s: &str) -> u64 {
    u64::from_str_radix(s.trim_start_matches("0x"), 16)
        .unwrap_or_else(|e| panic!("invalid hex integer `{s}`: {e}"))
}

fn readelf_header_field<'a>(output: &'a str, key: &str) -> Option<&'a str> {
    let prefix = format!("{key}:");
    output.lines().find_map(|line| line.trim_start().strip_prefix(&prefix).map(str::trim))
}

fn assert_heather_notes_decoded(label: &str, notes_out: &str) {
    let heather_lines: Vec<_> = notes_out.lines().filter(|l| l.trim_start().starts_with("HEATHER")).collect();
    assert_eq!(heather_lines.len(), 2, "{label}: expected 2 HEATHER notes in:\n{notes_out}");
    assert!(
        notes_out.contains("63 6f 6e 74 72 61 63 74 2d 76 31"),
        "{label}: missing contract-v1 descriptor bytes in:\n{notes_out}",
    );
    assert!(
        notes_out.contains("6b 31 2d 72 65 70 6c 61 79 2d 30"),
        "{label}: missing k1-replay-0 descriptor bytes in:\n{notes_out}",
    );
}

fn assert_load_align_and_page0_note(
    label: &str,
    phdrs_out: &str,
    expected_type: &str,
    expected_align: u64,
    expected_load_count: usize,
) {
    assert!(phdrs_out.contains(expected_type), "{label}: expected `{expected_type}` in:\n{phdrs_out}");

    let stack_cols = phdrs_out
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|cols| cols.first() == Some(&"GNU_STACK"))
        .unwrap_or_else(|| panic!("{label}: missing PT_GNU_STACK segment in:\n{phdrs_out}"));
    assert_eq!(stack_cols.get(6), Some(&"RW"), "{label}: GNU_STACK must be non-executable RW");

    let note_cols = phdrs_out
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|cols| cols.first() == Some(&"NOTE"))
        .unwrap_or_else(|| panic!("{label}: missing PT_NOTE segment in:\n{phdrs_out}"));
    assert!(note_cols.len() >= 8, "{label}: unexpected PT_NOTE row {note_cols:?} in:\n{phdrs_out}");
    let offset = parse_hex_u64(note_cols[1]);
    let filesz = parse_hex_u64(note_cols[4]);
    let memsz = parse_hex_u64(note_cols[5]);
    let flags = note_cols[6];
    let align = parse_hex_u64(note_cols.last().unwrap());
    assert!(offset > 0, "{label}: PT_NOTE offset must be non-zero");
    assert_eq!(filesz, memsz, "{label}: PT_NOTE filesz/memsz mismatch");
    assert_eq!(filesz, 0x40, "{label}: expected 64-byte two-note payload, got {filesz:#x}");
    assert!(
        offset + filesz <= expected_align,
        "{label}: PT_NOTE ({offset:#x} + {filesz:#x}) must stay inside page 0 ({expected_align:#x})",
    );
    assert_eq!(flags, "R", "{label}: PT_NOTE must be read-only");
    assert_eq!(align, 4, "{label}: PT_NOTE must be 4-byte aligned");

    let load_rows: Vec<Vec<&str>> = phdrs_out
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .filter(|cols| cols.first() == Some(&"LOAD"))
        .collect();
    assert_eq!(
        load_rows.len(),
        expected_load_count,
        "{label}: expected {expected_load_count} PT_LOAD segments, got {} in:\n{phdrs_out}",
        load_rows.len(),
    );
    for row in &load_rows {
        let p_offset = parse_hex_u64(row[1]);
        let p_vaddr = parse_hex_u64(row[2]);
        let p_align = parse_hex_u64(row.last().unwrap());
        assert_eq!(p_align, expected_align, "{label}: PT_LOAD align mismatch on row {row:?} in:\n{phdrs_out}");
        assert_eq!(
            p_offset % p_align,
            p_vaddr % p_align,
            "{label}: PT_LOAD offset/vaddr congruence broken on row {row:?}",
        );
    }
}

/// Emit real AArch64 (`Arch::aarch64` 64 KiB, `Arch::aarch64_16k` 16 KiB) and
/// RISC-V64 (`Arch::riscv64_lp64d` `e_flags = 5`) relocatable `.o` objects,
/// `ET_EXEC` executables, and static PIE binaries from Heather's proved `*_for`
/// writers, verify all of them pass BOTH Heather's proved `parse_elf_deep` /
/// native-compiled `validate_elf64_deep_u64 == 0` AND real GNU `readelf`.
#[test]
fn cross_arch_elf64_objects_execs_and_pies_verified_by_heather_and_readelf() {
    heather_k1::nesting::deep(|| {
        let at = Place::new("cross-arch");
        let imports = "\
import std::core;\n\
import std::num::nat;\n\
import std::word;\n\
import native::answer;\n\
import native::elf::note;\n\
import native::elf::parse;\n\
import native::object::constants;\n\
import native::object::format;\n\
import native::object::write;\n\
import native::executable::format;\n";

        let full = format!(
            "{imports}\n\
fn test_notes → List<Elf::Note> {{\n\
    [\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_CONTRACT, b\"contract-v1\"),\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_PROOF, b\"k1-replay-0\"),\n\
    ]\n\
}}\n\
\n\
fn aarch64_obj → List<u8> {{\n\
    match Elf::write_object_with_extras_for(\n\
        Elf::Arch::aarch64,\n\
        Elf::ExtendedSpec::mk(\n\
            b\"\\x00\\x00\\x00\\x90\\x00\\x00\\x00\\x91\\x00\\x00\\x00\\x94\\xc0\\x03\\x5f\\xd6\",\n\
            b\"\\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00\",\n\
            b\"\\x01\\x02\\x03\\x04\",\n\
            16,\n\
            [\n\
                Elf::Rela::mk(0, 2, Elf::RelaKind::aarch64_adr_prel_pg_hi21, 0),\n\
                Elf::Rela::mk(4, 2, Elf::RelaKind::aarch64_add_abs_lo12_nc, 0),\n\
                Elf::Rela::mk(8, 6, Elf::RelaKind::aarch64_call26, 0),\n\
            ],\n\
            [],\n\
            [],\n\
            [Elf::Named::mk(b\"arm_entry\", Elf::What::function, 0, 16)],\n\
            [b\"arm_helper\"],\n\
        ),\n\
        [Elf::ExtraSection::alloc_note(b\".note.heather\", test_notes)],\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
fn aarch64_pie → List<u8> {{\n\
    let code := b\"\\x40\\x05\\x80\\xd2\\xa8\\x0b\\x80\\xd2\\x01\\x00\\x00\\xd4\\x1f\\x20\\x03\\xd5\";\n\
    match Elf::pie_file_with_notes_for(\n\
        Elf::Arch::aarch64,\n\
        Elf::Written::mk(\n\
            0x10000,\n\
            [\n\
                Elf::Stored::mk(0x10000, Elf::May::run, code, 0),\n\
                Elf::Stored::mk(0x20000, Elf::May::write, [], 16),\n\
            ],\n\
        ),\n\
        [Elf::RelativeReloc::mk(0x20000, 0x10000)],\n\
        test_notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
fn aarch64_16k_exec → List<u8> {{\n\
    let code := b\"\\x40\\x05\\x80\\xd2\\xa8\\x0b\\x80\\xd2\\x01\\x00\\x00\\xd4\\x1f\\x20\\x03\\xd5\";\n\
    match Elf::separated_file_with_notes_for(\n\
        Elf::Arch::aarch64_16k,\n\
        Elf::Written::mk(0x404000, [Elf::Stored::mk(0x404000, Elf::May::run, code, 0)]),\n\
        test_notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
fn riscv64_obj → List<u8> {{\n\
    match Elf::write_object_with_extras_for(\n\
        Elf::Arch::riscv64_lp64d,\n\
        Elf::ExtendedSpec::mk(\n\
            b\"\\x17\\x05\\x00\\x00\\x13\\x05\\x05\\x00\\x97\\x00\\x00\\x00\\xe7\\x80\\x00\\x00\",\n\
            b\"\\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00\",\n\
            b\"\\x01\\x02\\x03\\x04\",\n\
            16,\n\
            [\n\
                Elf::Rela::mk(0, 2, Elf::RelaKind::riscv_pcrel_hi20, 0),\n\
                Elf::Rela::mk(4, 1, Elf::RelaKind::riscv_pcrel_lo12_i, 0),\n\
                Elf::Rela::mk(8, 6, Elf::RelaKind::riscv_call_plt, 0),\n\
            ],\n\
            [],\n\
            [],\n\
            [Elf::Named::mk(b\"rv_entry\", Elf::What::function, 0, 16)],\n\
            [b\"rv_helper\"],\n\
        ),\n\
        [Elf::ExtraSection::alloc_note(b\".note.heather\", test_notes)],\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
fn riscv64_exec → List<u8> {{\n\
    let code := b\"\\x13\\x05\\xa0\\x02\\x93\\x08\\xd0\\x05\\x73\\x00\\x00\\x00\";\n\
    match Elf::separated_file_with_notes_for(\n\
        Elf::Arch::riscv64_lp64d,\n\
        Elf::Written::mk(0x401000, [Elf::Stored::mk(0x401000, Elf::May::run, code, 0)]),\n\
        test_notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
fn riscv64_pie → List<u8> {{\n\
    let code := b\"\\x13\\x05\\xa0\\x02\\x93\\x08\\xd0\\x05\\x73\\x00\\x00\\x00\";\n\
    match Elf::pie_file_with_notes_for(\n\
        Elf::Arch::riscv64_lp64d,\n\
        Elf::Written::mk(\n\
            0x1000,\n\
            [\n\
                Elf::Stored::mk(0x1000, Elf::May::run, code, 0),\n\
                Elf::Stored::mk(0x2000, Elf::May::write, [], 16),\n\
            ],\n\
        ),\n\
        [Elf::RelativeReloc::mk(0x2000, 0x1000)],\n\
        test_notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }}\n\
}}\n\
\n\
theorem aarch64_obj_deep_spec: Elf::Raw::parse_elf_deep(aarch64_obj).is_some() = true {{ Refl() }}\n\
theorem aarch64_pie_deep_spec: Elf::Raw::parse_elf_deep(aarch64_pie).is_some() = true {{ Refl() }}\n\
theorem aarch64_16k_exec_deep_spec: Elf::Raw::parse_elf_deep(aarch64_16k_exec).is_some() = true {{ Refl() }}\n\
theorem riscv64_obj_deep_spec: Elf::Raw::parse_elf_deep(riscv64_obj).is_some() = true {{ Refl() }}\n\
theorem riscv64_exec_deep_spec: Elf::Raw::parse_elf_deep(riscv64_exec).is_some() = true {{ Refl() }}\n\
theorem riscv64_pie_deep_spec: Elf::Raw::parse_elf_deep(riscv64_pie).is_some() = true {{ Refl() }}\n\
\n\
fn aarch64_obj_bytes → ℕ {{ Native::answer(aarch64_obj) }}\n\
fn aarch64_pie_bytes → ℕ {{ Native::answer(aarch64_pie) }}\n\
fn aarch64_16k_exec_bytes → ℕ {{ Native::answer(aarch64_16k_exec) }}\n\
fn riscv64_obj_bytes → ℕ {{ Native::answer(riscv64_obj) }}\n\
fn riscv64_exec_bytes → ℕ {{ Native::answer(riscv64_exec) }}\n\
fn riscv64_pie_bytes → ℕ {{ Native::answer(riscv64_pie) }}\n"
        );

        let names = [
            "aarch64_obj_bytes",
            "aarch64_pie_bytes",
            "aarch64_16k_exec_bytes",
            "riscv64_obj_bytes",
            "riscv64_exec_bytes",
            "riscv64_pie_bytes",
        ];
        let outputs = eval_named_byte_lists(&at, "emit_cross_arch.hthr", imports, &full, &names);
        let [aarch64_obj, aarch64_pie, aarch64_16k_exec, riscv64_obj, riscv64_exec, riscv64_pie]: [Vec<u8>; 6] =
            outputs.try_into().unwrap();

        assert!(!aarch64_obj.is_empty(), "aarch64.o was empty");
        assert_eq!(aarch64_pie.len(), 0x10000 + 16, "AArch64 64 KiB PIE length mismatch");
        assert_eq!(aarch64_16k_exec.len(), 0x4000 + 16, "AArch64 16 KiB ET_EXEC length mismatch");
        assert!(!riscv64_obj.is_empty(), "riscv64.o was empty");
        assert_eq!(riscv64_exec.len(), 0x1000 + 12, "RISC-V64 4 KiB ET_EXEC length mismatch");
        assert_eq!(riscv64_pie.len(), 0x1000 + 12, "RISC-V64 4 KiB PIE length mismatch");

        let files = [
            ("aarch64.o", &aarch64_obj),
            ("aarch64_pie", &aarch64_pie),
            ("aarch64_16k_exec", &aarch64_16k_exec),
            ("riscv64.o", &riscv64_obj),
            ("riscv64_exec", &riscv64_exec),
            ("riscv64_pie", &riscv64_pie),
        ];
        for (filename, data) in files {
            fs::write(at.0.join(filename), data).unwrap();
        }

        // 1. Validate EVERY emitted binary through Heather's own proved native-compiled
        //    `Elf::Raw::validate_elf64_deep_u64` (must return `0` = `ERR_OK`).
        let parse_hthr = Path::new(ROOT).join("lib/native/elf/parse.hthr").to_string_lossy().into_owned();
        at.ok(&[
            "build",
            &parse_hthr,
            "--export", "Elf::Raw::validate_elf64_deep_u64",
            "--obj", "elf_val.o",
            "--header", "elf_val.h",
        ]);
        at.write("validate_driver.c", VALIDATOR_HARNESS_C);
        at.run(
            "cc",
            &["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "validate_driver.c", "elf_val.o", "-o", "elf_val_run"],
        );
        at.run(
            "./elf_val_run",
            &["aarch64.o", "aarch64_pie", "aarch64_16k_exec", "riscv64.o", "riscv64_exec", "riscv64_pie"],
        );

        // 2. Verify AArch64 relocatable `.o` with GNU `readelf -hW -SW -rW -n`.
        let arm_obj_out = run_stdout(&at, "readelf", &["-hW", "-SW", "-rW", "-n", "aarch64.o"]);
        assert_eq!(readelf_header_field(&arm_obj_out, "Machine"), Some("AArch64"), "{arm_obj_out}");
        assert_eq!(readelf_header_field(&arm_obj_out, "Type"), Some("REL (Relocatable file)"), "{arm_obj_out}");
        assert_eq!(readelf_header_field(&arm_obj_out, "Flags"), Some("0x0"), "{arm_obj_out}");
        assert!(arm_obj_out.contains(".note.heather") && arm_obj_out.contains("NOTE"), "{arm_obj_out}");
        assert!(arm_obj_out.contains("R_AARCH64_ADR_PREL_PG_HI21"), "{arm_obj_out}");
        assert!(arm_obj_out.contains("R_AARCH64_ADD_ABS_LO12_NC"), "{arm_obj_out}");
        assert!(arm_obj_out.contains("R_AARCH64_CALL26"), "{arm_obj_out}");
        assert_heather_notes_decoded("aarch64.o", &arm_obj_out);

        // 3. Verify AArch64 64 KiB page-aligned static PIE with GNU `readelf -hW -lW -SW -rW -D -dW -n`.
        let arm_pie_out = run_stdout(&at, "readelf", &["-hW", "-lW", "-SW", "-rW", "-D", "-dW", "-n", "aarch64_pie"]);
        assert_eq!(readelf_header_field(&arm_pie_out, "Machine"), Some("AArch64"), "{arm_pie_out}");
        assert_eq!(readelf_header_field(&arm_pie_out, "Entry point address"), Some("0x10000"), "{arm_pie_out}");
        assert_eq!(readelf_header_field(&arm_pie_out, "Flags"), Some("0x0"), "{arm_pie_out}");
        assert_load_align_and_page0_note(
            "aarch64_pie",
            &arm_pie_out,
            "DYN (Position-Independent Executable file)",
            0x10000,
            3,
        );
        assert!(arm_pie_out.contains("DYNAMIC"), "aarch64_pie missing PT_DYNAMIC:\n{arm_pie_out}");
        assert!(arm_pie_out.contains("FLAGS_1") && arm_pie_out.contains("Flags: PIE"), "{arm_pie_out}");
        assert!(arm_pie_out.contains("R_AARCH64_RELATIVE"), "{arm_pie_out}");
        assert_heather_notes_decoded("aarch64_pie", &arm_pie_out);

        // 4. Verify AArch64 16 KiB page-aligned `ET_EXEC` with GNU `readelf -hW -lW -n`.
        let arm_16k_out = run_stdout(&at, "readelf", &["-hW", "-lW", "-n", "aarch64_16k_exec"]);
        assert_eq!(readelf_header_field(&arm_16k_out, "Machine"), Some("AArch64"), "{arm_16k_out}");
        assert_eq!(readelf_header_field(&arm_16k_out, "Entry point address"), Some("0x404000"), "{arm_16k_out}");
        assert_load_align_and_page0_note("aarch64_16k_exec", &arm_16k_out, "EXEC (Executable file)", 0x4000, 2);
        assert_heather_notes_decoded("aarch64_16k_exec", &arm_16k_out);

        // 5. Verify RISC-V64 (`lp64d`) relocatable `.o` with GNU `readelf -hW -SW -rW -n`.
        let rv_obj_out = run_stdout(&at, "readelf", &["-hW", "-SW", "-rW", "-n", "riscv64.o"]);
        assert_eq!(readelf_header_field(&rv_obj_out, "Machine"), Some("RISC-V"), "{rv_obj_out}");
        assert_eq!(readelf_header_field(&rv_obj_out, "Type"), Some("REL (Relocatable file)"), "{rv_obj_out}");
        assert_eq!(
            readelf_header_field(&rv_obj_out, "Flags"),
            Some("0x5, RVC, double-float ABI"),
            "{rv_obj_out}",
        );
        assert!(rv_obj_out.contains(".note.heather") && rv_obj_out.contains("NOTE"), "{rv_obj_out}");
        assert!(rv_obj_out.contains("R_RISCV_PCREL_HI20"), "{rv_obj_out}");
        assert!(rv_obj_out.contains("R_RISCV_PCREL_LO12_I"), "{rv_obj_out}");
        assert!(rv_obj_out.contains("R_RISCV_CALL_PLT"), "{rv_obj_out}");
        assert_heather_notes_decoded("riscv64.o", &rv_obj_out);

        // 6. Verify RISC-V64 (`lp64d`) `ET_EXEC` with page-0 `PT_NOTE` with GNU `readelf -hW -lW -n`.
        let rv_exec_out = run_stdout(&at, "readelf", &["-hW", "-lW", "-n", "riscv64_exec"]);
        assert_eq!(readelf_header_field(&rv_exec_out, "Machine"), Some("RISC-V"), "{rv_exec_out}");
        assert_eq!(readelf_header_field(&rv_exec_out, "Entry point address"), Some("0x401000"), "{rv_exec_out}");
        assert_eq!(
            readelf_header_field(&rv_exec_out, "Flags"),
            Some("0x5, RVC, double-float ABI"),
            "{rv_exec_out}",
        );
        assert_load_align_and_page0_note("riscv64_exec", &rv_exec_out, "EXEC (Executable file)", 0x1000, 2);
        assert_heather_notes_decoded("riscv64_exec", &rv_exec_out);

        // 7. Verify RISC-V64 (`lp64d`) static PIE with `R_RISCV_RELATIVE` & page-0 `PT_NOTE`.
        let rv_pie_out = run_stdout(&at, "readelf", &["-hW", "-lW", "-SW", "-rW", "-D", "-dW", "-n", "riscv64_pie"]);
        assert_eq!(readelf_header_field(&rv_pie_out, "Machine"), Some("RISC-V"), "{rv_pie_out}");
        assert_eq!(readelf_header_field(&rv_pie_out, "Entry point address"), Some("0x1000"), "{rv_pie_out}");
        assert_eq!(
            readelf_header_field(&rv_pie_out, "Flags"),
            Some("0x5, RVC, double-float ABI"),
            "{rv_pie_out}",
        );
        assert_load_align_and_page0_note(
            "riscv64_pie",
            &rv_pie_out,
            "DYN (Position-Independent Executable file)",
            0x1000,
            3,
        );
        assert!(rv_pie_out.contains("DYNAMIC"), "riscv64_pie missing PT_DYNAMIC:\n{rv_pie_out}");
        assert!(rv_pie_out.contains("FLAGS_1") && rv_pie_out.contains("Flags: PIE"), "{rv_pie_out}");
        assert!(rv_pie_out.contains("R_RISCV_RELATIVE"), "{rv_pie_out}");
        assert_heather_notes_decoded("riscv64_pie", &rv_pie_out);
    });
}
