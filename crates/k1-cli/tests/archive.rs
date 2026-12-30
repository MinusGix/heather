//! Unix `ar` `.a` static archives, ELF64 passthrough `ExtraSection` objects
//! (`SHT_NOTE`, `SHT_X86_64_UNWIND`, `.comment`, non-`SHF_ALLOC` `.debug_info`),
//! and page-0 `PT_NOTE` `ET_EXEC` / static PIE executables verified against the
//! real GNU toolchain (`ar`, `nm`, `readelf`, `cc`) and the Linux kernel.
mod place;
use place::{Place, ROOT};
use std::{fmt::Write as _, fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

/// Format raw bytes as chunked `Elf::lines([b"\x...", ...])` literals so large
/// `.o` payloads never exceed Heather's parser nesting depth.
fn format_byte_lines(bytes: &[u8]) -> String {
    let mut out = String::from("Elf::lines([");
    for (i, chunk) in bytes.chunks(32).enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str("b\"");
        for &b in chunk {
            let _ = write!(out, "\\x{b:02x}");
        }
        out.push('"');
    }
    out.push_str("])");
    out
}

/// Evaluate `Native::answer`-encoded `ℕ` declarations at `indices` in a temporary
/// Heather module and decode each back to its exact `Vec<u8>`.
fn eval_byte_lists(at: &Place, module_file: &str, imports: &str, full_source: &str, indices: &[usize]) -> Vec<Vec<u8>> {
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
    opened.with_client(&module_name, |client| {
        let mut elab = client.elaborate(full_source)?;
        let requests: Vec<(usize, u64)> = indices.iter().map(|&i| (i, 100_000_000)).collect();
        let results = elab.numbers(&requests);
        let mut out = Vec::with_capacity(results.len());
        for (idx, res) in indices.iter().zip(results) {
            let (words, _steps) = res
                .map_err(|e| std::io::Error::other(format!("decl {idx} number evaluation failed: {e:?}")))?
                .ok_or_else(|| std::io::Error::other(format!("decl {idx} did not evaluate to a Nat")))?;
            let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            while bytes.last() == Some(&0) {
                bytes.pop();
            }
            assert_eq!(bytes.pop(), Some(1), "missing leading sentinel byte from Native::answer for decl {idx}");
            bytes.reverse();
            out.push(bytes);
        }
        Ok(out)
    }).unwrap()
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

fn assert_page0_note_segment(label: &str, phdrs_out: &str, expected_type: &str) {
    assert!(phdrs_out.contains(expected_type), "{label}: expected `{expected_type}` in:\n{phdrs_out}");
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
    let align = parse_hex_u64(note_cols[7]);
    assert!(offset > 0, "{label}: PT_NOTE offset must be non-zero");
    assert_eq!(filesz, memsz, "{label}: PT_NOTE filesz/memsz mismatch");
    assert_eq!(filesz, 0x40, "{label}: expected 64-byte two-note payload, got {filesz:#x}");
    assert!(offset + filesz <= 0x1000, "{label}: PT_NOTE ({offset:#x} + {filesz:#x}) must stay inside page 0");
    assert_eq!(flags, "R", "{label}: PT_NOTE must be read-only");
    assert_eq!(align, 4, "{label}: PT_NOTE must be 4-byte aligned");

    let stack_cols = phdrs_out
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|cols| cols.first() == Some(&"GNU_STACK"))
        .unwrap_or_else(|| panic!("{label}: missing PT_GNU_STACK segment in:\n{phdrs_out}"));
    assert_eq!(stack_cols.get(6), Some(&"RW"), "{label}: GNU_STACK must be non-executable RW");
}

/// Build two proved Heather `.o` objects (`add_one` and `double_it`), pack them into
/// `libheather.a` with `Native::Archive::write_elf_archive` (exercising both a short
/// member name and a `>15`-byte GNU `"//"` long member name plus the `"/"` symbol
/// index), and verify with real `ar -t`, `nm -s`, and `cc -std=c99` link + run.
#[test]
fn ar_archive_links_proved_objects_with_system_toolchain() {
    heather_k1::nesting::deep(|| {
        let at = Place::new("ar-archive");
        at.write("alpha.hthr", "import std::word;\nfn add_one(x: u64) → u64 { x + 1 }\n");
        at.write("beta.hthr", "import std::word;\nfn double_it(x: u64) → u64 { x + x }\n");
        at.ok(&["build", "alpha.hthr", "--export", "add_one", "--obj", "alpha.o", "--header", "alpha.h"]);
        at.ok(&["build", "beta.hthr", "--export", "double_it", "--obj", "beta.o", "--header", "beta.h"]);

        let alpha_obj = fs::read(at.0.join("alpha.o")).unwrap();
        let beta_obj = fs::read(at.0.join("beta.o")).unwrap();
        let imports = "\
import std::core;\n\
import native::answer;\n\
import native::archive::format;\n\
import native::archive::write;\n";
        let full = format!(
            "{imports}\n\
fn archive_bytes → ℕ {{\n\
    let alpha := {};\n\
    let beta := {};\n\
    Native::answer(match Native::Archive::write_elf_archive([\n\
        Native::Archive::MemberSpec::simple(b\"alpha.o\", alpha),\n\
        Native::Archive::MemberSpec::simple(b\"very_long_heather_member.o\", beta),\n\
    ]) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }})\n\
}}\n",
            format_byte_lines(&alpha_obj),
            format_byte_lines(&beta_obj),
        );
        let archive = eval_byte_lists(&at, "emit_archive.hthr", imports, &full, &[0]).pop().unwrap();
        assert!(archive.starts_with(b"!<arch>\n"), "archive missing !<arch>\\n magic");
        fs::write(at.0.join("libheather.a"), &archive).unwrap();

        let ar_list = run_stdout(&at, "ar", &["-t", "libheather.a"]);
        let members: Vec<_> = ar_list.lines().collect();
        assert_eq!(members, ["alpha.o", "very_long_heather_member.o"], "ar -t mismatch:\n{ar_list}");

        let nm_out = run_stdout(&at, "nm", &["-s", "libheather.a"]);
        assert!(nm_out.contains("Archive index:"), "nm -s missing Archive index:\n{nm_out}");
        assert!(nm_out.contains("add_one in alpha.o"), "nm -s missing add_one entry:\n{nm_out}");
        assert!(
            nm_out.contains("double_it in very_long_heather_member.o"),
            "nm -s missing double_it entry:\n{nm_out}",
        );

        at.write(
            "main.c",
            r#"
#include "alpha.h"
#include "beta.h"
int main(void) {
    if (add_one(41) != 42) return 1;
    if (double_it(21) != 42) return 2;
    if (double_it(add_one(10)) != 22) return 3;
    return 0;
}
"#,
        );
        at.run(
            "cc",
            &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "main.c", "libheather.a", "-o", "app"],
        );
        at.run("./app", &[]);
    });
}

/// Emit an ELF64 `.o` with `ExtraSection`s (`.note.heather` `SHT_NOTE`, `.eh_frame`
/// `SHT_X86_64_UNWIND`, `.comment` `SHF_MERGE|SHF_STRINGS`, and non-`SHF_ALLOC`
/// `.debug_info`) plus page-0 `PT_NOTE` `ET_EXEC` and static PIE executables, and
/// verify them with `readelf -SW`, `readelf -wf`, `readelf -lW`, `readelf -n`, `cc`,
/// and direct execution on Linux.
#[test]
fn extra_sections_and_page0_pt_note_verified_by_readelf() {
    heather_k1::nesting::deep(|| {
        let at = Place::new("notes-extras");
        let imports = "\
import std::core;\n\
import std::num::nat;\n\
import native::answer;\n\
import native::elf::note;\n\
import native::object::format;\n\
import native::object::write;\n\
import native::executable::format;\n";
        let full = format!(
            "{imports}\n\
fn extras_obj_bytes → ℕ {{\n\
    let notes := [\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_CONTRACT, b\"contract-v1\"),\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_PROOF, b\"k1-replay-0\"),\n\
    ];\n\
    Native::answer(match Elf::write_object_with_extras(\n\
        Elf::ExtendedSpec::mk(\n\
            b\"\\x48\\x8b\\x05\\x00\\x00\\x00\\x00\\xc3\",\n\
            b\"\\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00\",\n\
            b\"\\x01\\x02\\x03\\x04\",\n\
            16,\n\
            [Elf::Rela::mk(3, 2, Elf::RelaKind::pc32, 0xffff_ffff_ffff_fffc)],\n\
            [],\n\
            [],\n\
            [Elf::Named::mk(b\"answer_value\", Elf::What::function, 0, 8)],\n\
            [],\n\
        ),\n\
        [\n\
            Elf::ExtraSection::alloc_note(b\".note.heather\", notes),\n\
            Elf::ExtraSection::eh_frame(b\"\\x14\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x01\\x7a\\x52\\x00\\x01\\x78\\x10\\x01\\x1b\\x0c\\x07\\x08\\x90\\x01\\x00\\x00\\x00\\x00\\x00\\x00\"),\n\
            Elf::ExtraSection::comment(b\"Heather\\0\"),\n\
            Elf::ExtraSection::debug(b\".debug_info\", b\"\\x01\\x02\\x03\\x04\"),\n\
        ],\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }})\n\
}}\n\
\n\
fn noted_exec_bytes → ℕ {{\n\
    let notes := [\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_CONTRACT, b\"contract-v1\"),\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_PROOF, b\"k1-replay-0\"),\n\
    ];\n\
    let code := b\"\\xb8\\x3c\\x00\\x00\\x00\\xbf\\x2a\\x00\\x00\\x00\\x0f\\x05\";\n\
    Native::answer(match Elf::separated_file_with_notes(\n\
        Elf::Written::mk(0x401000, [Elf::Stored::mk(0x401000, Elf::May::run, code, 0)]),\n\
        notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }})\n\
}}\n\
\n\
fn noted_pie_bytes → ℕ {{\n\
    let notes := [\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_CONTRACT, b\"contract-v1\"),\n\
        Elf::Note::mk(Elf::Note::HEATHER_NOTE_NAME, Elf::Note::NT_HEATHER_PROOF, b\"k1-replay-0\"),\n\
    ];\n\
    let code := b\"\\xb8\\x3c\\x00\\x00\\x00\\xbf\\x2a\\x00\\x00\\x00\\x0f\\x05\";\n\
    Native::answer(match Elf::pie_file_with_notes(\n\
        Elf::Written::mk(0x1000, [Elf::Stored::mk(0x1000, Elf::May::run, code, 0)]),\n\
        [],\n\
        notes,\n\
    ) {{\n\
        None => [],\n\
        Some(bytes) => bytes,\n\
    }})\n\
}}\n"
        );
        let outputs = eval_byte_lists(&at, "emit_notes_extras.hthr", imports, &full, &[0, 1, 2]);
        let [obj_bytes, exec_bytes, pie_bytes]: [Vec<u8>; 3] = outputs.try_into().unwrap();
        assert!(!obj_bytes.is_empty(), "extras.o was empty");
        assert_eq!(exec_bytes.len(), 0x1000 + 12, "page-0 PT_NOTE ET_EXEC must add 0 extra pages");
        assert_eq!(pie_bytes.len(), 0x1000 + 12, "page-0 PT_NOTE PIE must add 0 extra pages");

        fs::write(at.0.join("extras.o"), &obj_bytes).unwrap();
        for (name, data) in [("noted_exec", &exec_bytes), ("noted_pie", &pie_bytes)] {
            let path = at.0.join(name);
            fs::write(&path, data).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        }

        // Verify section headers of `extras.o`: standard 1..8 invariant, extra sections at 9..12.
        let sh_out = run_stdout(&at, "readelf", &["-SW", "extras.o"]);
        assert!(sh_out.contains("There are 13 section headers"), "unexpected section count:\n{sh_out}");
        let section = |idx: usize| -> Vec<&str> {
            let prefix = format!("[{idx:>2}]");
            sh_out
                .lines()
                .find_map(|line| line.split_once(&prefix).map(|(_, rest)| rest.split_whitespace().collect::<Vec<_>>()))
                .unwrap_or_else(|| panic!("missing section {prefix} in:\n{sh_out}"))
        };
        assert_eq!(section(2)[0], ".text", "{sh_out}");
        assert_eq!(section(8)[0], ".note.GNU-stack", "{sh_out}");

        let note_sec = section(9);
        assert_eq!((note_sec[0], note_sec[1], note_sec[6]), (".note.heather", "NOTE", "A"), "{sh_out}");
        let eh_sec = section(10);
        assert_eq!((eh_sec[0], eh_sec[1], eh_sec[6]), (".eh_frame", "X86_64_UNWIND", "A"), "{sh_out}");
        let comment_sec = section(11);
        assert_eq!(
            (comment_sec[0], comment_sec[1], comment_sec[5], comment_sec[6]),
            (".comment", "PROGBITS", "01", "MS"),
            "{sh_out}",
        );
        let dbg_sec = section(12);
        // Flags column is blank when sh_flags == 0 (non-SHF_ALLOC), yielding 9 columns instead of 10.
        assert_eq!((dbg_sec[0], dbg_sec[1], dbg_sec.len()), (".debug_info", "PROGBITS", 9), "{sh_out}");

        // Verify `.eh_frame` CIE decodes cleanly and `extras.o` links with C preserving `.note.heather`.
        let wf_out = run_stdout(&at, "readelf", &["-wf", "extras.o"]);
        assert!(wf_out.contains("CIE") && wf_out.contains("ZERO terminator"), "unexpected readelf -wf:\n{wf_out}");
        at.write(
            "call_extras.c",
            "#include <stdint.h>\nextern uint64_t answer_value(void);\nint main(void) { return answer_value() == 42 ? 0 : 1; }\n",
        );
        at.run(
            "cc",
            &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "call_extras.c", "extras.o", "-o", "call_extras"],
        );
        at.run("./call_extras", &[]);

        // Verify `readelf -n` on `extras.o`, the linked binary, `noted_exec`, and `noted_pie`.
        for file in ["extras.o", "call_extras", "noted_exec", "noted_pie"] {
            let notes_out = run_stdout(&at, "readelf", &["-n", file]);
            assert_heather_notes_decoded(file, &notes_out);
        }

        // Verify page-0 `PT_NOTE` placement and direct Linux execution of both `noted_exec` and `noted_pie`.
        let exec_phdrs = run_stdout(&at, "readelf", &["-lW", "noted_exec"]);
        assert_page0_note_segment("noted_exec", &exec_phdrs, "EXEC (Executable file)");
        let pie_phdrs = run_stdout(&at, "readelf", &["-lW", "noted_pie"]);
        assert_page0_note_segment("noted_pie", &pie_phdrs, "DYN (Position-Independent Executable file)");
        assert!(pie_phdrs.contains("DYNAMIC"), "noted_pie missing PT_DYNAMIC:\n{pie_phdrs}");

        for bin in ["./noted_exec", "./noted_pie"] {
            let status = Command::new(bin).current_dir(&at.0).status().unwrap();
            assert_eq!(status.code(), Some(42), "{bin} exited with {status}");
        }
    });
}
