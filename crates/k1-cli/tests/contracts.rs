//! End-to-end tests for `heather build --contract <file>`, `heather build --note`,
//! and `heather build --archive <file>` across standalone executables (`ET_EXEC`,
//! `--pie`, `--pie --stack segment`, and `RoomVec` heap programs) and relocatable
//! `.o` objects (with `--header` and `--rust`), verified against real `readelf`,
//! `ar`, `nm`, `cc`, `rustc`, the Linux kernel, and `heather check`.
mod place;
use place::{IMPORTS, Place, ROOT};
use std::{fs, process::Command};

/// Run `heather` with `--root .` and `HEATHER_LIB_DIR={ROOT}/lib` so `--proof`
/// modules importing sibling `.hthr` files in the test directory resolve cleanly.
fn heather_beside(at: &Place, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(args)
        .args(["--root", ".", "--cache", &format!("{ROOT}/target/k1-cache")])
        .env("HEATHER_LIB_DIR", format!("{ROOT}/lib"))
        .current_dir(&at.0)
        .output()
        .unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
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

/// Extract all `HEATHER` ELF notes from `LC_ALL=C readelf -n` output as
/// `(description_label, decoded_payload_bytes)` pairs.
fn decode_heather_notes(label: &str, notes_out: &str) -> Vec<(String, Vec<u8>)> {
    let mut found = Vec::new();
    let mut lines = notes_out.lines().peekable();
    while let Some(line) = lines.next() {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("HEATHER") else { continue };
        if !rest.starts_with(char::is_whitespace) { continue }
        let mut parts = rest.trim_start().splitn(2, char::is_whitespace);
        let size_hex = parts.next().unwrap_or("");
        let expected_len = usize::try_from(parse_hex_u64(size_hex)).unwrap();
        let note_type = parts.next().unwrap_or("").trim().to_owned();
        let mut desc = Vec::new();
        while let Some(&next) = lines.peek() {
            let next_trimmed = next.trim_start();
            if let Some(hex_str) = next_trimmed.strip_prefix("description data:") {
                lines.next();
                for tok in hex_str.split_whitespace() {
                    desc.push(u8::from_str_radix(tok, 16).unwrap_or_else(|e| panic!("{label}: bad hex `{tok}`: {e}")));
                }
            } else if !desc.is_empty()
                && !next_trimmed.is_empty()
                && next_trimmed.split_whitespace().all(|t| t.len() == 2 && t.bytes().all(|b| b.is_ascii_hexdigit()))
            {
                lines.next();
                for tok in next_trimmed.split_whitespace() {
                    desc.push(u8::from_str_radix(tok, 16).unwrap());
                }
            } else {
                break;
            }
        }
        assert_eq!(desc.len(), expected_len, "{label}: note `{note_type}` decoded length mismatch in:\n{notes_out}");
        found.push((note_type, desc));
    }
    found
}

/// Assert `readelf -n` decoded both canonical `HEATHER` notes (`NT_HEATHER_CONTRACT = 1`
/// and `NT_HEATHER_PROOF = 2`), returning `(contract_payload, proof_receipt)` as UTF-8 strings.
fn assert_heather_notes(label: &str, notes_out: &str) -> (String, String) {
    let notes = decode_heather_notes(label, notes_out);
    assert_eq!(notes.len(), 2, "{label}: expected 2 HEATHER notes in:\n{notes_out}");
    let contract = String::from_utf8(notes[0].1.clone()).unwrap_or_else(|e| panic!("{label}: contract note not UTF-8: {e}"));
    let receipt = String::from_utf8(notes[1].1.clone()).unwrap_or_else(|e| panic!("{label}: proof note not UTF-8: {e}"));
    assert!(
        notes[0].0.contains("NT_VERSION") || notes[0].0.contains("0x00000001"),
        "{label}: unexpected first HEATHER note type `{}` in:\n{notes_out}",
        notes[0].0,
    );
    assert!(
        notes[1].0.contains("NT_ARCH") || notes[1].0.contains("0x00000002"),
        "{label}: unexpected second HEATHER note type `{}` in:\n{notes_out}",
        notes[1].0,
    );
    assert!(contract.starts_with("heather-contract-v1\n"), "{label}: bad contract note:\n{contract}");
    let hex_digest = receipt
        .strip_prefix("heather-source-v1:sha256:")
        .unwrap_or_else(|| panic!("{label}: bad receipt note `{receipt}`"));
    assert_eq!(hex_digest.len(), 64, "{label}: expected 64-hex sha256 receipt, got `{receipt}`");
    assert!(hex_digest.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')), "{label}: non-hex receipt `{receipt}`");
    (contract, receipt)
}

/// Assert `readelf -lW` shows `PT_NOTE` inside page 0 (`offset + filesz <= 0x1000`, `R`, align `4`)
/// and non-executable `PT_GNU_STACK` (`RW`), returning the `PT_NOTE` file offset.
fn assert_page0_note_segment(label: &str, phdrs_out: &str, expected_type: &str) -> usize {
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
    assert!(filesz > 0 && filesz == memsz, "{label}: PT_NOTE filesz/memsz mismatch ({filesz:#x} vs {memsz:#x})");
    assert!(offset + filesz <= 0x1000, "{label}: PT_NOTE ({offset:#x} + {filesz:#x}) must stay inside page 0");
    assert_eq!(flags, "R", "{label}: PT_NOTE must be read-only");
    assert_eq!(align, 4, "{label}: PT_NOTE must be 4-byte aligned");

    let stack_cols = phdrs_out
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .find(|cols| cols.first() == Some(&"GNU_STACK"))
        .unwrap_or_else(|| panic!("{label}: missing PT_GNU_STACK segment in:\n{phdrs_out}"));
    assert_eq!(stack_cols.get(6), Some(&"RW"), "{label}: GNU_STACK must be non-executable RW");
    usize::try_from(offset).unwrap()
}

/// Locate all `\xNN` byte escape positions inside the slice of `proof` bounded by `start_marker` and `end_marker`.
fn pinned_byte_offsets(proof: &str, start_marker: &str, end_marker: &str) -> Vec<usize> {
    let start = proof.find(start_marker).unwrap_or_else(|| panic!("missing `{start_marker}` in proof"));
    let end = proof[start..].find(end_marker).map(|i| start + i).unwrap_or_else(|| panic!("missing `{end_marker}` after `{start_marker}`"));
    proof[start..end].match_indices("\\x").map(|(i, _)| start + i + 2).collect()
}

fn decode_pinned_bytes(proof: &str, offsets: &[usize]) -> Vec<u8> {
    offsets.iter().map(|&i| u8::from_str_radix(&proof[i..i + 2], 16).unwrap()).collect()
}

fn flip_pinned_byte(proof: &str, offset: usize) -> String {
    let flipped = u8::from_str_radix(&proof[offset..offset + 2], 16).unwrap() ^ 1;
    format!("{}{flipped:02x}{}", &proof[..offset], &proof[offset + 2..])
}

fn presumed_count(contract: &str) -> usize {
    contract.lines().filter(|l| l.trim_start().starts_with("[presumed]")).count()
}

const HELLO: &str = r#"import std::std;
import std::world::output;

fn main(out: &mut Output) {
    let _ := out.write(b"hello contract\n");
}
"#;

const WITH_MEMORY: &str = r#"import std::word;
import std::num;
import std::memory::vec::room;
import std::world::output;
import std::world::tell;

fn main(out: &mut Output) {
    let mut xs := RoomVec::new<u64>();
    xs.push(42);
    let _ := write_number(&mut out, xs[0]);
    let _ := out.write(b"\n");
}
"#;

const OBJECT_MODULE: &str = r#"import std::data::list::buffer;

fn add_u64(x, y: u64) → u64 { x + y }

fn copied(from, to: List<u16>, n: u64, room: n.to_nat() <= to.len(), fits: n.to_nat() <= from.len()) → List<u16> {
    let mut out = Buffer::mk(to, room);
    for i in n { out[i] := from[i]; }
    out.items
}

fn listed(xs: List<u8>, h: xs == [1, 2]) → u64 { 7 }
"#;

#[test]
fn standalone_contract_and_note_across_modes() {
    let at = Place::new("contracts-standalone");
    at.write("hello.hthr", HELLO);

    // 1. Plain ET_EXEC baseline (no --note) vs noted ET_EXEC with --contract and --proof.
    at.beside(&["build", "hello.hthr", "--out", "hello_plain"]);
    let plain_len = fs::read(at.0.join("hello_plain")).unwrap().len();
    assert!(!run_stdout(&at, "readelf", &["-lW", "hello_plain"]).contains("NOTE"));

    at.beside(&[
        "build", "hello.hthr", "--out", "hello_exec",
        "--contract", "hello_exec.contract", "--note", "--proof", "hello_exec_proof.hthr",
    ]);
    let exec_bytes = fs::read(at.0.join("hello_exec")).unwrap();
    assert_eq!(exec_bytes.len(), plain_len, "page-0 PT_NOTE ET_EXEC must add 0 extra pages");
    assert_eq!(run_stdout(&at, "./hello_exec", &[]), "hello contract\n");

    let exec_phdrs = run_stdout(&at, "readelf", &["-lW", "hello_exec"]);
    assert_page0_note_segment("hello_exec", &exec_phdrs, "EXEC (Executable file)");
    let (exec_note, exec_receipt) = assert_heather_notes("hello_exec", &run_stdout(&at, "readelf", &["-n", "hello_exec"]));
    for expected in [
        "kind=executable\n",
        "format=elf64-x86-64-exec\n",
        "stack=system(",
        "caps=stdout\n",
        "syscalls=exit_group,write\n",
    ] {
        assert!(exec_note.contains(expected), "missing `{expected}` in ET_EXEC note:\n{exec_note}");
    }

    let exec_contract = at.read("hello_exec.contract");
    for expected in [
        "[checked] format:",
        "[checked] segments:",
        "[checked] stack:",
        "[checked] startup:",
        "[checked] syscalls: capabilities (stdout); allowlist: exit_group(231), write(1).",
        "[standard] abi:",
        "[presumed] load-addresses:",
        "[presumed] system-stack:",
    ] {
        assert!(exec_contract.contains(expected), "missing `{expected}` in:\n{exec_contract}");
    }
    assert!(!exec_contract.contains("mmap") && !exec_contract.contains("fcntl"), "unexpected syscall in:\n{exec_contract}");

    assert!(at.beside(&["check", "hello_exec_proof.hthr"]).contains("hello_exec_proof.hthr: checked "));
    let exec_proof = at.read("hello_exec_proof.hthr");
    for part in [
        "theorem contract_right:",
        "theorem contract_is:",
        "theorem note_payload_right:",
        "theorem note_payload_is:",
        "theorem passes: whole.passes_with_notes(notes, file) = true",
        "theorem made: whole.MadeWithNotes(main, notes, file)",
    ] {
        assert!(exec_proof.contains(part), "missing `{part}` in hello_exec_proof.hthr");
    }

    // 2. Static PIE (`--pie`): eliminates `[presumed] load-addresses`.
    at.beside(&["build", "hello.hthr", "--pie", "--out", "hello_pie", "--contract", "hello_pie.contract", "--note"]);
    assert_eq!(run_stdout(&at, "./hello_pie", &[]), "hello contract\n");
    let pie_contract = at.read("hello_pie.contract");
    assert!(!pie_contract.contains("[presumed] load-addresses:"), "{pie_contract}");
    assert!(pie_contract.contains("[presumed] system-stack:"), "{pie_contract}");
    assert_eq!(presumed_count(&pie_contract) + 1, presumed_count(&exec_contract));

    // 3. Static PIE + segment stack (`--pie --stack segment`): eliminates `[presumed] system-stack` too.
    at.beside(&["build", "hello.hthr", "--pie", "--stack", "segment", "--out", "hello_pie_seg_plain"]);
    let pie_seg_plain_len = fs::read(at.0.join("hello_pie_seg_plain")).unwrap().len();

    at.beside(&[
        "build", "hello.hthr", "--pie", "--stack", "segment",
        "--out", "hello_pie_seg", "--contract", "hello_pie_seg.contract", "--note", "--proof", "hello_pie_seg_proof.hthr",
    ]);
    at.beside(&[
        "build", "hello.hthr", "--pie", "--stack", "segment",
        "--out", "hello_pie_seg_noproof", "--note",
    ]);
    let pie_seg_bytes = fs::read(at.0.join("hello_pie_seg")).unwrap();
    let pie_seg_noproof_bytes = fs::read(at.0.join("hello_pie_seg_noproof")).unwrap();
    assert_eq!(pie_seg_bytes.len(), pie_seg_plain_len, "page-0 PT_NOTE PIE must add 0 extra pages");
    assert_eq!(pie_seg_bytes, pie_seg_noproof_bytes, "--note binary must be independent of --proof");
    assert_eq!(run_stdout(&at, "./hello_pie_seg", &[]), "hello contract\n");

    let pie_seg_contract = at.read("hello_pie_seg.contract");
    assert!(!pie_seg_contract.contains("[presumed] load-addresses:"), "{pie_seg_contract}");
    assert!(!pie_seg_contract.contains("[presumed] system-stack:"), "{pie_seg_contract}");
    assert!(!pie_seg_contract.contains("mmap") && !pie_seg_contract.contains("fcntl"), "{pie_seg_contract}");
    assert_eq!(presumed_count(&pie_seg_contract) + 1, presumed_count(&pie_contract));

    let pie_seg_phdrs = run_stdout(&at, "readelf", &["-lW", "hello_pie_seg"]);
    let note_off = assert_page0_note_segment("hello_pie_seg", &pie_seg_phdrs, "DYN (Position-Independent Executable file)");
    assert!(pie_seg_phdrs.contains("DYNAMIC"), "hello_pie_seg missing PT_DYNAMIC:\n{pie_seg_phdrs}");
    let (pie_seg_note, pie_seg_receipt) =
        assert_heather_notes("hello_pie_seg", &run_stdout(&at, "readelf", &["-n", "hello_pie_seg"]));
    assert_ne!(exec_receipt, pie_seg_receipt, "different build specs must yield distinct source receipts");
    for expected in [
        "format=elf64-x86-64-pie\n",
        "stack=segment(",
        "syscalls=exit_group,write\n",
    ] {
        assert!(pie_seg_note.contains(expected), "missing `{expected}` in PIE+segment note:\n{pie_seg_note}");
    }

    // Proof checks cleanly and rejects 1-bit tampering of `contract`, `note_payload`, or embedded note bytes in `file`.
    assert!(at.beside(&["check", "hello_pie_seg_proof.hthr"]).contains("hello_pie_seg_proof.hthr: checked "));
    let proof = at.read("hello_pie_seg_proof.hthr");
    assert!(proof.contains("theorem passes: whole.pie_passes_with_notes(notes, file) = true"));
    assert!(proof.contains("theorem made: whole.MadePieWithNotes(main, notes, file)"));

    let c_offsets = pinned_byte_offsets(&proof, "fn contract →", "theorem contract_right");
    assert_eq!(decode_pinned_bytes(&proof, &c_offsets), pie_seg_contract.as_bytes());
    at.write("wrong_contract.hthr", &flip_pinned_byte(&proof, c_offsets[0]));
    let (good, said) = heather_beside(&at, &["check", "wrong_contract.hthr"]);
    assert!(!good && said.contains("theorem contract_right: "), "{said}");

    let n_offsets = pinned_byte_offsets(&proof, "fn note_payload →", "theorem note_payload_right");
    assert_eq!(decode_pinned_bytes(&proof, &n_offsets), pie_seg_note.as_bytes());
    at.write("wrong_note_payload.hthr", &flip_pinned_byte(&proof, n_offsets[0]));
    let (good, said) = heather_beside(&at, &["check", "wrong_note_payload.hthr"]);
    assert!(!good && said.contains("theorem note_payload_right: "), "{said}");

    let f_offsets = pinned_byte_offsets(&proof, "fn file →", "theorem passes");
    assert_eq!(f_offsets.len(), pie_seg_bytes.len());
    // Byte at `note_off + 20` lies inside the embedded `NT_HEATHER_CONTRACT` descriptor in page 0.
    at.write("wrong_file_note.hthr", &flip_pinned_byte(&proof, f_offsets[note_off + 20]));
    let (good, said) = heather_beside(&at, &["check", "wrong_file_note.hthr"]);
    assert!(!good && said.contains("theorem passes: "), "{said}");
}

#[test]
fn with_memory_program_contract_and_note() {
    let at = Place::new("contracts-with-memory");
    at.write("mem.hthr", WITH_MEMORY);

    at.beside(&[
        "build", "mem.hthr", "--pie", "--stack", "segment",
        "--out", "mem", "--contract", "mem.contract", "--note", "--proof", "mem_proof.hthr",
    ]);
    assert_eq!(run_stdout(&at, "./mem", &[]), "42\n");

    let contract = at.read("mem.contract");
    assert!(contract.contains("[checked] syscalls:") && contract.contains("mmap(9)"), "{contract}");
    assert!(!contract.contains("[presumed] load-addresses:") && !contract.contains("[presumed] system-stack:"), "{contract}");

    let phdrs = run_stdout(&at, "readelf", &["-lW", "mem"]);
    assert_page0_note_segment("mem", &phdrs, "DYN (Position-Independent Executable file)");
    let (note, _) = assert_heather_notes("mem", &run_stdout(&at, "readelf", &["-n", "mem"]));
    assert!(note.contains("mmap"), "expected mmap in with-memory note:\n{note}");

    assert!(at.beside(&["check", "mem_proof.hthr"]).contains("mem_proof.hthr: checked "));
    let proof = at.read("mem_proof.hthr");
    assert!(proof.contains("theorem made: whole.MadePieSoWithNotes(promise, notes, file)"), "{proof}");
}

#[test]
fn object_contract_note_and_archive_e2e() {
    let at = Place::new("contracts-object");
    at.write("sample.hthr", &format!("{IMPORTS}{OBJECT_MODULE}"));

    let said = at.beside(&[
        "build", "sample.hthr",
        "--export", "add_u64", "--export", "copied", "--export", "listed",
        "--obj", "lib.o", "--header", "lib.h", "--rust", "lib.rs",
        "--contract", "lib.contract", "--note", "--archive", "libsample.a", "--proof", "proof.hthr",
    ]);
    assert!(
        said.contains("and the Rust bindings match the Rust #[repr(C)]/System V ABI, and the static archive symbol table matches the exported symbols."),
        "{said}",
    );

    // 1. Contract lists exports, guarded vs unguarded preconditions, and epistemic bases.
    let contract = at.read("lib.contract");
    for expected in [
        "Heather System Contract (ELF64 x86-64 relocatable object (ET_REL)):",
        "[checked] format:",
        "[checked] syscalls: none",
        "[checked] export add_u64:",
        "[checked] export copied:",
        "runtime-guarded (ud2 on failure):",
        "[checked] export listed:",
        "[presumed] caller listed:",
        "h: xs == [1, 2]",
        "[standard] abi:",
        "[presumed] cpu:",
        "[presumed] linker:",
        "[presumed] caller:",
    ] {
        assert!(contract.contains(expected), "missing `{expected}` in:\n{contract}");
    }

    // 2. `.o` has `.note.heather` (`NOTE`, `A`) at section [ 9], and `readelf -n` decodes both notes.
    let sh_out = run_stdout(&at, "readelf", &["-SW", "lib.o"]);
    assert!(sh_out.contains("There are 10 section headers"), "unexpected section count:\n{sh_out}");
    let sec9: Vec<_> = sh_out
        .lines()
        .find_map(|l| l.split_once("[ 9]").map(|(_, rest)| rest.split_whitespace().collect()))
        .unwrap_or_else(|| panic!("missing section [ 9] in:\n{sh_out}"));
    assert_eq!((sec9[0], sec9[1], sec9[6]), (".note.heather", "NOTE", "A"), "{sh_out}");

    let (obj_note, obj_receipt) = assert_heather_notes("lib.o", &run_stdout(&at, "readelf", &["-n", "lib.o"]));
    for expected in [
        "kind=object\n",
        "format=elf64-x86-64-rel\n",
        "syscalls=none\n",
        "exports=add_u64,copied,listed\n",
    ] {
        assert!(obj_note.contains(expected), "missing `{expected}` in object note:\n{obj_note}");
    }

    // 3. Static archive `libsample.a` passes `ar -t`, `nm -s`, and links + runs with `cc`, preserving notes!
    let ar_list = run_stdout(&at, "ar", &["-t", "libsample.a"]);
    assert_eq!(ar_list.lines().collect::<Vec<_>>(), ["lib.o"], "{ar_list}");
    let nm_out = run_stdout(&at, "nm", &["-s", "libsample.a"]);
    for expected in ["Archive index:", "add_u64 in lib.o", "copied in lib.o", "listed in lib.o"] {
        assert!(nm_out.contains(expected), "missing `{expected}` in nm -s:\n{nm_out}");
    }

    at.write(
        "main.c",
        r#"
#include "lib.h"
int main(void) {
    if (add_u64(40, 2) != 42) return 1;
    uint16_t from[3] = {10, 20, 30};
    uint16_t to[3] = {0, 0, 0};
    struct copied_result r = copied(from, 3, to, 3, 2);
    if (r.items != to || r.length != 3 || to[0] != 10 || to[1] != 20 || to[2] != 0) return 2;
    uint8_t pair[2] = {1, 2};
    if (listed(pair, 2) != 7) return 3;
    return 0;
}
"#,
    );
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "main.c", "libsample.a", "-o", "app"]);
    at.run("./app", &[]);

    let (linked_note, linked_receipt) = assert_heather_notes("app", &run_stdout(&at, "readelf", &["-n", "app"]));
    assert_eq!((linked_note, linked_receipt), (obj_note, obj_receipt), "linked binary must preserve HEATHER notes");

    // 4. Rust Edition 2024 bindings compile cleanly alongside --note / --archive.
    at.run("rustc", &["--edition", "2024", "--crate-type", "lib", "-D", "warnings", "lib.rs", "-o", "libbindings.rlib"]);

    // 5. Proof checks cleanly and rejects 1-bit tampering of `contract`, `archive`, or `file`.
    assert!(at.beside(&["check", "proof.hthr"]).contains("proof.hthr: checked "));
    let proof = at.read("proof.hthr");
    for part in [
        "theorem note_payload_right:",
        "theorem note_payload_is:",
        "theorem file_right: Native::file_ok_with_extras(",
        "theorem written: Native::FileMadeWithExtras(",
        "theorem notes_read: Native::FileNotesRead(notes, file)",
        "theorem header_abi_sound:",
        "theorem rust_abi_sound:",
        "theorem contract_right:",
        "theorem contract_is:",
        "theorem archive_right: Native::is_archive(b\"lib.o\", file, archive) = true",
        "theorem archive_symtab_sound: Native::ArchiveSound(b\"lib.o\", file, archive)",
        "Elf::exported_with_extras(",
        "Elf::exported_tested_with_extras(",
    ] {
        assert!(proof.contains(part), "missing `{part}` in object proof.hthr");
    }

    let c_offsets = pinned_byte_offsets(&proof, "fn contract →", "theorem contract_right");
    assert_eq!(decode_pinned_bytes(&proof, &c_offsets), contract.as_bytes());
    at.write("wrong_contract.hthr", &flip_pinned_byte(&proof, c_offsets[0]));
    let (good, said) = heather_beside(&at, &["check", "wrong_contract.hthr"]);
    assert!(!good && said.contains("theorem contract_right: "), "{said}");

    let a_offsets = pinned_byte_offsets(&proof, "fn archive →", "theorem archive_right");
    assert_eq!(decode_pinned_bytes(&proof, &a_offsets), fs::read(at.0.join("libsample.a")).unwrap());
    at.write("wrong_archive.hthr", &flip_pinned_byte(&proof, a_offsets[0]));
    let (good, said) = heather_beside(&at, &["check", "wrong_archive.hthr"]);
    assert!(!good && said.contains("theorem archive_right: "), "{said}");

    let f_offsets = pinned_byte_offsets(&proof, "fn file →", "theorem file_right");
    assert_eq!(decode_pinned_bytes(&proof, &f_offsets), fs::read(at.0.join("lib.o")).unwrap());
    at.write("wrong_obj.hthr", &flip_pinned_byte(&proof, f_offsets[0]));
    let (good, said) = heather_beside(&at, &["check", "wrong_obj.hthr"]);
    assert!(!good && said.contains("theorem file_right: "), "{said}");

    // 6. `--archive` works cleanly WITHOUT `--obj`, using `<stem>.o` as member name and writing no `.o` file.
    at.beside(&["build", "sample.hthr", "--export", "add_u64", "--archive", "libsolo.a", "--header", "solo.h"]);
    assert!(at.0.join("libsolo.a").is_file());
    assert!(!at.0.join("sample.o").exists(), "--archive without --obj must not write sample.o");
    assert_eq!(run_stdout(&at, "ar", &["-t", "libsolo.a"]).lines().collect::<Vec<_>>(), ["sample.o"]);
    assert!(run_stdout(&at, "nm", &["-s", "libsolo.a"]).contains("add_u64 in sample.o"));
    at.write("solo.c", "#include \"solo.h\"\nint main(void) { return add_u64(19, 23) == 42 ? 0 : 1; }\n");
    at.run("cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-Wl,--fatal-warnings", "solo.c", "libsolo.a", "-o", "solo_app"]);
    at.run("./solo_app", &[]);
}

#[test]
fn contract_note_archive_refusals_and_cache_toggling() {
    let at = Place::new("contracts-refuse-cache");
    at.write("prog.hthr", &format!("{IMPORTS}fn main() {{}}\nfn inc(x: u64) → u64 {{ x + 1 }}\n"));

    // 1. Flag refusals.
    for (args, why) in [
        (&["build", "prog.hthr", "--archive", "libprog.a"][..], "--archive is for an object file, and no function is exported"),
        (&["build", "prog.hthr", "--export", "inc"][..], "missing --obj"),
        (&["build", "prog.hthr", "--out", "same", "--contract", "same"][..], "distinct"),
        (&["build", "prog.hthr", "--export", "inc", "--obj", "same.o", "--archive", "same.o"][..], "distinct"),
        (&["build", "prog.hthr", "--export", "inc", "--obj", "same.o", "--contract", "same.o"][..], "distinct"),
        (&["build", "prog.hthr", "--contract", "prog.hthr"][..], "overwrite"),
        (&["build", "prog.hthr", "--export", "inc", "--archive", "prog.hthr"][..], "overwrite"),
    ] {
        let (good, said) = at.heather(args);
        assert!(!good && said.contains(why), "{args:?}\n{said}");
    }

    // 2. Executable cache toggling: off -> on -> off produces distinct fresh outputs.
    at.beside(&["build", "prog.hthr", "--out", "exe_off_1"]);
    let exe_off_1 = fs::read(at.0.join("exe_off_1")).unwrap();
    assert!(!run_stdout(&at, "readelf", &["-lW", "exe_off_1"]).contains("NOTE"));

    at.beside(&["build", "prog.hthr", "--out", "exe_on", "--note", "--contract", "exe.contract"]);
    let exe_on = fs::read(at.0.join("exe_on")).unwrap();
    assert_ne!(exe_off_1, exe_on, "toggling --note on must bypass non-note cache");
    assert_page0_note_segment("exe_on", &run_stdout(&at, "readelf", &["-lW", "exe_on"]), "EXEC (Executable file)");
    assert!(at.read("exe.contract").contains("[checked] syscalls:"));

    at.beside(&["build", "prog.hthr", "--out", "exe_off_2"]);
    assert_eq!(fs::read(at.0.join("exe_off_2")).unwrap(), exe_off_1);

    // 3. Object cache toggling: off -> on -> off produces distinct fresh outputs.
    at.beside(&["build", "prog.hthr", "--export", "inc", "--obj", "obj_off_1.o"]);
    let obj_off_1 = fs::read(at.0.join("obj_off_1.o")).unwrap();
    assert!(run_stdout(&at, "readelf", &["-SW", "obj_off_1.o"]).contains("There are 9 section headers"));

    at.beside(&["build", "prog.hthr", "--export", "inc", "--obj", "obj_on.o", "--note", "--contract", "obj.contract"]);
    let obj_on = fs::read(at.0.join("obj_on.o")).unwrap();
    assert_ne!(obj_off_1, obj_on, "toggling --note on must bypass non-note object cache");
    let sh_on = run_stdout(&at, "readelf", &["-SW", "obj_on.o"]);
    assert!(sh_on.contains("There are 10 section headers") && sh_on.contains(".note.heather"), "{sh_on}");
    assert!(at.read("obj.contract").contains("[checked] export inc:"));

    at.beside(&["build", "prog.hthr", "--export", "inc", "--obj", "obj_off_2.o"]);
    assert_eq!(fs::read(at.0.join("obj_off_2.o")).unwrap(), obj_off_1);
}
