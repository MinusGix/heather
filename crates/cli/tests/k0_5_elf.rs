//! The K0.5 executable as `heather export k0 --emit-k0-5` writes it: its
//! bytes are pinned, and it is run on the `.k0` conformance corpus
//! (`crates/core-kernel/tests/conformance/`), where `MANIFEST.tsv` says what
//! `k0_check` and `k0_lean` make of each file and what K0.5 does.
//!
//! The emitter takes the bytes from `k0_5_elf_image::k0_5_elf_file_nats()`,
//! which `lib/c0/k0_5_elf_image.hthr` proves to be the header followed by
//! `assemble(no_fills(), k0_5_elf_prog(), Nil)`, and refuses to write them
//! unless a second assembler in Rust gives the same
//! (`issues/k0-5-elf-bytes-unbound.md`).
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

use heather_cache::sha256::{hex, sha256};
use heather_cli::showcase;

/// The executable's SHA-256 and length. The K0.5 theorems are about the
/// program these bytes encode, so an edit to `k0_5_elf_prog()` or to an
/// instruction's encoding changes both, and is reviewed as a change to what
/// the theorems describe. `scripts/k0-5-verify` replays those theorems.
const ELF_SHA256: &str = "d6fe7c20ea7a89c6bdc9b3253913be38c11989bfc43cb75eb7dd374e4b19573b";
const ELF_LEN: usize = 198_628;

/// Files the other two checkers call malformed and K0.5 accepts, each a gap
/// recorded in `issues/k0-5-input-validation.md` and in the corpus README.
/// The test fails when K0.5 starts refusing one, so the list cannot go stale.
const K05_ACCEPTS_MALFORMED: &[&str] = &[
    "cases/m_cr_only_line.k0",
    "cases/m_dup_name.k0",
    "cases/m_empty.k0",
    "cases/m_no_bytes.k0",
    "cases/m_nodes_only.k0",
    "cases/m_number_u32_overflow.k0",
];

fn corpus() -> PathBuf {
    showcase::repo_root().join("crates/core-kernel/tests/conformance")
}

/// One emission for the whole target, through the declaration cache the
/// other K0 tests share.
fn k0_5() -> &'static Path {
    static ELF: OnceLock<PathBuf> = OnceLock::new();
    ELF.get_or_init(|| {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("k0-5-elf-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let out = dir.join("k0_5");
        let root = showcase::repo_root();
        let _slot = showcase::bounded_compile_slot();
        let result = Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args(["export", "k0", "--cache-dir"])
            .arg(heather_cache::shared_store(&root, heather_cache::DECL_CACHE))
            .arg("--emit-k0-5")
            .arg(&out)
            .arg("lib/c0/k0_5_elf_image.hthr")
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        out
    })
}

/// K0.5's exit status and its five-word summary, when it wrote one:
/// verified, axioms, out of fuel, skipped for a dependency, rejected.
fn run(input: &[u8]) -> (i32, Option<[u64; 5]>) {
    let mut child = Command::new(k0_5())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let bytes = input.to_vec();
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(&bytes);
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    assert!(out.stderr.is_empty(), "K0.5 wrote to stderr");
    let summary = (out.stdout.len() == 40).then(|| {
        let mut words = [0u64; 5];
        for (word, chunk) in words.iter_mut().zip(out.stdout.chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        words
    });
    assert!(out.stdout.is_empty() || summary.is_some(), "K0.5 wrote {} bytes, not a summary", out.stdout.len());
    (out.status.code().expect("K0.5 was killed by a signal"), summary)
}

struct Row {
    file: String,
    /// What `k0_check` and `k0_lean` exit with.
    exit: i32,
    verdicts: Vec<String>,
    k05: i32,
}

fn manifest() -> Vec<Row> {
    let text = std::fs::read_to_string(corpus().join("MANIFEST.tsv")).unwrap();
    text.lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| {
            let cols: Vec<&str> = line.split('\t').collect();
            assert_eq!(cols.len(), 5, "MANIFEST.tsv: five tab-separated columns: {line}");
            Row {
                file: cols[0].to_string(),
                exit: cols[1].parse().unwrap(),
                verdicts: if cols[2] == "-" { Vec::new() } else { cols[2].split(',').map(str::to_string).collect() },
                k05: cols[3].parse().unwrap(),
            }
        })
        .collect()
}

/// The summary K0.5 must write for a certificate with these verdicts.
fn summary_of(verdicts: &[String]) -> [u64; 5] {
    let count = |class: &str| verdicts.iter().filter(|v| *v == class).count() as u64;
    [count("verified"), count("axiom"), count("skipped-fuel"), count("skipped-dep"), count("rejected")]
}

#[test]
fn the_emitted_bytes_are_the_pinned_ones() {
    let bytes = std::fs::read(k0_5()).unwrap();
    assert_eq!(bytes.len(), ELF_LEN);
    assert_eq!(
        hex(&sha256(&bytes)),
        ELF_SHA256,
        "the K0.5 executable changed: see ELF_SHA256 for what that means"
    );
}

#[test]
fn k0_5_classifies_the_corpus_as_the_manifest_says() {
    let rows = manifest();
    let lenient: BTreeSet<&str> = K05_ACCEPTS_MALFORMED.iter().copied().collect();
    let listed: BTreeSet<&str> =
        rows.iter().filter(|row| row.exit == 2 && row.k05 == 0).map(|row| row.file.as_str()).collect();
    assert_eq!(listed, lenient, "MANIFEST.tsv and K05_ACCEPTS_MALFORMED name different files");

    let mut wrong = Vec::new();
    for row in &rows {
        let input = std::fs::read(corpus().join(&row.file)).unwrap();
        let (exit, summary) = run(&input);
        if exit != row.k05 {
            wrong.push(format!("{}: K0.5 exits {exit}, the manifest says {}", row.file, row.k05));
            continue;
        }
        match row.exit {
            // Accepted by the others: accepted here, with every declaration counted.
            0 => {
                if exit != 0 || summary != Some(summary_of(&row.verdicts)) {
                    wrong.push(format!("{}: accepted elsewhere, K0.5 gives {exit} {summary:?}", row.file));
                }
            }
            // Refused by the others: refused here, verdict for verdict.
            1 => {
                if !matches!(exit, 20 | 21) || summary != Some(summary_of(&row.verdicts)) {
                    wrong.push(format!("{}: refused elsewhere, K0.5 gives {exit} {summary:?}", row.file));
                }
            }
            // Malformed for the others: refused here, the known gaps apart.
            _ => {
                if exit == 0 && !lenient.contains(row.file.as_str()) {
                    wrong.push(format!("{}: malformed elsewhere, K0.5 accepts it", row.file));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `scripts/k0-5-check` runs K0.5 and vouches only for text input that
/// declares something, no name twice, with a summary that accounts for every
/// declaration. That leaves two of the six gaps, both grammar leniencies in
/// which every declaration is still checked.
#[test]
fn the_wrapper_closes_the_gaps_that_check_nothing() {
    let script = showcase::repo_root().join("scripts/k0-5-check");
    let still_accepted: BTreeSet<&str> =
        ["cases/m_cr_only_line.k0", "cases/m_number_u32_overflow.k0"].into_iter().collect();
    let mut wrong = Vec::new();
    for row in manifest() {
        let out = Command::new("bash")
            .arg(&script)
            .arg(k0_5())
            .arg(corpus().join(&row.file))
            .output()
            .unwrap();
        let exit = out.status.code().unwrap();
        // A malformed file is refused as malformed (2) or, where K0.5 reads
        // it and rejects a declaration, as rejected (1).
        let right = match row.exit {
            2 if still_accepted.contains(row.file.as_str()) => exit == 0,
            2 => exit == 1 || exit == 2,
            other => exit == other,
        };
        if !right {
            wrong.push(format!("{}: the wrapper exits {exit}; the other checkers exit {}", row.file, row.exit));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What exit status 0 does and does not mean today: K0.5 takes input that
/// does not begin with `k0 1` for its binary form, and there an empty stream
/// passes with nothing checked. Its theorem assumes the text prefix
/// (`HasK0TextPrefix` in `lib/c0/k0_5_start_sound.hthr`).
#[test]
fn only_input_that_begins_with_the_header_is_read_as_text() {
    let tiny = std::fs::read(corpus().join("cases/ok_tiny.k0")).unwrap();
    assert_eq!(run(&tiny), (0, Some([3, 0, 0, 0, 0])));
    // One space ahead of the header and the same bytes are no longer text.
    let mut shifted = b" ".to_vec();
    shifted.extend_from_slice(&tiny);
    let (exit, summary) = run(&shifted);
    assert_ne!(exit, 0);
    assert_eq!(summary, None);
    // No input at all: accepted, and the summary says nothing was verified.
    assert_eq!(run(b""), (0, Some([0, 0, 0, 0, 0])));
}
