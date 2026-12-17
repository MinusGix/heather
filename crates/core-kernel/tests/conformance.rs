//! `.k0` wire conformance, and the Rust-versus-Lean differential.
//!
//! `tests/conformance/MANIFEST.tsv` says how every reader must classify each
//! file of the corpus. This suite holds `k0_check` to it, and `k0_lean` too
//! when `K0_LEAN_BIN` names a built binary (`scripts/k0-conformance` builds it
//! and sets `K0_CONFORMANCE_REQUIRE_LEAN=1`, which turns a missing binary
//! into a failure). It then mutates the accepted certificates one token at a
//! time and requires both checkers, and Rust's serial and parallel drivers,
//! to give every mutant the same verdicts.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use heather_core_kernel::check::{
    CheckConfig, DeclStatus, check_env_with_subst_limit, check_wire_parallel,
};
use heather_core_kernel::reduce::MAX_SUBST_FUEL;
use heather_core_kernel::wire::{MAX_WIRE_DEPTH, decode_wire};

const K0_CHECK: &str = env!("CARGO_BIN_EXE_k0_check");

/// Fuel for mutants: two orders of magnitude over what any base needs, so
/// only a term that really diverges runs out.
const MUTANT_FUEL: u64 = 200_000;

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/conformance")
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("k0-conformance").join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// The Lean checker to compare against, if one was named.
fn lean_bin() -> Option<String> {
    match std::env::var("K0_LEAN_BIN") {
        Ok(p) if !p.is_empty() => {
            assert!(Path::new(&p).is_file(), "K0_LEAN_BIN names no file: {p}");
            Some(p)
        }
        _ => {
            assert!(
                std::env::var("K0_CONFORMANCE_REQUIRE_LEAN").is_err(),
                "K0_CONFORMANCE_REQUIRE_LEAN is set but K0_LEAN_BIN is not"
            );
            eprintln!("note: K0_LEAN_BIN is not set; the Lean half of this test did not run");
            None
        }
    }
}

/// What a checker said about one file.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    exit: i32,
    verdicts: Vec<String>,
}

impl Outcome {
    fn show(&self) -> String {
        format!("exit {} [{}]", self.exit, self.verdicts.join(","))
    }

    /// A declaration ran out of fuel, so the verdicts after it depend on how
    /// the implementation counts steps.
    fn inconclusive(&self) -> bool {
        self.verdicts.iter().any(|v| v == "skipped-fuel")
    }
}

fn run(bin: &str, flags: &[&str], file: &Path) -> Outcome {
    let out = Command::new(bin)
        .args(flags)
        .arg("--verdicts")
        .arg(file)
        .output()
        .unwrap_or_else(|e| panic!("run {bin}: {e}"));
    let exit = out
        .status
        .code()
        .unwrap_or_else(|| panic!("{bin} {} died on a signal: {:?}", file.display(), out.status));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut verdicts = Vec::new();
    for line in stdout.lines() {
        let mut parts = line.split('\t');
        if parts.next() != Some("verdict") {
            continue;
        }
        let idx: usize = parts.next().unwrap().parse().unwrap();
        assert_eq!(idx, verdicts.len(), "{bin}: verdict lines out of order");
        verdicts.push(parts.next().unwrap().to_string());
    }
    Outcome { exit, verdicts }
}

fn class(st: &DeclStatus) -> &'static str {
    match st {
        DeclStatus::Verified => "verified",
        DeclStatus::Axiom => "axiom",
        DeclStatus::SkippedFuel => "skipped-fuel",
        DeclStatus::SkippedDependsOn(_) => "skipped-dep",
        DeclStatus::Rejected(_) => "rejected",
    }
}

fn outcome_of(statuses: &[DeclStatus]) -> Outcome {
    let verdicts: Vec<String> = statuses.iter().map(|s| class(s).to_string()).collect();
    let ok = verdicts.iter().all(|v| v == "verified");
    Outcome { exit: if ok { 0 } else { 1 }, verdicts }
}

/// The verdict `k0_check` gives, computed in this process: serial driver and
/// parallel driver.
fn rust_outcomes(text: &str, fuel: u64) -> (Outcome, Outcome) {
    let malformed = Outcome { exit: 2, verdicts: Vec::new() };
    let Ok(prog) = decode_wire(text) else {
        return (malformed.clone(), malformed);
    };
    if prog.decls.is_empty() {
        return (malformed.clone(), malformed);
    }
    let cfg = CheckConfig { fuel_per_decl: fuel, allow_axioms: false, max_level: None };
    let serial = check_env_with_subst_limit(&prog.materialize(), cfg, MAX_SUBST_FUEL);
    let parallel = check_wire_parallel(&prog, cfg, MAX_SUBST_FUEL, 3, false);
    (outcome_of(&serial.statuses), outcome_of(&parallel.statuses))
}

struct Row {
    file: String,
    want: Outcome,
}

fn manifest() -> Vec<Row> {
    let text = fs::read_to_string(corpus().join("MANIFEST.tsv")).unwrap();
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert_eq!(cols.len(), 5, "MANIFEST.tsv: five tab-separated columns: {line}");
        // The fourth is the K0.5 executable's exit status, which
        // `crates/cli/tests/k0_5_elf.rs` holds it to.
        assert!(cols[3].parse::<u8>().is_ok(), "MANIFEST.tsv: the k0.5 column is an exit status: {line}");
        let verdicts = if cols[2] == "-" {
            Vec::new()
        } else {
            cols[2].split(',').map(str::to_string).collect()
        };
        rows.push(Row {
            file: cols[0].to_string(),
            want: Outcome { exit: cols[1].parse().unwrap(), verdicts },
        });
    }
    rows
}

#[test]
fn every_corpus_file_is_in_the_manifest() {
    let listed: BTreeSet<String> = manifest().into_iter().map(|r| r.file).collect();
    let mut present = BTreeSet::new();
    for dir in ["cases", "base"] {
        for entry in fs::read_dir(corpus().join(dir)).unwrap() {
            let name = entry.unwrap().file_name().into_string().unwrap();
            if name.ends_with(".k0") {
                present.insert(format!("{dir}/{name}"));
            }
        }
    }
    assert_eq!(listed, present, "MANIFEST.tsv and the corpus directories disagree");
}

#[test]
fn checkers_classify_the_corpus_as_the_manifest_says() {
    let lean = lean_bin();
    let mut wrong = Vec::new();
    for row in manifest() {
        let file = corpus().join(&row.file);
        let mut runs: Vec<(String, Outcome)> = vec![
            ("k0_check".into(), run(K0_CHECK, &[], &file)),
            ("k0_check --parallel".into(), run(K0_CHECK, &["--parallel", "--jobs", "3"], &file)),
        ];
        if let Some(lean) = &lean {
            runs.push(("k0_lean".into(), run(lean, &[], &file)));
            // Two workers: each of Lean's dedicated threads reserves enough
            // address space that a third does not fit under `scripts/test`'s cap.
            runs.push(("k0_lean --parallel".into(), run(lean, &["--parallel", "--jobs", "2"], &file)));
            runs.push(("k0_lean --legacy".into(), run(lean, &["--legacy"], &file)));
        }
        for (who, got) in runs {
            if got != row.want {
                wrong.push(format!(
                    "{}: {who} gave {}, the manifest says {}",
                    row.file,
                    got.show(),
                    row.want.show()
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{} disagreement(s):\n{}", wrong.len(), wrong.join("\n"));
}

#[test]
fn exit_status_follows_the_flags() {
    let lean = lean_bin();
    let mut bins = vec![K0_CHECK.to_string()];
    bins.extend(lean);
    let tiny = corpus().join("cases/ok_tiny.k0");
    let axiom = corpus().join("cases/r_axiom.k0");
    let poisoned = corpus().join("cases/r_dep_poisoned.k0");
    let missing = corpus().join("cases/no_such_file.k0");
    for bin in &bins {
        // An admitted axiom is not a failure once the flag asks for it.
        let got = run(bin, &["--allow-axioms"], &axiom);
        assert_eq!(got.exit, 0, "{bin}");
        assert_eq!(got.verdicts.last().map(String::as_str), Some("axiom"), "{bin}");

        // Out of fuel is a failure unless `--lenient` asks for the old rule,
        // and `--strict` is still accepted.
        let got = run(bin, &["--fuel", "0"], &tiny);
        assert_eq!(got.exit, 1, "{bin}: {}", got.show());
        assert_eq!(got.verdicts, ["skipped-fuel", "skipped-dep", "skipped-dep"], "{bin}");
        assert_eq!(run(bin, &["--strict", "--fuel", "0"], &tiny).exit, 1, "{bin}");
        assert_eq!(run(bin, &["--lenient", "--fuel", "0"], &tiny).exit, 0, "{bin}");

        // A rejection fails either way.
        assert_eq!(run(bin, &["--lenient"], &poisoned).exit, 1, "{bin}");

        // The universe bound: `ok_tiny` stays under it, level 0 is too low
        // for a certificate that mentions `Type 0`.
        assert_eq!(run(bin, &["--max-level", "3"], &tiny).exit, 0, "{bin}");

        // What cannot be read at all is status 2, not a rejection.
        assert_eq!(run(bin, &[], &missing).exit, 2, "{bin}");
        assert_eq!(run(bin, &["--no-such-flag"], &tiny).exit, 2, "{bin}");
    }
}

/// `succ` applied `depth - 1` times to `zero`: an expression of that depth.
fn succ_tower(depth: u32) -> String {
    let mut text = String::from("k0 1\nn nat\nn zero\n");
    for i in 1..depth {
        text.push_str(&format!("n succ {i}\n"));
    }
    text.push_str(&format!("d tower 0 {depth}\n"));
    text
}

/// `--print-statement` writes the whole type the certificate gives a
/// declaration: what a reader compares with the theorem they meant, since
/// the exporter that wrote the certificate is not verified.
#[test]
fn a_statement_can_be_printed_in_full() {
    let file = corpus().join("base/nat_add_comm.k0");
    let out = Command::new(K0_CHECK)
        .args(["--print-statement", "nat::Nat::add_comm"])
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    let mut lines = stdout.lines();
    assert_eq!(lines.next(), Some("statement\t6\tverified\tnat::Nat::add_comm"));
    assert_eq!(
        lines.next(),
        Some("(Pi Nat -> (Pi Nat -> (((nat::Nat::add #1) #0) = ((nat::Nat::add #0) #1))))")
    );

    let out = Command::new(K0_CHECK).args(["--print-statement", "nat::Nat::no_such"]).arg(&file).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("has no declaration named `nat::Nat::no_such`"));
}

#[test]
fn the_depth_limit_is_the_same_everywhere() {
    let lean = lean_bin();
    let dir = scratch("depth");
    let at = dir.join("at_limit.k0");
    let over = dir.join("over_limit.k0");
    fs::write(&at, succ_tower(MAX_WIRE_DEPTH)).unwrap();
    fs::write(&over, succ_tower(MAX_WIRE_DEPTH + 1)).unwrap();
    let mut bins = vec![K0_CHECK.to_string()];
    bins.extend(lean);
    for bin in &bins {
        let got = run(bin, &[], &at);
        assert_eq!((got.exit, got.verdicts.as_slice()), (0, &["verified".to_string()][..]), "{bin}");
        assert_eq!(run(bin, &[], &over).exit, 2, "{bin}");
    }
}

/// How many fields follow each node tag, grouped: a tag is swapped only for
/// another of its group, so the mutant stays well formed.
const TAG_GROUPS: &[&[&str]] = &[
    &["nat", "zero"],
    &[
        "var", "const", "sort", "fst", "snd", "unit", "triv", "empty", "nat_lit", "succ",
        "sempty", "squash", "unsquash_empty",
    ],
    &[
        "pi", "lam", "app", "sigma", "elim_empty", "sum", "refl", "srefl", "elim_sempty",
        "mk_squash", "w",
    ],
    &["inl", "inr", "id", "j", "seq", "elim_squash", "elim_w", "wf", "elim_wf"],
    &["pair", "case", "elim_nat", "sup"],
    &["supf"],
];

/// Every one-token mutant of a certificate, as `(what changed, new text)`.
fn mutants(text: &str) -> Vec<(String, String)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut emit = |what: String, new_lines: Vec<String>| {
        out.push((what, new_lines.join("\n") + "\n"));
    };
    let with_line = |i: usize, new: Option<String>| -> Vec<String> {
        let mut v: Vec<String> = Vec::with_capacity(lines.len());
        for (j, l) in lines.iter().enumerate() {
            if j == i {
                if let Some(n) = &new {
                    v.push(n.clone());
                }
            } else {
                v.push(l.to_string());
            }
        }
        v
    };
    for (i, line) in lines.iter().enumerate().skip(1) {
        let toks: Vec<&str> = line.split(' ').collect();
        let ln = i + 1;
        let retok = |k: usize, new: String| -> String {
            let mut t: Vec<String> = toks.iter().map(|s| s.to_string()).collect();
            t[k] = new;
            t.join(" ")
        };
        match toks[0] {
            "n" => {
                // Each number one up and one down.
                for k in 2..toks.len() {
                    let v: u64 = toks[k].parse().unwrap();
                    emit(format!("line {ln}: field {k} + 1"), with_line(i, Some(retok(k, (v + 1).to_string()))));
                    if v > 0 {
                        emit(format!("line {ln}: field {k} - 1"), with_line(i, Some(retok(k, (v - 1).to_string()))));
                    }
                }
                // The tag traded for the next three of the same shape.
                let group = TAG_GROUPS.iter().find(|g| g.contains(&toks[1])).unwrap();
                let at = group.iter().position(|t| *t == toks[1]).unwrap();
                for step in 1..=3usize.min(group.len() - 1) {
                    let other = group[(at + step) % group.len()];
                    emit(format!("line {ln}: {} -> {other}", toks[1]), with_line(i, Some(retok(1, other.to_string()))));
                }
                // The line gone, which renumbers every node after it.
                emit(format!("line {ln}: node deleted"), with_line(i, None));
            }
            "d" => {
                for k in 2..4 {
                    match toks[k].parse::<u64>() {
                        Ok(v) => {
                            emit(format!("line {ln}: field {k} + 1"), with_line(i, Some(retok(k, (v + 1).to_string()))));
                            if v > 0 {
                                emit(format!("line {ln}: field {k} - 1"), with_line(i, Some(retok(k, (v - 1).to_string()))));
                            }
                        }
                        Err(_) => assert_eq!(toks[k], "-"),
                    }
                }
                emit(format!("line {ln}: body dropped"), with_line(i, Some(retok(3, "-".to_string()))));
                emit(format!("line {ln}: declaration deleted"), with_line(i, None));
                if lines.get(i + 1).is_some_and(|next| next.starts_with("d ")) {
                    let mut v: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
                    v.swap(i, i + 1);
                    emit(format!("line {ln}: swapped with the next declaration"), v);
                }
            }
            _ => {}
        }
    }
    out
}

/// The certificates worth mutating: every one the manifest marks accepted,
/// in the canonical one-space layout the mutator splits on.
fn mutation_bases() -> Vec<(String, String)> {
    let mut bases = Vec::new();
    for row in manifest() {
        if row.want.exit != 0 || row.file == "cases/ok_layout.k0" {
            continue;
        }
        let text = fs::read_to_string(corpus().join(&row.file)).unwrap();
        let canonical: String = text
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(|l| format!("{l}\n"))
            .collect();
        bases.push((row.file, canonical));
    }
    assert!(bases.len() >= 8, "expected the exported bases and the accepted cases");
    bases
}

#[test]
fn mutants_get_one_verdict_from_every_checker() {
    let lean = lean_bin();
    let dir = scratch("mutants");

    // Rust first, in process: the serial and the parallel driver.
    let mut work: Vec<(String, String, Outcome)> = Vec::new();
    let mut driver_mismatch = Vec::new();
    let (mut malformed, mut survived, mut refused, mut inconclusive) = (0usize, 0usize, 0usize, 0usize);
    let mut survivors = String::new();
    for (file, base) in mutation_bases() {
        let (base_serial, base_parallel) = rust_outcomes(&base, MUTANT_FUEL);
        assert_eq!(base_serial.exit, 0, "{file} must verify before it is mutated");
        assert_eq!(base_serial, base_parallel, "{file}");
        for (what, text) in mutants(&base) {
            let (serial, parallel) = rust_outcomes(&text, MUTANT_FUEL);
            if serial != parallel && !serial.inconclusive() && !parallel.inconclusive() {
                driver_mismatch.push(format!(
                    "{file}, {what}: serial {} but parallel {}",
                    serial.show(),
                    parallel.show()
                ));
            }
            if serial.inconclusive() {
                inconclusive += 1;
            } else {
                match serial.exit {
                    2 => malformed += 1,
                    0 => {
                        survived += 1;
                        survivors.push_str(&format!("{file}\t{what}\n"));
                    }
                    _ => refused += 1,
                }
            }
            work.push((format!("{file}, {what}"), text, serial));
        }
    }
    let total = work.len();
    fs::write(dir.join("survivors.tsv"), &survivors).unwrap();
    eprintln!(
        "mutants: {total} in all; Rust calls {malformed} malformed, refuses {refused}, still verifies \
         {survived} (listed in {}), and runs out of fuel on {inconclusive}",
        dir.join("survivors.tsv").display()
    );
    assert!(total > 3000, "the mutator produced only {total} mutants");
    assert!(
        driver_mismatch.is_empty(),
        "Rust's serial and parallel drivers disagree on {} mutant(s):\n{}",
        driver_mismatch.len(),
        driver_mismatch.join("\n")
    );
    // A mutant that still verifies is a change no declaration depends on, or
    // one the type theory does not distinguish. Were most to survive, the
    // checker would not be looking at what it is given.
    assert!(survived * 5 < total, "{survived} of {total} mutants still verify");
    assert!(inconclusive * 50 < total, "{inconclusive} of {total} mutants ran out of fuel");

    // Then Lean on the same mutants, a few processes at a time.
    let Some(lean) = lean else { return };
    let fuel = MUTANT_FUEL.to_string();
    let threads = 4;
    let chunk = total.div_ceil(threads);
    let mismatches: Vec<String> = std::thread::scope(|scope| {
        let handles: Vec<_> = work
            .chunks(chunk)
            .enumerate()
            .map(|(t, items)| {
                let (lean, fuel, dir) = (&lean, &fuel, &dir);
                scope.spawn(move || {
                    let mut bad = Vec::new();
                    let file = dir.join(format!("mutant-{t}.k0"));
                    for (n, (what, text, rust)) in items.iter().enumerate() {
                        fs::write(&file, text).unwrap();
                        let got = run(lean, &["--fuel", fuel], &file);
                        if got.inconclusive() || rust.inconclusive() {
                            continue;
                        }
                        if got != *rust {
                            let keep = dir.join(format!("disagreement-{t}-{n}.k0"));
                            fs::write(&keep, text).unwrap();
                            bad.push(format!(
                                "{what}: k0_check {} but k0_lean {} ({})",
                                rust.show(),
                                got.show(),
                                keep.display()
                            ));
                        }
                    }
                    bad
                })
            })
            .collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(
        mismatches.is_empty(),
        "k0_check and k0_lean disagree on {} of {total} mutants:\n{}",
        mismatches.len(),
        mismatches.iter().take(40).cloned().collect::<Vec<_>>().join("\n")
    );
    eprintln!("mutants: k0_lean agrees with k0_check on all {total}");
}
