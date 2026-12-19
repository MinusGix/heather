//! `heather compile-owned`: `owned fn` kernels (examples/owned-native/kernels.hthr)
//! placed, planned and lowered by the bytes level, their certificates
//! kernel-checked, and the code run natively: as static ELFs entered
//! through the certified start code (their answers the exit status), as
//! ELFs whose `--report` harness writes the buffers they wrote, and as `.s`
//! files a C program links and calls with its own buffers against C
//! references (docs/native/owned-native-cli.md). The I/O filters
//! (examples/owned-native/filters.hthr) read real standard input and write
//! real standard output; one of them allocates its own buffer out of the
//! arena its ELF reserves (examples/owned-native/fresh.hthr). One routine
//! matches every checked regular expression's table
//! (lib/std/text/regex/native.hthr, examples/owned-native/matchers.hthr);
//! a self-contained matcher carries its own table in its code.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const KERNELS: &str = "examples/owned-native/kernels.hthr";
const FILTERS: &str = "examples/owned-native/filters.hthr";
const NESTED: &str = "examples/owned-native/nested.hthr";
const ARITH: &str = "examples/owned-native/arith.hthr";
const BITCOUNT: &str = "examples/owned-native/bitcount.hthr";
const SHIFTS: &str = "examples/owned-native/shifts.hthr";
const SWAR_TABLE: &str = "examples/owned-native/swar_table.hthr";
const RECORDS: &str = "examples/owned-native/records.hthr";
const FRESH: &str = "examples/owned-native/fresh.hthr";
const ERASED: &str = "examples/owned-native/erased.hthr";
const REGEX_NATIVE: &str = "lib/std/text/regex/native.hthr";
const MATCHERS: &str = "examples/owned-native/matchers.hthr";
const REGEX_MATCHER: &str = "lib/std/text/regex/matcher.hthr";

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/native-owned-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compile_owned(function: &str, args: &[&str]) -> Output { compile_owned_in(KERNELS, function, args) }

fn compile_owned_in(file: &str, function: &str, args: &[&str]) -> Output {
    let _slot = heather_cli::showcase::bounded_compile_slot();
    Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["compile-owned", file, function]).args(args)
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"])
        .output().unwrap()
}

fn compiled(function: &str, args: &[&str]) -> String { compiled_in(KERNELS, function, args) }

/// `function` of `file` compiled; every one certifies (its certificate
/// staged a routine at a time, so no one theorem grows with the program).
fn compiled_in(file: &str, function: &str, args: &[&str]) -> String {
    let out = compile_owned_in(file, function, args);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{function} {args:?} ({}):\n{stdout}\n{}", out.status, String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("certificate: ") && stdout.contains("kernel-checked"), "{function}: {stdout}");
    stdout
}

/// An ELF's run: its exit status (`None` where a signal ended it) and stdout.
fn run(binary: &Path) -> (Option<i32>, Vec<u8>) {
    let out = Command::new(binary).output().unwrap();
    (out.status.code(), out.stdout)
}

/// An ELF run with `input` piped to its standard input (fed from another
/// thread, as a filter writes while it reads) and its standard output to
/// `stdout` (piped back where `None`): its exit status and what it wrote.
fn run_piped(binary: &Path, input: &[u8], stdout: Option<std::fs::File>) -> (Option<i32>, Vec<u8>) {
    use std::io::Write;
    use std::process::Stdio;
    let out = match stdout { Some(f) => Stdio::from(f), None => Stdio::piped() };
    let mut child = Command::new(binary).stdin(Stdio::piped()).stdout(out).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    let feeder = std::thread::spawn(move || { let _ = stdin.write_all(&input); });
    let done = child.wait_with_output().unwrap();
    feeder.join().unwrap();
    (done.status.code(), done.stdout)
}

/// Bytes with every value, tabs and newlines among them (a xorshift).
fn noise(len: usize) -> Vec<u8> {
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    (0..len).map(|_| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 24) as u8 }).collect()
}

fn le_words(bytes: &[u8], width: usize) -> Vec<u64> {
    bytes.chunks(width).map(|c| c.iter().rev().fold(0, |acc, &b| acc << 8 | b as u64)).collect()
}

// Even a single routine can exhaust conversion fuel if placement and
// replay share one declaration. Both schemas must justify the same input.
#[test]
fn owned_large_routine_shares_replay_between_schemas() {
    let dir = scratch("replay");
    let file = dir.join("long_input.hthr");
    let source = format!("import bool;\nimport nat;\nimport bitvec;\nimport owned;\n\n\
        owned fn advance(x: u64) → u64 {{\n    let mut total: u64 = x;\n{}    total\n}}\n",
        "    total += 1;\n".repeat(50));
    std::fs::write(&file, source).unwrap();
    let elf = dir.join("advance");
    compiled_in(file.to_str().unwrap(), "advance", &["--arg", "7", "--elf", elf.to_str().unwrap()]);
    assert_eq!(run(&elf).0, Some(57));
    let certificate = std::fs::read_to_string(dir.join("advance_certificate.hthr")).unwrap();
    assert_eq!(certificate.matches("place_replay_one_of(").count(), 2);
    assert_eq!(certificate.matches("long_input_advance_replay_0()").count(), 3);
    std::fs::remove_dir_all(dir).unwrap();
}

// The scheduler must compose both updates under one replay proof. In
// the second probe, delaying the independent sum needs Saving(3).
#[test]
fn owned_word_windows_compose_and_release_registers() {
    let dir = scratch("word-windows");
    let file = "examples/owned-native/word_scheduling.hthr";
    let probe = |name: &str, args: &[&str], answer: u64| {
        let elf = dir.join(name);
        let mut flags = vec!["--elf", elf.to_str().unwrap(), "--report", "--run", "--explain-optimizer"];
        for arg in args { flags.extend(["--arg", arg]); }
        let stdout = compiled_in(file, name, &flags);
        assert!(stdout.contains(&format!("ran: answer [{answer}]")), "{stdout}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert_eq!(cert.matches("owned_plans::replay_words(").count(), 1, "{name}");
        (cert, stdout)
    };
    let (twice, report) = probe("step_twice", &["42", "123456", "8"], 493986);
    for name in ["bytes_level_polarity::mask_polarity", "by xor_or_mask", "by masked_add_carries"] {
        assert_eq!(report.matches(name).count(), 2, "{report}");
    }
    for slot in [46, 47] {
        assert_eq!(twice.matches(&format!("Edit::Rule({slot},")).count(), 2, "rule {slot}");
    }
    let (pressure, report) = probe("pressure_mask", &["42", "123456", "8", "10", "17"], 247007);
    assert!(report.contains("skipped 1  estimated peak live words: late 6, early 5  chose early"), "{report}");
    assert!(!pressure.contains("Saving("), "expected the mask to fit in caller-saved registers");
    std::fs::remove_dir_all(dir).unwrap();
}

// A concrete patch would clobber the inverse used in the return
// value. Only the detailed report should describe that failed attempt.
#[test]
fn owned_optimizer_explains_rejections_without_changing_output() {
    let dir = scratch("optimizer");
    let file = dir.join("scratch_test.hthr");
    std::fs::write(&file, r#"import bool;
import nat;
import bitvec;
import owned;
owned fn scratch_read(t, y, v: u64) → u64 {
    let inverse = t.complement();
    let ph = ((y | inverse) << 1) | 1;
    let result = (v | ph).complement();
    result.bxor(ph & v).bxor(inverse)
}
"#).unwrap();
    let asm = dir.join("scratch_read.s");
    let cert = dir.join("scratch_read_certificate.hthr");
    let compile = |flags: &[&str]| {
        let mut args = vec!["--asm", asm.to_str().unwrap()];
        args.extend_from_slice(flags);
        compiled_in(file.to_str().unwrap(), "scratch_read", &args)
    };
    let plain = compile(&[]);
    assert!(!plain.contains("optimizer for"), "{plain}");
    let original = (std::fs::read(&asm).unwrap(), std::fs::read(&cert).unwrap());
    let used = compile(&["--explain-optimizer"]);
    assert!(used.contains("no optimizer edits") && !used.contains("rejected:"), "{used}");
    let all = compile(&["--explain-optimizer=all"]);
    assert!(all.contains("mask_polarity  at 0  rejected: live scratch t5"), "{all}");
    assert!(!all.contains("  applied"), "{all}");
    assert_eq!(original, (std::fs::read(&asm).unwrap(), std::fs::read(&cert).unwrap()));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn owned_optimizer_explains_levenshtein() {
    let out = compiled_in("examples/owned-native/levenshtein.hthr", "distance", &["--explain-optimizer=all"]);
    assert!(out.contains("bytes_level_guards::fuse_guards  applied"), "{out}");
    assert!(out.contains("versioned on t1 == 256") && out.contains("by below_yes"), "{out}");
    assert!(out.contains("bytes_level_polarity::mask_polarity"), "{out}");
    assert!(out.contains("by masked_add_carries"), "{out}");
}

// Entered through the certified start code, each kernel exits with its
// answer's low byte; the certificate it was checked against is written
// beside it, states what the run relies on, and rechecks on its own.
#[test]
fn owned_kernels_exit_with_their_answers() {
    let dir = scratch("exit");
    let cases: [(&str, &[&str], i32); 21] = [
        ("ident_end", &["str:foo bar", "7", "0"], 3),
        // A cursor lent as `&mut u64` to a helper whose loop moves it.
        ("first_word_at", &["str:   ab", "5"], 3),
        ("first_word_at", &["str:ab", "2"], 0),
        // A count past the list's end: every read is guarded, so the sum
        // is of the elements there are (issues/owned-nth-unwrap-or-unchecked-read.md).
        ("sum_words", &["1,2", "100000"], 3),
        ("ident_end", &["str:foo", "100000", "1"], 3),
        // A return tuple's components read by its callers.
        ("field_width", &["str:ab,cde", "6", "3"], 3),
        ("field_width", &["str:ab,cde", "6", "0"], 2),
        ("field_first", &["str:ab,cde", "6", "3"], 99),
        ("ident_end", &["str:foo bar", "7", "4"], 7),
        ("ident_end", &["str:lexer", "5", "0"], 5),
        ("ident_end_brk", &["str:foo bar", "7", "4"], 7),
        ("ident_end_brk", &["str:foo_bar", "7", "0"], 3),
        ("lower_prefix", &["str:lexer!x"], 5),
        ("lower_prefix", &["str:"], 0),
        ("sum64", &["1,2,3,40"], 46),
        ("w_sum", &["10"], 45),
        ("sum_down", &["100"], (5050 % 256) as i32),
        // More words live than registers: `wide24` keeps ten in frame slots
        // under a frame opened by a four-byte immediate, and `wide32` reaches
        // slots past 16, stored and loaded by four-byte displacements
        // (issues/bytes-level-planner-limits.md).
        // Sixteen `xs[k]` reads under one `16 <= xs.len_u64()` guard: each
        // is a plain load (issues/owned-u64-indexing-auto-bounds.md).
        ("wide16", &["1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16"], 136),
        ("wide16", &["1,2,3"], 0),
        ("wide24", &["1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24"], (300 % 256) as i32),
        ("wide32", &["1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32"], (528 % 256) as i32),
    ];
    let queue = std::sync::Mutex::new((0..cases.len()).collect::<std::collections::VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(i) = queue.lock().unwrap().pop_front() else { break };
                let (function, args, status) = cases[i];
                let elf = dir.join(format!("{function}_{i}"));
                let mut flags = vec!["--elf", elf.to_str().unwrap()];
                for a in args { flags.extend(["--arg", a]); }
                let stdout = compiled(function, &flags);
                assert!(stdout.contains("certificate: ") && stdout.contains("kernel-checked"), "{stdout}");
                assert_eq!(run(&elf).0, Some(status), "{function} {args:?}");
            });
        }
    });
    let certificate = std::fs::read_to_string(dir.join("ident_end_0_certificate.hthr")).unwrap();
    for claim in ["theorem kernels_ident_end_placed(): owned_plans::placed_replayed(owned::place_program(", "theorem kernels_ident_end_lowered(): ",
        ".lower_started(kernels_ident_end_ps(), 0, kernels_ident_end_budget())", "theorem kernels_ident_end_bytes(): assemble(no_fills(), ",
        ".StartRuns(stack, spans, blocks.Lent(spans)", "lower_started_runs<M>(", "LowerProgramSpends<M>(", "lower_program_tracks<M>(",
        // The composed theorem at the same bytes, unconditional: the lawful
        // schema's specification is checked and placed by evaluation, so
        // only the machine is a hypothesis.
        "theorem kernels_ident_end_checks_spec(): spec_checks_below(spec_tys(kernels_ident_end_ds()), spec_strs(kernels_ident_end_ds()), funcs_at(kernels_ident_end_pf()), spec_quiet(kernels_ident_end_pf()), kernels_ident_end_pf().len()) = True { refl }",
        // The placed program replays at the optimizer's plan (written out)
        // to the program the code is lowered from.
        "theorem kernels_ident_end_placed_spec(): owned_plans::placed_replayed(place(spec_tys(kernels_ident_end_ds()), spec_strs(kernels_ident_end_ds()), λ _ => False, kernels_ident_end_pf()), kernels_ident_end_merge(), kernels_ident_end_plans()) = Some(kernels_ident_end_q()) { refl }",
        "theorem kernels_ident_end_end_to_end<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),",
        "EndToEnd<M>(spec_tys(kernels_ident_end_ds()), spec_prog(spec_tys(kernels_ident_end_ds()), spec_strs(kernels_ident_end_ds()), kernels_ident_end_pf(), spec_dflt(kernels_ident_end_ds()), spec_quiet(kernels_ident_end_pf())), kernels_ident_end_q(),",
        "owned_end_to_end_replayed<M>(kernels_ident_end_ds(), kernels_ident_end_pf(), kernels_ident_end_checks_spec(), kernels_ident_end_merge(), kernels_ident_end_plans(), kernels_ident_end_q(), kernels_ident_end_placed_spec(),"] {
        assert!(certificate.contains(claim), "missing {claim}:\n{certificate}");
    }
    let recheck = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["check", "-L", "lib/std", "-L", "lib", "-L", "examples/owned-native"]).arg(dir.join("ident_end_0_certificate.hthr"))
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    assert!(recheck.status.success(), "{}", String::from_utf8_lossy(&recheck.stderr));
    std::fs::remove_dir_all(dir).unwrap();
}

/// `mix4`'s reference (examples/owned-native/kernels.hthr): four state words
/// mixed with each word through twelve chained temporaries.
fn mix4(xs: &[u64]) -> u64 {
    let (mut a, mut b, mut c, mut d) = (1u64, 2u64, 3u64, 4u64);
    for &w in xs {
        let t0 = a.wrapping_add(w);
        let t1 = b ^ t0;
        let t2 = c.wrapping_add(t1);
        let t3 = d ^ t2;
        let t4 = t0.wrapping_add(t3);
        let t5 = t1 ^ t4;
        let t6 = t2.wrapping_add(t5);
        let t7 = t3 ^ t6;
        let t8 = t4.wrapping_add(t7);
        let t9 = t5 ^ t8;
        let t10 = t6.wrapping_add(t9);
        let t11 = t7 ^ t10;
        (a, b, c, d) = ((a.wrapping_add(t11) ^ t3).wrapping_add(t7), (b.wrapping_add(t10) ^ t2).wrapping_add(t6),
            (c.wrapping_add(t9) ^ t1).wrapping_add(t5), (d.wrapping_add(t8) ^ t0).wrapping_add(t4));
    }
    a ^ b ^ c ^ d
}

// The `--report` harness writes the answer words, then each buffer the
// kernel may write, as it left them: tabs made spaces, words added in
// place (wrapping at 64 bits, and at 32 for `u32` words), a span copied
// from an offset, an eight-word entry whose last two words are passed on
// the stack, a program of three functions, sums over a list that wrap at
// their width, and counts and offsets past a buffer's end, which read and
// write only what is there.
#[test]
fn owned_kernels_write_their_buffers_in_place() {
    let dir = scratch("report");
    let cases: [(&str, &[&str], usize, usize, Vec<u64>, Vec<u64>); 25] = [
        ("untab", &["str:a\tb\t\tc", "6"], 0, 1, vec![], b"a b  c".iter().map(|&b| b as u64).collect()),
        ("untab", &["str:\t\t", "1"], 0, 1, vec![], vec![32, 9]),
        ("add_into64", &["1,2,18446744073709551615", "[10, 20, 2]", "3"], 0, 8, vec![], vec![11, 22, 1]),
        ("copy_span", &["zeros:5", "1,2,3,4,5", "4", "1"], 1, 1, vec![4], vec![0, 2, 3, 4, 0]),
        ("axpy_at", &["zeros:3", "1,2,3", "10,20,30", "5", "2"], 0, 8, vec![], vec![0, 0, 45]),
        // Past the ends: an index past `dst` writes nothing, and a count past
        // `dst` (or past `src`, read as zero) adds what is there.
        ("axpy_at", &["zeros:3", "1,2,3", "10,20,30", "5", "3"], 0, 8, vec![], vec![0, 0, 0]),
        // Its loop inlined in its routine, the reads guarded: `n` past the
        // lists' end stops at it.
        ("axpy", &["zeros:3", "1,2,3", "10,20,30", "5", "3"], 0, 8, vec![], vec![15, 30, 45]),
        ("axpy", &["7,7,7", "1,2,3", "10,20,30", "5", "2"], 0, 8, vec![], vec![15, 30, 7]),
        ("axpy", &["zeros:3", "1,2,3", "10,20,30", "5", "9"], 0, 8, vec![], vec![15, 30, 45]),
        ("add_into64", &["1,2", "[10, 20, 30]", "5"], 0, 8, vec![], vec![11, 22]),
        ("add_into64", &["1,2,3", "[10]", "3"], 0, 8, vec![], vec![11, 2, 3]),
        // Two `owned fn`s called in turn, each with its loop.
        ("scale_add", &["1,2,3", "10,20,30", "3", "2"], 0, 8, vec![], vec![13, 26, 3]),
        // Narrow arithmetic wraps at its width and is zero above it.
        ("sum_words", &["4294967295,2,7", "3"], 1, 1, vec![8], vec![]),
        ("sum_words", &["100,200", "1"], 1, 1, vec![100], vec![]),
        ("sum_words", &["0xffffffff,0xffffffff,0xffffffff", "3"], 1, 1, vec![0xffff_fffd], vec![]),
        // `u32` words added in place, each wrapping at 2^32; the buffer's elements are four bytes.
        ("add_into", &["4294967295,1,7,9", "[1, 2, 3, 4]", "3"], 0, 4, vec![], vec![0, 3, 10, 9]),
        ("add_into", &["0x80000000", "0x80000000", "1"], 0, 4, vec![], vec![0]),
        ("sum64", &["18446744073709551615,2"], 1, 1, vec![1], vec![]),
        // A lexer's step answering two words, each arm leaving them in the
        // result registers (one of its arms ends in its loop's call), and
        // its driver calling it twice.
        ("scan", &["str:foo bar_9", "9", "4"], 2, 1, vec![1, 7], vec![]),
        ("scan", &["str:foo bar_9", "9", "3"], 2, 1, vec![2, 4], vec![]),
        ("scan", &["str:foo bar_9", "9", "9"], 2, 1, vec![0, 9], vec![]),
        ("second_kind", &["str:foo bar_9", "9"], 1, 1, vec![2], vec![]),
        // Twenty words live in a loop's pass: some wait in frame slots.
        ("mix4", &["5,6,7,1000000007", "4"], 1, 8, vec![mix4(&[5, 6, 7, 1_000_000_007])], vec![]),
        // A loop in another's pass, the outer reading `out` and the buffer
        // after it (issues/owned-nested-loop-pass-words.md).
        ("places", &["zeros:4", "4"], 1, 1, vec![1111], vec![48, 48, 48, 48]),
        // An `&mut u64` entry parameter, written back as an answer word.
        ("tally", &["40", "2"], 1, 1, vec![42], vec![]),
    ];
    let queue = std::sync::Mutex::new((0..cases.len()).collect::<std::collections::VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(i) = queue.lock().unwrap().pop_front() else { break };
                let (function, args, results, width, ref answer, ref buffer) = cases[i];
                let elf = dir.join(format!("{function}_{i}"));
                let mut flags = vec!["--report", "--elf", elf.to_str().unwrap()];
                for a in args { flags.extend(["--arg", a]); }
                compiled(function, &flags);
                let (status, stdout) = run(&elf);
                assert_eq!(stdout.len(), 8 * results + buffer.len() * width, "{function} {args:?}: {stdout:?}");
                let (words, written) = stdout.split_at(8 * results);
                assert_eq!(&le_words(words, 8), answer, "{function} {args:?}");
                assert_eq!(&le_words(written, width), buffer, "{function} {args:?}");
                assert_eq!(status, Some(answer.first().map_or(0, |&a| (a % 256) as i32)), "{function} {args:?}");
            });
        }
    });
    // `--run` reads the same report back by name.
    let stdout = compiled("add_into64", &["--report", "--run", "--arg", "5,6", "--arg", "1,1", "--arg", "2"]);
    assert!(stdout.contains("ran: dst = [6, 7]"), "{stdout}");
    let stdout = compiled("add_into", &["--report", "--run", "--arg", "4294967295,5", "--arg", "2,1", "--arg", "2"]);
    assert!(stdout.contains("ran: dst = [1, 6]"), "{stdout}");
    std::fs::remove_dir_all(dir).unwrap();
}

// Loops inside loops and a loop invariant (examples/owned-native/nested.hthr):
// an insertion sort whose inner loop writes the buffer its outer pass
// writes again, a lexer's two inner scanning loops writing three buffers,
// and a loop whose invariant is erased from its code; each certified and
// run.
#[test]
fn owned_nested_loops_compile_certify_and_run() {
    let stdout = compiled_in(NESTED, "sort_u64", &["--report", "--run", "--arg", "5,3,9,1,7,2", "--arg", "6"]);
    assert!(stdout.contains("ran: xs = [1, 2, 3, 5, 7, 9]"), "{stdout}");
    let stdout = compiled_in(NESTED, "lex_tokens", &["--report", "--run", "--arg", "str:ab 12+cd", "--arg", "zeros:6",
        "--arg", "zeros:6", "--arg", "zeros:6"]);
    for line in ["ran: answer [4]", "ran: kinds = [1, 2, 3, 1, 0, 0]", "ran: starts = [0, 3, 5, 6, 0, 0]", "ran: ends = [2, 5, 6, 8, 0, 0]"] {
        assert!(stdout.contains(line), "missing `{line}` in:\n{stdout}");
    }
    let stdout = compiled_in(NESTED, "count_up", &["--report", "--run", "--arg", "6"]);
    assert!(stdout.contains("ran: answer [6]"), "{stdout}");
}

// Erased proof parameters (examples/owned-native/erased.hthr,
// issues/owned-erased-proof-params.md): a bound stated as a `∥…∥`
// parameter takes no register (the signature lacks it), and the read or
// write it bounds is a plain load or store; each certified and run.
#[test]
fn owned_erased_proof_params_compile_certify_and_run() {
    let stdout = compiled_in(ERASED, "get_unchecked", &["--report", "--run", "--arg", "10,20,30", "--arg", "2"]);
    assert!(stdout.contains("signature: get_unchecked(p1: &[u64], p2: u64) -> u64"), "{stdout}");
    assert!(stdout.contains("ran: answer [30]"), "{stdout}");
    // `x` = 5 is a member (`sparse[5]` = 2, `dense[2]` = 5, below `n`); 4 is not.
    for (x, want) in [("5", "ran: answer [1]"), ("4", "ran: answer [0]")] {
        let stdout = compiled_in(ERASED, "sparse_member", &["--report", "--run", "--arg", "7,3,5", "--arg", "0,0,0,1,0,2,0,0", "--arg", "3", "--arg", x]);
        assert!(stdout.contains("signature: sparse_member(dense: &[u64], sparse: &[u64], n: u64, x: u64) -> u64"), "{stdout}");
        assert!(stdout.contains(want), "x = {x}: missing `{want}` in:\n{stdout}");
    }
    let stdout = compiled_in(ERASED, "swap_at", &["--report", "--run", "--arg", "1,2,3", "--arg", "7,8,9", "--arg", "1"]);
    for line in ["signature: swap_at(a: &mut [u64], b: &mut [u64], i: u64)", "ran: a = [1, 8, 3]", "ran: b = [7, 2, 9]"] {
        assert!(stdout.contains(line), "missing `{line}` in:\n{stdout}");
    }
}

// Tokens as records and kinds as an enum (examples/owned-native/records.hthr,
// issues/owned-packed-records-and-enums-in-buffers.md): `lex_toks` writes
// one packed `List<Tok>` (each token its kind, start and end words end to
// end) where `lex_tokens` wrote three arrays, `TokKind` a `u64` and a
// `match` on it a chain of tests; each certified with no axiom and run.
#[test]
fn owned_records_and_enums_compile_certify_and_run() {
    let stdout = compiled_in(RECORDS, "lex_toks", &["--report", "--run", "--arg", "str:ab 123+x", "--arg", "zeros:24"]);
    for line in ["ran: answer [4]", "ran: toks = [0, 0, 2, 1, 3, 6, 2, 6, 7, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]"] {
        assert!(stdout.contains(line), "missing `{line}` in:\n{stdout}");
    }
    // Two letters, three digits (ten each), one other byte, one letter.
    let toks = "0,0,2,1,3,6,2,6,7,0,7,8";
    let stdout = compiled_in(RECORDS, "score", &["--report", "--run", "--arg", toks, "--arg", "4"]);
    assert!(stdout.contains("ran: answer [133]"), "{stdout}");
    // Words emptied in place (each end moved to its start), the rest kept.
    let stdout = compiled_in(RECORDS, "empty_words", &["--report", "--run", "--arg", toks, "--arg", "4"]);
    assert!(stdout.contains("ran: toks = [0, 0, 0, 1, 3, 6, 2, 6, 7, 0, 7, 7]"), "{stdout}");
}

// Word division and remainder (examples/owned-native/arith.hthr,
// issues/owned-div-rem-and-stack-arrays.md): `/` and `%` by a divisor the
// program reads are the machine's `DIV` behind placement's guard, so a zero
// divisor answers Heather's total `udiv`/`urem` (all ones, the dividend)
// instead of faulting; each certified with no axiom and run.
#[test]
fn owned_div_rem_compile_certify_and_run() {
    let cases: [(&str, &[&str], &str); 8] = [
        ("gcd", &["1071", "462"], "ran: answer [21]"),
        // A zero divisor: Euclid's loop ends at once.
        ("gcd", &["7", "0"], "ran: answer [7]"),
        ("digit_sum", &["1234567"], "ran: answer [28]"),
        ("digit_sum", &["18446744073709551615"], "ran: answer [87]"),
        ("decimal_len", &["10000000000000000000"], "ran: answer [20]"),
        // `u32`s divided in 64-bit registers: 100 / 7 + 100 % 7, and by zero
        // `0xffffffff + 5` wrapped at 32 bits.
        ("div32", &["100", "7"], "ran: answer [16]"),
        ("div32", &["5", "0"], "ran: answer [4]"),
        // `key % 5` over six keys; by zero each key is its own bucket.
        ("buckets", &["zeros:5", "3,8,13,21,34,55", "6", "5"], "ran: counts = [1, 1, 0, 3, 1]"),
    ];
    for (function, args, want) in cases {
        let mut flags = vec!["--report", "--run"];
        for a in args { flags.extend(["--arg", a]); }
        let stdout = compiled_in(ARITH, function, &flags);
        assert!(stdout.contains(want), "{function} {args:?}: missing `{want}` in:\n{stdout}");
    }
    let stdout = compiled_in(ARITH, "buckets", &["--report", "--run", "--arg", "zeros:5", "--arg", "1,2,3", "--arg", "3", "--arg", "0"]);
    assert!(stdout.contains("ran: counts = [0, 1, 1, 1, 0]"), "{stdout}");
}

// Bit scans and counts (examples/owned-native/bitcount.hthr): `ctz`, `clz`
// and `popcount` are one TZCNT, LZCNT or POPCNT each, total at zero as
// Heather's are, and a `u16` counted in its 64-bit register answers the
// narrow word's counts; each certified with no axiom and run.
#[test]
fn owned_bit_counts_compile_certify_and_run() {
    let cases: [(&str, &[&str], &str); 8] = [
        // "ello\0lle" read little-endian: the zero is byte 4.
        ("first_zero_byte", &["0x6c6c65006f6c6c65"], "ran: answer [4]"),
        ("first_zero_byte", &["0x0101010101010101"], "ran: answer [8]"),
        ("find_byte", &["0x0a6f6c6c65480a20", "10"], "ran: answer [1]"),
        ("bit_length", &["0"], "ran: answer [0]"),
        ("bit_length", &["1000"], "ran: answer [10]"),
        ("hamming", &["255", "1"], "ran: answer [7]"),
        ("ones_total", &["255,3,0,18446744073709551615", "4"], "ran: answer [74]"),
        // Zero has 16 trailing and 16 leading zeros as a `u16`, not 64.
        ("zeros16", &["0"], "ran: answer [32]"),
    ];
    for (function, args, want) in cases {
        let mut flags = vec!["--report", "--run"];
        for a in args { flags.extend(["--arg", a]); }
        let stdout = compiled_in(BITCOUNT, function, &flags);
        assert!(stdout.contains(want), "{function} {args:?}: missing `{want}` in:\n{stdout}");
    }
}

// Shifts by a variable amount (examples/owned-native/shifts.hthr): one
// `SHL`/`SHR r, CL` and its fix-up each (elided when the shift amount is
// statically known below the word width), zero from the width up at every
// width as Heather's `shift_left`/`shift_right` are (x86 masks the count);
// each certified with no axiom and run. `set_byte` is SwissTable's control
// byte write (lib/std/data/swiss_table.hthr's `owned_set_ctrl_byte`), 43
// bytes where its guarded shift lowering was 83 and its constant-shift mux
// was 260.
#[test]
fn owned_variable_shifts_compile_certify_and_run() {
    let cases: [(&str, &[&str], &str); 7] = [
        ("set_byte", &["0x1122334455667788", "3", "0xab"], "ran: answer [1234605617879349128]"),
        ("shl_by", &["1", "63"], "ran: answer [9223372036854775808]"),
        ("shl_by", &["1", "64"], "ran: answer [0]"),
        ("shr_by", &["0x8000000000000000", "63"], "ran: answer [1]"),
        ("shl_by8", &["0xff", "7"], "ran: answer [128]"),
        ("shr_by32", &["0xffffffff", "200"], "ran: answer [0]"),
        ("field", &["0xabcd", "4", "8"], "ran: answer [188]"),
    ];
    for (function, args, want) in cases {
        let mut flags = vec!["--report", "--run"];
        for a in args { flags.extend(["--arg", a]); }
        let stdout = compiled_in(SHIFTS, function, &flags);
        assert!(stdout.contains(want), "{function} {args:?}: missing `{want}` in:\n{stdout}");
    }
    let stdout = compiled_in(SHIFTS, "set_byte", &["--report", "--run", "--arg", "0", "--arg", "0", "--arg", "0"]);
    assert!(stdout.contains("planned and lowered: 43 bytes of code"), "{stdout}");
}

// SwissTable shapes (examples/owned-native/swar_table.hthr,
// issues/owned-nested-loop-and-callee-fuel.md): a probe whose SWAR match
// scan is a `while` loop directly inside the probe's, and an insert that
// lends two buffers `&mut` and calls two looping `owned fn`s, each
// certified and run.
#[test]
fn owned_swar_table_nested_loop_and_two_mut_caller() {
    let stdout = compiled_in(SWAR_TABLE, "find_key", &["--report", "--run", "--arg", "0x80806d8080808080", "--arg", "0,0,0,0,0,3,0,0", "--arg", "3"]);
    assert!(stdout.contains("ran: answer [5]"), "{stdout}");
    let stdout = compiled_in(SWAR_TABLE, "find_key", &["--report", "--run", "--arg", "0x80806d8080808080", "--arg", "0,0,0,0,0,3,0,0", "--arg", "4"]);
    assert!(stdout.contains("ran: answer [8]"), "{stdout}");
    let stdout = compiled_in(SWAR_TABLE, "insert_key", &["--report", "--run", "--arg", "0x8080808080808080", "--arg", "zeros:8", "--arg", "3"]);
    // Key 3's tag 0x6d in lane 0, the key in slot 0.
    assert!(stdout.contains("ran: answer [1]") && stdout.contains("ran: ctrl = [9259542123273814125]")
        && stdout.contains("ran: keys = [3, 0, 0, 0, 0, 0, 0, 0]"), "{stdout}");
}

// A recursion's guarded calls stop at the floor: with too little stack
// for its depth the process exits with the reserved status (an exit, not
// a fault), and with enough it answers.
#[test]
fn owned_kernels_stop_spent_when_the_stack_runs_out() {
    let dir = scratch("spent");
    let short = dir.join("short");
    compiled("sum_down", &["--stack", "65536", "--arg", "1000000", "--elf", short.to_str().unwrap()]);
    assert_eq!(run(&short).0, Some(139));
    let deep = dir.join("deep");
    compiled("sum_down", &["--report", "--arg", "10000", "--elf", deep.to_str().unwrap()]);
    let (status, stdout) = run(&deep);
    assert_eq!(le_words(&stdout, 8), [50_005_000], "status {status:?}");
    std::fs::remove_dir_all(dir).unwrap();
}

// The public call takes only x. The pin accounts for the unknown
// previous contents of the private slot, its initialization and result.
#[test]
fn owned_private_stack_word_has_a_public_source_proof() {
    let dir = scratch("private");
    let assembly = dir.join("private_word.s");
    let file = "lib/_tests/lang/ownership/owned_pin_array_tests.hthr";
    let out = compiled_in(file, "private_word", &["--asm", assembly.to_str().unwrap()]);
    assert!(out.contains("source: public System V entry"), "{out}");
    let asm = std::fs::read_to_string(&assembly).unwrap();
    for claim in ["uint64_t private_word(uint64_t x);", "stack-array System V entry bytes are certified", "the shim's 32 "] {
        assert!(asm.contains(claim), "{asm}");
    }
    let cert = std::fs::read_to_string(dir.join("private_word_certificate.hthr")).unwrap();
    for claim in ["SysvArraysEntry<M>(", "PinnedArraysEntry<M>(", "private_word_source_sysv_entry<M>", "[], 1, [Scratch(8, 1)], ["] {
        assert!(cert.contains(claim), "missing {claim}");
    }
    let driver = dir.join("private.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
uint64_t private_word(uint64_t);
int main(void) {
    uint64_t x = 0;
    for (unsigned i = 0; i < 10000; ++i) {
        if (private_word(x) != x || private_word(~x) != ~x) return 1;
        x = x * UINT64_C(6364136223846793005) + 1;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("private");
    let linked = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&driver).arg(&assembly).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary).0, Some(0));
    std::fs::remove_dir_all(dir).unwrap();
}

// A halfword load must zero-extend. A store must leave the adjacent
// halfwords and the caller's two surrounding canaries untouched.
#[test]
fn owned_halfword_arrays_from_c() {
    let dir = scratch("halfword");
    let file = "lib/_tests/lang/ownership/owned_halfword_tests.hthr";
    let mut link = Command::new("cc");
    for name in ["half_table", "half_replace", "half_guarded"] {
        let assembly = dir.join(format!("{name}.s"));
        compiled_in(file, name, &["--asm", assembly.to_str().unwrap()]);
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains(&format!("{name}_sysv_entry<M>(")), "{name}");
        if name != "half_guarded" {
            assert!(cert.contains(&format!("{name}_source_sysv_entry<M>(")), "{name}");
            assert!(std::fs::read_to_string(&assembly).unwrap().contains("# precondition: closed "), "{name}");
        }
        if name == "half_table" {
            assert!(cert.contains("SysvArraysEntry<M>(") && cert.contains("[Scratch(2, 65)]"));
            let checked = std::fs::read_to_string(&assembly).unwrap();
            assert!(checked.contains("the shim's 160 "));
            // A previous certificate voucher must never authorize a
            // --no-certify build, even for identical program and entry bytes.
            let path = dir.join("unchecked.s");
            let out = compile_owned_in(file, name, &["--asm", path.to_str().unwrap(), "--no-certify"]);
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            assert!(!dir.join("unchecked_certificate.hthr").exists());
            let unchecked = std::fs::read_to_string(&path).unwrap();
            assert!(unchecked.contains("NOT certified (--no-certify)"));
            assert!(unchecked.contains("# precondition: unchecked") && !unchecked.contains("# source:"));
            assert_eq!(checked.lines().skip_while(|l| l.starts_with('#')).collect::<Vec<_>>(),
                       unchecked.lines().skip_while(|l| l.starts_with('#')).collect::<Vec<_>>());
            assert!(heather_cli::linked::owned_rs("m.hthr\thalf_table\n", "", &|_| Ok(unchecked.clone())).is_err());
        }
        link.arg(assembly);
    }
    let driver = dir.join("halfword.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <string.h>
typedef uint64_t W;
// Use full-width words to control the high bits of each u16 input.
W half_table(W);
W half_replace(uint16_t *, W, W, W);
W half_guarded(uint16_t *, W, W, W);
int main(void) {
    const W high = UINT64_C(0xfeedc0dedead0000);
    for (W x = 0; x < 65536; ++x) {
        if (half_table(high | x) != x + 1) return 1;
    }
    uint16_t a[67], guarded[67], want[67];
    for (W n = 0; n <= 65; ++n) {
        for (W j = 0; j <= n + 2; ++j) {
            W i = j == n + 2 ? UINT64_MAX : j;
            for (W k = 0; k < 67; ++k) a[k] = (uint16_t)(0x8000 + 499*k + 37*n);
            memcpy(want, a, sizeof a);
            memcpy(guarded, a, sizeof a);
            W x = high | (uint16_t)(0x9e37 * (j + 1) + n);
            W old = i < n ? a[1+i] : 0;
            if (i < n) want[1+i] = (uint16_t)x;
            if (half_replace(a+1,n,i,x) != old) return 2;
            if (memcmp(a, want, sizeof a) != 0) return 3;
            if (half_guarded(guarded+1,n,i,x) != old) return 4;
            if (memcmp(guarded, want, sizeof guarded) != 0) return 5;
        }
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("halfword");
    let linked = link.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]).arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    std::fs::remove_dir_all(dir).unwrap();
}

// The hidden pairs occupy registers after a public slice or all six
// registers. Exercise distinct widths and a displacement above 127.
#[test]
fn owned_stack_arrays_keep_scratch_independent() {
    let dir = scratch("arrays");
    let file = "lib/_tests/lang/ownership/owned_scratch_tests.hthr";
    let mut link = Command::new("cc");
    for (name, layout, room) in [
        ("two_arrays", "[], 2, [Scratch(1, 16), Scratch(4, 4)]", 48),
        ("three_arrays", "[], 0, [Scratch(1, 1), Scratch(4, 64), Scratch(8, 2)]", 304),
        ("rounded_over", "[], 0, [Scratch(1, 1), Scratch(4, 1023)]", 4128),
    ] {
        let assembly = dir.join(format!("{name}.s"));
        compiled_in(file, name, &["--asm", assembly.to_str().unwrap()]);
        let asm = std::fs::read_to_string(&assembly).unwrap();
        assert!(asm.contains("stack-array System V entry bytes are certified") && asm.contains(&format!("the shim's {room} ")), "{asm}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains("SysvArraysEntry<M>(") && cert.contains(layout), "{name}");
        link.arg(assembly);
    }
    let driver = dir.join("arrays.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <string.h>
uint64_t two_arrays(const uint8_t *, uint64_t);
uint64_t three_arrays(void);
uint64_t rounded_over(void);
int main(void) {
    if (rounded_over() != 40) return 3;
    uint8_t buf[50], saved[50];
    for (unsigned k = 0; k < 256; ++k) {
        for (unsigned i = 0; i < sizeof buf; ++i) buf[i] = (k + 37 * i) & 255;
        memcpy(saved, buf, sizeof buf);
        for (unsigned n = 0; n <= sizeof buf; ++n) {
            uint64_t want = 40 + (n ? saved[0] : 1) + (n >= 16 ? saved[15] : 1);
            if (two_arrays(buf, n) != want || memcmp(buf, saved, sizeof buf) != 0) return 1;
            if (three_arrays() != 42) return 2;
        }
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("arrays");
    let linked = link.args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary).0, Some(0));
    std::fs::remove_dir_all(dir).unwrap();
}

// A public stack word, a split hidden pair and two entirely spilled
// pairs. Feed deliberately dirty upper bits to the narrow inputs.
#[test]
fn owned_stack_arrays_share_the_private_argument_area() {
    let dir = scratch("stack-arrays");
    let mut link = Command::new("cc");
    for (file, name, layout, room) in [
        ("owned_pin_array_stack_tests", "stack_word", "[], [8], 7, [Scratch(8, 1)]", 64),
        ("owned_scratch_tests", "split_pair", "[], [], 5, [Scratch(8, 2)]", 48),
        ("owned_scratch_tests", "stacked_arrays", "[SysvNarrow(0, 1)], [1, 2, 4], 9, [Scratch(4, 33), Scratch(1, 2)]", 240),
    ] {
        let assembly = dir.join(format!("{name}.s"));
        let file = format!("lib/_tests/lang/ownership/{file}.hthr");
        let out = compiled_in(&file, name, &["--asm", assembly.to_str().unwrap()]);
        let asm = std::fs::read_to_string(&assembly).unwrap();
        assert!(asm.contains("stack-array System V entry bytes are certified") && asm.contains(&format!("the shim's {room} ")), "{asm}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains("SysvArrayStackEntry<M>(") && cert.contains(layout), "{name}");
        if name == "stack_word" {
            assert!(out.contains("source: public System V entry") && cert.contains("PinnedArrayStackEntry<M>("), "{out}");
        }
        link.arg(assembly);
    }
    let driver = dir.join("stack-arrays.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
uint64_t stack_word(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t split_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t stacked_arrays(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
    uint64_t x = 0;
    for (unsigned i = 0; i < 4096; ++i) {
        uint64_t a = ~x, g = ~x + i, h = x >> 7;
        if (stack_word(1, 2, 3, 4, 5, 6, x) != x + 21) return 1;
        if (split_pair(1, 2, 3, 4, x) != x + 10) return 2;
        uint64_t want = UINT64_C(23) + (uint8_t)a + (uint8_t)g + (uint16_t)h + (uint32_t)x;
        if (stacked_arrays(a, 2, 3, 4, 5, 6, g, h, x) != want) return 3;
        x = x * UINT64_C(6364136223846793005) + 1;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("stack-arrays");
    let linked = link.args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary).0, Some(0));
    std::fs::remove_dir_all(dir).unwrap();
}

// Both guarded calls must restore the caller's frame pointer and run
// the depth check below the private arguments and mutable array.
#[test]
fn owned_guarded_stack_arrays_from_c() {
    let dir = scratch("guarded-arrays");
    let file = "lib/_tests/lang/ownership/owned_scratch_tests.hthr";
    let mut link = Command::new("cc");
    for (name, layout, room) in [
        ("guarded_array", "[], [], 1, [Scratch(8, 1)], 4096", 48),
        ("guarded_stack_array", "[], [1], 7, [Scratch(1, 17)], 4096", 96),
    ] {
        let assembly = dir.join(format!("{name}.s"));
        compiled_in(file, name, &["--stack", "4096", "--asm", assembly.to_str().unwrap()]);
        let asm = std::fs::read_to_string(&assembly).unwrap();
        assert!(asm.contains("guarded stack-array System V entry bytes are certified") && asm.contains(&format!("the shim's {room} ")), "{asm}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains("SysvGuardArrayEntry<M>(") && cert.contains(layout), "{name}");
        link.arg(assembly);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
typedef uint64_t W;
W guarded_array(W);
W guarded_stack_array(W, W, W, W, W, W, W);
int main(int argc, char **argv) {
    if (argc > 1) return argv[1][0] == 'a' ? guarded_array(10000) : guarded_stack_array(1,2,3,4,5,10000,7);
    for (W i = 0; i < 4096; ++i) {
        W n = i % 15, x = ~i;
        if (guarded_array(n) != 2*n) return 1;
        if (guarded_stack_array(i,2,3,4,5,n,x) != i + 14 + n + (uint8_t)x) return 2;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = link.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]).arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    for kind in ["array", "stack"] {
        assert_eq!(Command::new(&binary).arg(kind).output().unwrap().status.code(), Some(139));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

// Exercise both forms of the hidden destination. The sixth word in
// guarded_array_pack is narrow and starts past a 144-byte carve.
#[test]
fn owned_indirect_stack_arrays_from_c() {
    let dir = scratch("indirect-arrays");
    let mut link = Command::new("cc");
    for (file, name, claim, layout, room) in [
        ("owned_pin_array_wide_tests", "private_triple", "PinnedArrayWideEntry", "[], [], 1, [Scratch(8, 1)], 3, 4096", 48),
        ("owned_stack_tuple_tests", "scratch_window", "PinnedArrayViewEntry",
            "[], [], 4, [Scratch(8, 1)], [False, False, False, True, False], 4096", 48),
        ("owned_scratch_tests", "guarded_array_pack", "SysvArrayWideEntry", "[SysvNarrow(5, 1)], [2], 7, [Scratch(8, 17)], 5, 4096", 208),
    ] {
        let assembly = dir.join(format!("{name}.s"));
        let file = format!("lib/_tests/lang/ownership/{file}.hthr");
        let out = compiled_in(&file, name, &["--stack", "4096", "--asm", assembly.to_str().unwrap()]);
        let asm = std::fs::read_to_string(&assembly).unwrap();
        assert!(asm.contains("stack-array hidden-result System V entry bytes are certified") && asm.contains(&format!("the shim's {room} ")), "{asm}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains(&format!("{claim}<M>(")) && cert.contains(layout), "{name}");
        if claim.starts_with("Pinned") { assert!(out.contains("source: public System V entry"), "{out}"); }
        if name == "scratch_window" {
            assert!(cert.contains("scratch_window_source_pres("));
            assert!(asm.contains("# precondition: open for arbitrary calls."), "{asm}");
        }
        link.arg(assembly);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
typedef uint64_t W;
struct triple { W a, b, c; };
struct triple private_triple(W);
struct part { W lo, hi, size, addr, len; };
struct part scratch_window(const uint8_t *, W, W, W);
struct pack { W a, b, c, d, e; };
// Spell out the hidden pointer to check RAX and the adjacent canaries.
struct pack *guarded_array_pack(struct pack *, W, W, W, W, W, W, W);
int main(int argc, char **argv) {
    (void)argv;
    struct { W before; struct pack p; W after; } out;
    if (argc > 1) { guarded_array_pack(&out.p,1,2,3,4,10000,6,7); return 7; }
    W x = 0;
    for (W i = 0; i < 4096; ++i) {
        x = x * UINT64_C(6364136223846793005) + 1;
        struct triple t = private_triple(x);
        if (t.a != x || t.b != 1 || t.c != 2) return 1;
        W n = i % 13, f = ~x, g = x >> 11;
        out.before = x; out.after = ~x;
        struct pack *r = guarded_array_pack(&out.p,x,2,3,i,n,f,g);
        if (r != &out.p || out.before != x || out.after != ~x) return 2;
        if (r->a != x+2 || r->b != 3+n || r->c != i || r->d != (uint8_t)f || r->e != (uint16_t)g) return 3;
    }
    const uint8_t xs[39] = {9,42,67,1};
    for (W lo = 0; lo <= sizeof xs; ++lo) {
        for (W hi = lo; hi <= sizeof xs; ++hi) {
            struct part r = scratch_window(xs, sizeof xs, lo, hi);
            if (r.lo != lo || r.hi != hi || r.size != hi-lo || r.len != hi-lo || r.addr != (uintptr_t)(xs+lo)) return 4;
        }
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = link.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]).arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    assert_eq!(Command::new(&binary).arg("spent").output().unwrap().status.code(), Some(139));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn owned_rejects_an_unrelated_source_precondition() {
    let dir = scratch("bad-pres");
    let source = dir.join("bad_pres.hthr");
    let assembly = dir.join("fetch.s");
    std::fs::write(&source, r#"import bitvec;
import list;
import nat;
import option;
import logic;
import owned;
import owned_pin;
owned fn fetch(xs: List<u64>, i, d: u64) → u64 { xs.nth(i.toNat()).unwrap_or(d) }
generate pin_read("fetch");
theorem fetch::pin_pres(t: fetch::PinInput): True { trivial }
"#).unwrap();
    let out = compile_owned_in(source.to_str().unwrap(), "fetch", &["--asm", assembly.to_str().unwrap()]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("the kernel refused the certificate")
        && err.contains("spec_pres(") && err.contains("fetch::pin_pres(a)"), "{err}");
    assert!(!assembly.exists());
    std::fs::remove_dir_all(dir).unwrap();
}

// A record has just one address. Check the final slot of an indirect
// return without treating a neighboring scalar as a slice length.
#[test]
fn owned_record_returns_a_borrowed_address_through_c() {
    let dir = scratch("record-answer");
    let asm = dir.join("get_both.s");
    let file = "lib/_tests/lang/ownership/owned_record_view_tests.hthr";
    compiled_in(file, "get_both", &["--asm", asm.to_str().unwrap()]);
    let text = std::fs::read_to_string(&asm).unwrap();
    assert!(text.contains("hidden-result System V entry bytes are certified"));
    let cert = std::fs::read_to_string(dir.join("get_both_certificate.hthr")).unwrap();
    assert!(cert.contains("theorem owned_record_view_tests_get_both_sysv_entry<M>("));
    assert!(cert.contains("SysvViewEntry<M>(") && cert.contains("2, [False, False, True], [], []"));
    assert!(cert.contains("theorem owned_record_view_tests_get_both_source_sysv_entry<M>("));
    assert!(cert.contains("PinnedViewEntry<M>("));
    assert!(text.contains("# source: public System V entry") && text.contains("# precondition: closed"));
    let driver = dir.join("get_both.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
struct answer { uint64_t a, b, ref; };
struct answer get_both(const void *, uint64_t);
int main(void) {
    uint64_t records[2][2] = { { 10, 20 }, { 30, 40 } };
    for (unsigned k = 0; k < 2; ++k) {
        uint64_t tag = k ? UINT64_MAX : 0;
        struct answer r = get_both(records[k], tag);
        if (r.a != tag || r.b != tag || r.ref != (uintptr_t)records[k]) return 1;
        const uint64_t *p = (const uint64_t *)(uintptr_t)r.ref;
        if (p[0] != 10 + 20 * k || p[1] != 20 + 20 * k) return 2;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("get_both");
    let linked = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(driver).arg(asm).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary).0, Some(0));
    std::fs::remove_dir_all(dir).unwrap();
}

// A view returns its address in RSI and its length in RDI, both of
// which the public caller sees through the hidden structure pointer.
#[test]
fn owned_field_returns_a_borrowed_window_through_c() {
    let dir = scratch("field");
    let assembly = dir.join("field.s");
    compiled("field", &["--asm", assembly.to_str().unwrap()]);
    let asm = std::fs::read_to_string(&assembly).unwrap();
    assert!(asm.contains("hidden-result System V entry bytes are certified") && asm.contains("the shim's 16 "), "{asm}");
    let cert = std::fs::read_to_string(dir.join("field_certificate.hthr")).unwrap();
    assert!(cert.contains("SysvViewEntry<M>(") && cert.contains("sysv_view_entry<M>("));
    assert!(cert.contains("PinnedViewEntry<M>(") && cert.contains("kernels_field_source_sysv_entry<M>("));
    assert!(cert.contains("theorem kernels_field_source_pres(") && cert.contains("field::pin_pres(a)"));
    assert!(asm.contains("# precondition: open for arbitrary calls.") && asm.contains("kernels_field_source_pres"), "{asm}");
    // Replay the read-back and certificate voucher at exactly this source.
    compiled("field", &["--asm", assembly.to_str().unwrap()]);
    assert_eq!(std::fs::read_to_string(dir.join("field_certificate.hthr")).unwrap(), cert);
    assert!(cert.contains("4, [False, False, False, True, False], [], []"));
    let paired = dir.join("paired_windows.s");
    compiled_in("examples/owned-native/borrowed.hthr", "paired_windows", &["--asm", paired.to_str().unwrap()]);
    let pair = std::fs::read_to_string(dir.join("paired_windows_certificate.hthr")).unwrap();
    for claim in ["PinnedViewEntry<M>(", "borrowed_paired_windows_source_sysv_entry<M>(", "theorem borrowed_paired_windows_source_pres(",
        "7, [False, False, False, True, False, False, True, False, False], [], [1]", "narrow_stack([1], 6)"] {
        assert!(pair.contains(claim), "{claim}");
    }
    let driver = dir.join("field.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <string.h>
struct field_answer { uint64_t lo, hi, size, base, len; };
struct field_answer field(const uint8_t *, uint64_t, uint64_t, uint64_t);
struct pair_answer { uint64_t lo, hi, x_size, x_addr, x_len, y_size, y_addr, y_len, mark; };
// Spell out the hidden destination to verify RAX and the two adjacent
// canaries. Use all 64 bits of the narrow tag's stack slot.
struct pair_answer *paired_windows(struct pair_answer *, const uint8_t *, uint64_t,
                                   const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
    uint8_t text[39], before[39];
    for (unsigned k = 0; k < sizeof text; ++k) {
        for (unsigned i = 0; i < sizeof text; ++i)
            text[i] = (i == k || i == 3 || i == 16) ? ',' : 'a' + i % 26;
        memcpy(before, text, sizeof text);
        for (size_t n = 0; n <= sizeof text; ++n)
            for (size_t start = 0; start <= n; ++start) {
                size_t end = start;
                while (end < n && before[end] != ',') ++end;
                struct field_answer r = field(text, sizeof text, n, start);
                if (r.lo != start || r.hi != end || r.size != end - start ||
                    r.base != (uintptr_t)(text + start) || r.len != end - start) return 1;
                if (memcmp(text, before, sizeof text) != 0) return 2;
                if (r.len && memcmp((void *)(uintptr_t)r.base, before + start, r.len) != 0) return 3;
            }
    }
    uint8_t right[45], saved[45];
    for (unsigned i = 0; i < sizeof right; ++i) right[i] = 255 - 3 * i;
    memcpy(saved, right, sizeof right);
    for (size_t lo = 0; lo <= sizeof text; ++lo) {
        for (size_t hi = lo; hi <= sizeof text; ++hi) {
            uint64_t len = hi - lo;
            uint64_t tag = UINT64_C(0xfedcba9876543200) | ((lo * 89 + hi) & 255);
            struct { uint64_t before; struct pair_answer r; uint64_t after; } out;
            memset(&out, 0xa5, sizeof out);
            struct pair_answer *r = paired_windows(&out.r, text, sizeof text, right, sizeof right, lo, hi, tag);
            if (r != &out.r || out.before != UINT64_C(0xa5a5a5a5a5a5a5a5) || out.after != out.before) return 4;
            if (r->lo != lo || r->hi != hi || r->mark != (uint8_t)tag) return 5;
            if (r->x_size != len || r->x_len != len || r->x_addr != (uintptr_t)(text + lo)) return 6;
            if (r->y_size != len || r->y_len != len || r->y_addr != (uintptr_t)(right + lo)) return 7;
            if (memcmp(text, before, sizeof text) || memcmp(right, saved, sizeof right)) return 8;
        }
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("field");
    let linked = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(&driver).arg(&assembly).arg(&paired).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary).0, Some(0));
    std::fs::remove_dir_all(dir).unwrap();
}

// The `.s` files, linked into a C program and called with its own
// buffers: each kernel against a C reference over edge cases and a
// pseudo-random sweep, eight-word calls among them (one with a loop),
// `u32` buffers and answers, and a narrow word passed with garbage above
// its width.
#[test]
fn owned_kernels_link_from_c() {
    let dir = scratch("link");
    let exports = [
        ("ident_end", "uint64_t ident_end(const uint8_t *text, uint64_t text_len, uint64_t n, uint64_t start);"),
        ("untab", "void untab(uint8_t *buf, uint64_t buf_len, uint64_t n);"),
        ("add_into64", "void add_into64(uint64_t *dst, uint64_t dst_len, const uint64_t *src, uint64_t src_len, uint64_t n);"),
        ("sum_down", "uint64_t sum_down(uint64_t n);"),
        ("copy_span", "uint64_t copy_span(uint8_t *dst, uint64_t dst_len, const uint8_t *src, uint64_t src_len, uint64_t n, uint64_t i);"),
        ("axpy_at", "void axpy_at(uint64_t *dst, uint64_t dst_len, const uint64_t *xs, uint64_t xs_len, const uint64_t *ys, uint64_t ys_len, uint64_t a, uint64_t i);"),
        ("axpy", "void axpy(uint64_t *dst, uint64_t dst_len, const uint64_t *xs, uint64_t xs_len, const uint64_t *ys, uint64_t ys_len, uint64_t a, uint64_t n);"),
        ("ident_end_brk", "uint64_t ident_end_brk(const uint8_t *text, uint64_t text_len, uint64_t n, uint64_t start);"),
        ("lower_prefix", "uint64_t lower_prefix(const uint8_t *text, uint64_t text_len);"),
        ("sum64", "uint64_t sum64(const uint64_t *xs, uint64_t xs_len);"),
        ("add_into", "void add_into(uint32_t *dst, uint64_t dst_len, const uint32_t *src, uint64_t src_len, uint64_t n);"),
        ("sum_words", "uint32_t sum_words(const uint32_t *xs, uint64_t xs_len, uint64_t n);"),
        ("sum_seven", "uint64_t sum_seven(uint8_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint8_t g);"),
        ("min32", "uint32_t min32(uint32_t a, uint32_t b);"),
        ("schedule", "void schedule(uint32_t *w, uint64_t w_len, uint64_t n);"),
        ("fold_lower", "void fold_lower(uint8_t *text, uint64_t text_len, uint64_t n);"),
    ];
    let queue = std::sync::Mutex::new((0..exports.len()).collect::<std::collections::VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(i) = queue.lock().unwrap().pop_front() else { break };
                let (function, declaration) = exports[i];
                let assembly = dir.join(format!("{function}.s"));
                let stdout = compiled(function, &["--asm", assembly.to_str().unwrap()]);
                assert!(stdout.contains(declaration), "{function}: {stdout}");
                let text = std::fs::read_to_string(&assembly).unwrap();
                assert!(text.contains(&format!("# C: {declaration}")), "{text}");
                let cert = std::fs::read_to_string(dir.join(format!("{function}_certificate.hthr"))).unwrap();
                let direct = text.contains("direct System V entry bytes are certified");
                let framed = text.contains("framed System V entry bytes are certified");
                let guarded = text.contains("guarded System V entry bytes are certified");
                assert_eq!(direct || framed || guarded, cert.contains("_sysv_entry<M>"), "{text}");
                assert_eq!(framed, function == "sum_seven", "{text}");
                assert_eq!(guarded, function == "sum_down", "{text}");
                if direct {
                    assert!(cert.contains("_sysv_signature()") && cert.contains("_sysv_adapter<M>()"));
                } else if framed {
                    assert!(text.contains("the shim's 16 ") && cert.contains("SysvManyEntry<M>"), "{text}");
                    // The adapter lists register conversions by index and
                    // gives a width for every successive stack word.
                    assert!(cert.lines().any(|line| line.trim_start().starts_with("SysvManyEntry<M>(")
                        && line.contains("blocks, [SysvNarrow(0, 1)], [1], [0x40,")));
                } else if guarded {
                    assert!(text.contains("the shim's 16 ") && cert.contains("SysvGuardEntry<M>"), "{text}");
                    assert!(cert.contains("sysv_guard_entry<M>(") && cert.contains("blocks, [], [], 1048576, [0x48, 0x83,"));
                    assert!(text.contains("sum_down:\n\t.byte 0x48, 0x83, 0xc4, 0xf8"), "{text}");
                } else {
                    panic!("{function} lacks a certified public adapter");
                }
                if function == "min32" {
                    assert!(direct && text.contains("min32:\n\t.byte 0x89, 0xff, 0x89, 0xf6\n.Lmin32_program:"), "{text}");
                    assert!(cert.contains("SysvAdapter<M>([SysvNarrow(0, 4), SysvNarrow(1, 4)], [0x89, 0xff, 0x89, 0xf6])"));
                }
                if function == "axpy_at" {
                    assert!(direct && text.contains("the shim's 0 ") && !text.contains("push qword"), "{text}");
                }
            });
        }
    });
    let objects: Vec<PathBuf> = exports.iter().map(|(function, _)| dir.join(format!("{function}.s"))).collect();
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
uint64_t ident_end(const uint8_t *text, uint64_t text_len, uint64_t n, uint64_t start);
void untab(uint8_t *buf, uint64_t buf_len, uint64_t n);
void add_into64(uint64_t *dst, uint64_t dst_len, const uint64_t *src, uint64_t src_len, uint64_t n);
uint64_t sum_down(uint64_t n);
uint64_t copy_span(uint8_t *dst, uint64_t dst_len, const uint8_t *src, uint64_t src_len, uint64_t n, uint64_t i);
void axpy_at(uint64_t *dst, uint64_t dst_len, const uint64_t *xs, uint64_t xs_len, const uint64_t *ys, uint64_t ys_len, uint64_t a, uint64_t i);
void axpy(uint64_t *dst, uint64_t dst_len, const uint64_t *xs, uint64_t xs_len, const uint64_t *ys, uint64_t ys_len, uint64_t a, uint64_t n);
uint64_t ident_end_brk(const uint8_t *text, uint64_t text_len, uint64_t n, uint64_t start);
uint64_t lower_prefix(const uint8_t *text, uint64_t text_len);
uint64_t sum64(const uint64_t *xs, uint64_t xs_len);
void add_into(uint32_t *dst, uint64_t dst_len, const uint32_t *src, uint64_t src_len, uint64_t n);
uint32_t sum_words(const uint32_t *xs, uint64_t xs_len, uint64_t n);
uint32_t min32(uint32_t a, uint32_t b);
// Pass full dirty words to the assembly symbol. Check the caller's copy
// of word seven after return, reporting a write with an impossible sum.
uint64_t dirty_seven(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
__asm__(".text\n.globl dirty_seven\ndirty_seven:\n"
        "pushq 8(%rsp)\ncall sum_seven\npopq %rcx\n"
        "cmpq 8(%rsp), %rcx\nje 1f\nmovq $-1, %rax\n1: ret\n");
void schedule(uint32_t *w, uint64_t w_len, uint64_t n);
void fold_lower(uint8_t *text, uint64_t text_len, uint64_t n);

static uint64_t state = 1;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + 1; return state >> 11; }

static int is_lower(uint8_t b) { return b >= 97 && b <= 122; }

static uint32_t rotr(uint32_t x, unsigned k) { return x >> k | x << (32 - k); }

static void schedule_ref(uint32_t *w, uint64_t n) {
    for (uint64_t t = 16; t < n; ++t) {
        uint32_t s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ w[t - 2] >> 10;
        uint32_t s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ w[t - 15] >> 3;
        w[t] = s1 + w[t - 7] + s0 + w[t - 16];
    }
}

static uint64_t ident_end_ref(const uint8_t *t, uint64_t n, uint64_t i) {
    for (; i < n && is_lower(t[i]); ++i) {}
    return i;
}

static uint64_t lower_prefix_ref(const uint8_t *t, uint64_t len) {
    uint64_t k = 0;
    while (k < len && is_lower(t[k])) ++k;
    return k;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "spent")) {
        (void)sum_down(1000000);
        return 99;
    }
    uint8_t text[64], a[64], b[64];
    uint64_t w[16], v[16], z[16], ref[16];
    uint32_t p[16], q[16], pref[16], sched[64], sref[64];
    // A narrow word passed with garbage above its 32 bits, as System V allows.
    uint32_t (*min32_dirty)(uint64_t, uint64_t) = (uint32_t (*)(uint64_t, uint64_t))(void (*)(void))min32;
    for (unsigned round = 0; round < 2000; ++round) {
        uint64_t n = next() % 64, start = next() % 70;
        for (unsigned i = 0; i < 64; ++i) text[i] = next() % 4 ? 97 + next() % 26 : (uint8_t)next();
        if (ident_end(text, 64, n, start) != ident_end_ref(text, n, start)) { printf("ident_end %u\n", round); return 1; }
        if (ident_end_brk(text, 64, n, start) != ident_end_ref(text, n, start)) { printf("ident_end_brk %u\n", round); return 8; }
        if (lower_prefix(text, n) != lower_prefix_ref(text, n)) { printf("lower_prefix %u\n", round); return 9; }

        for (unsigned i = 0; i < 64; ++i) a[i] = b[i] = next() % 3 ? (uint8_t)next() : 9;
        untab(a, 64, n);
        for (unsigned i = 0; i < 64; ++i) if (a[i] != (i < n && b[i] == 9 ? 32 : b[i])) { printf("untab %u\n", round); return 2; }

        uint64_t m = next() % 17;
        for (unsigned i = 0; i < 16; ++i) { w[i] = ref[i] = next() << (next() % 20); v[i] = next() << (next() % 20); }
        add_into64(w, 16, v, 16, m);
        for (unsigned i = 0; i < 16; ++i) if (w[i] != (i < m ? ref[i] + v[i] : ref[i])) { printf("add_into64 %u\n", round); return 3; }

        uint64_t s = next() % 64, e = next() % 65;
        for (unsigned i = 0; i < 64; ++i) { a[i] = b[i] = (uint8_t)next(); text[i] = (uint8_t)next(); }
        uint64_t stopped = copy_span(a, 64, text, 64, e, s);
        if (stopped != (s < e ? e : s)) { printf("copy_span answer %u\n", round); return 4; }
        for (unsigned i = 0; i < 64; ++i) if (a[i] != (i >= s && i < e ? text[i] : b[i])) { printf("copy_span %u\n", round); return 5; }

        uint64_t k = next() % 16, scale = next();
        for (unsigned i = 0; i < 16; ++i) { w[i] = ref[i] = next(); v[i] = next(); z[i] = next(); }
        axpy_at(w, 16, v, 16, z, 16, scale, k);
        for (unsigned i = 0; i < 16; ++i) if (w[i] != (i == k ? scale * v[i] + z[i] : ref[i])) { printf("axpy_at %u\n", round); return 6; }
        for (unsigned i = 0; i < 16; ++i) { w[i] = ref[i] = next(); }
        axpy(w, 16, v, 16, z, 16, scale, k);
        for (unsigned i = 0; i < 16; ++i) if (w[i] != (i < k ? scale * v[i] + z[i] : ref[i])) { printf("axpy %u\n", round); return 18; }

        // A count past the buffers: the kernels stop at their ends.
        uint64_t over = m + next() % 1000;
        for (unsigned i = 0; i < 16; ++i) { w[i] = ref[i] = next(); v[i] = next(); }
        add_into64(w, m, v, 16, over);
        for (unsigned i = 0; i < 16; ++i) if (w[i] != (i < m ? ref[i] + v[i] : ref[i])) { printf("add_into64 past %u\n", round); return 15; }

        uint64_t total = 0;
        for (unsigned i = 0; i < m; ++i) total += w[i];
        if (sum64(w, m) != total) { printf("sum64 %u\n", round); return 10; }

        uint32_t narrow = 0;
        for (unsigned i = 0; i < 16; ++i) { p[i] = pref[i] = (uint32_t)next(); q[i] = (uint32_t)next(); }
        for (unsigned i = 0; i < m; ++i) narrow += p[i];
        if (sum_words(p, 16, m) != narrow) { printf("sum_words %u\n", round); return 11; }
        if (sum_words(p, m, over) != narrow) { printf("sum_words past %u\n", round); return 16; }
        add_into(p, 16, q, 16, m);
        for (unsigned i = 0; i < 16; ++i) if (p[i] != (i < m ? (uint32_t)(pref[i] + q[i]) : pref[i])) { printf("add_into %u\n", round); return 12; }

        uint32_t x = (uint32_t)next(), y = (uint32_t)next();
        if (min32(x, y) != (x < y ? x : y)) { printf("min32 %u\n", round); return 13; }
        if (min32_dirty(next() << 32 | x, next() << 32 | y) != (x < y ? x : y)) { printf("min32 dirty %u\n", round); return 14; }

        if (dirty_seven(UINT64_C(0xff00000000) | x, 2, 3, 4, 5, 6, UINT64_C(0xff00000000) | y)
                != (uint8_t)x + UINT64_C(20) + (uint8_t)y) { printf("sum_seven %u\n", round); return 19; }

        uint64_t words = next() % 65;
        for (unsigned i = 0; i < 64; ++i) sched[i] = sref[i] = (uint32_t)next();
        schedule(sched, 64, words);
        schedule_ref(sref, words);
        if (memcmp(sched, sref, sizeof sched)) { printf("schedule %u\n", round); return 15; }

        for (unsigned i = 0; i < 64; ++i) a[i] = b[i] = (uint8_t)next();
        fold_lower(a, 64, n);
        for (unsigned i = 0; i < 64; ++i) if (a[i] != (i < n && b[i] >= 65 && b[i] <= 90 ? b[i] | 32 : b[i])) { printf("fold_lower %u\n", round); return 16; }
    }
    // "abc"'s block: W(16) and W(17) as FIPS 180-4's example gives them.
    uint32_t abc[18] = {0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18};
    schedule(abc, 18, 18);
    if (abc[16] != 0x61626380 || abc[17] != 0x000f0000) { puts("schedule abc"); return 17; }
    for (uint64_t n = 0; n < 3000; n += 7) if (sum_down(n) != n * (n + 1) / 2) { printf("sum_down %lu\n", (unsigned long)n); return 7; }
    puts("owned kernels agree with C");
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver).args(&objects).arg("-o").arg(&binary)
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    // A deliberate exit on exhaustion is distinguishable from a fault.
    let spent = Command::new(&binary).arg("spent").output().unwrap();
    assert_eq!(spent.status.code(), Some(139), "{}", spent.status);
    std::fs::remove_dir_all(dir).unwrap();
}

// One routine for every regular expression (lib/std/text/regex/native.hthr):
// `regex_run` compiled to a `.s` file with its precondition closed, linked
// from C with the layouts of two checked tables that `heather eval --check`
// prints, the kernel having decided each printed list is the layout
// (examples/owned-native/matchers.hthr), and checked against C matchers
// written by hand on random strings over an alphabet that crosses every
// class, the empty string and a byte above 127 included. The routines that
// stop (`regex_stop`, and `regex_scan_stop` in matcher.hthr) take each
// table's stop offset, printed the same way (`Table::stop_offset`), and
// answer as `regex_run` and a handwritten longest-prefix scan do.
#[test]
fn owned_regex_run_matches_checked_tables_from_c() {
    let dir = scratch("regex");
    let assembly = dir.join("regex_run.s");
    let stdout = compiled_in(REGEX_NATIVE, "regex_run", &["--asm", assembly.to_str().unwrap()]);
    let declaration = "uint64_t regex_run(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, const uint8_t *s, uint64_t s_len);";
    assert!(stdout.contains(declaration), "{stdout}");
    let text = std::fs::read_to_string(&assembly).unwrap();
    assert!(text.contains("# precondition: closed (`regex_native_regex_run_pres_total`"), "{text}");
    let stops = [("regex_stop", REGEX_NATIVE, "regex_native"), ("regex_scan_stop", REGEX_MATCHER, "regex_matcher")].map(|(name, file, module)| {
        let assembly = dir.join(format!("{name}.s"));
        let stdout = compiled_in(file, name, &["--asm", assembly.to_str().unwrap()]);
        let declaration = format!("uint64_t {name}(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, uint64_t dead, const uint8_t *s, uint64_t s_len);");
        assert!(stdout.contains(&declaration), "{stdout}");
        let text = std::fs::read_to_string(&assembly).unwrap();
        assert!(text.contains(&format!("# precondition: closed (`{module}_{name}_pres_total`")), "{text}");
        assembly
    });
    let layout = |term: &str| -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
            .args(["eval", MATCHERS, term, "--check"]).args(heather_cli::showcase::native_image_args())
            .output().unwrap();
        let printed = String::from_utf8_lossy(&out.stdout).into_owned();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{term}: {printed}\n{said}");
        assert!(said.contains(&format!("checked `{term}`")), "{term}: {said}");
        let numbers: Vec<u64> = printed.trim().trim_start_matches('[').trim_end_matches(']').split(',')
            .map(|n| n.trim().parse().expect("a number")).collect();
        numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")
    };
    let (hex_classes, hex_words) = (layout("hex::table().classes()"), layout("hex::table().flat()"));
    let (ident_classes, ident_words) = (layout("ident::table().classes()"), layout("ident::table().flat()"));
    let (hex_dead, ident_dead) = (layout("hex::table().stop_offset()"), layout("ident::table().stop_offset()"));
    let driver = dir.join("main.c");
    std::fs::write(&driver, format!(r#"
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
uint64_t regex_run(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, const uint8_t *s, uint64_t s_len);
uint64_t regex_stop(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, uint64_t dead, const uint8_t *s, uint64_t s_len);
uint64_t regex_scan_stop(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, uint64_t dead, const uint8_t *s, uint64_t s_len);
static const uint64_t hex_dead = {hex_dead}, ident_dead = {ident_dead};
static const uint64_t hex_classes[] = {{{hex_classes}}};
static const uint64_t hex_words[] = {{{hex_words}}};
static const uint64_t ident_classes[] = {{{ident_classes}}};
static const uint64_t ident_words[] = {{{ident_words}}};
#define LEN(a) (sizeof(a) / sizeof((a)[0]))

static int is_hex(uint8_t b) {{ return (b >= '0' && b <= '9') || (b >= 'a' && b <= 'f'); }}
static int is_lower(uint8_t b) {{ return b >= 'a' && b <= 'z'; }}
static uint64_t hex_ref(const uint8_t *s, size_t n) {{
    if (n == 0) return 0;
    for (size_t i = 0; i < n; ++i) if (!is_hex(s[i])) return 0;
    return 1;
}}
static uint64_t ident_ref(const uint8_t *s, size_t n) {{
    if (n == 0 || !(is_lower(s[0]) || s[0] == '_')) return 0;
    for (size_t i = 1; i < n; ++i) if (!(is_lower(s[i]) || (s[i] >= '0' && s[i] <= '9') || s[i] == '_')) return 0;
    return 1;
}}
// The longest prefix in the language: 0 for none, `k + 1` for `k` bytes.
static uint64_t hex_scan_ref(const uint8_t *s, size_t n) {{
    size_t k = 0;
    while (k < n && is_hex(s[k])) ++k;
    return k == 0 ? 0 : k + 1;
}}
static uint64_t ident_scan_ref(const uint8_t *s, size_t n) {{
    if (n == 0 || !(is_lower(s[0]) || s[0] == '_')) return 0;
    size_t k = 1;
    while (k < n && (is_lower(s[k]) || (s[k] >= '0' && s[k] <= '9') || s[k] == '_')) ++k;
    return k + 1;
}}

static uint64_t state = 1;
static uint64_t next(void) {{ state = state * UINT64_C(6364136223846793005) + 1; return state >> 33; }}

int main(void) {{
    if (LEN(hex_classes) != 256 || LEN(ident_classes) != 256) {{ puts("a class list is not 256 long"); return 2; }}
    static const uint8_t alphabet[] = "/09:`afgz{{_A \xff";
    uint8_t buf[16];
    unsigned hex_hits = 0, ident_hits = 0;
    for (unsigned t = 0; t < 100000; ++t) {{
        size_t n = next() % 12;
        for (size_t i = 0; i < n; ++i) buf[i] = alphabet[next() % (sizeof alphabet - 1)];
        uint64_t h = regex_run(hex_classes, LEN(hex_classes), hex_words, LEN(hex_words), buf, n);
        uint64_t d = regex_run(ident_classes, LEN(ident_classes), ident_words, LEN(ident_words), buf, n);
        if (h != hex_ref(buf, n)) {{ printf("hex: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)h); return 3; }}
        if (d != ident_ref(buf, n)) {{ printf("ident: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)d); return 4; }}
        if (regex_stop(hex_classes, LEN(hex_classes), hex_words, LEN(hex_words), hex_dead, buf, n) != h
            || regex_stop(ident_classes, LEN(ident_classes), ident_words, LEN(ident_words), ident_dead, buf, n) != d) {{ printf("regex_stop: %u bytes\n", (unsigned)n); return 6; }}
        if (regex_scan_stop(hex_classes, LEN(hex_classes), hex_words, LEN(hex_words), hex_dead, buf, n) != hex_scan_ref(buf, n)
            || regex_scan_stop(ident_classes, LEN(ident_classes), ident_words, LEN(ident_words), ident_dead, buf, n) != ident_scan_ref(buf, n)) {{ printf("regex_scan_stop: %u bytes\n", (unsigned)n); return 7; }}
        hex_hits += (unsigned)h;
        ident_hits += (unsigned)d;
    }}
    // Both answers occur, so neither matcher passes by answering one way.
    if (hex_hits < 1000 || hex_hits > 99000 || ident_hits < 1000 || ident_hits > 99000) {{ printf("hits %u %u\n", hex_hits, ident_hits); return 5; }}
    printf("regex_run agrees with C: %u and %u matches\n", hex_hits, ident_hits);
    return 0;
}}
"#)).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver).arg(&assembly).args(&stops).arg("-o").arg(&binary)
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    std::fs::remove_dir_all(dir).unwrap();
}

// Self-contained matchers (`native_matcher def`, examples/owned-native/matchers.hthr):
// `hex_run` and `ident_run` carry their tables in their code, so C passes
// only the bytes; each agrees with a C matcher written by hand on random
// strings over an alphabet crossing every class, and on every single byte.
// `hex_scan` and `ident_scan` answer the longest matching prefix (0 for
// none, its length plus one otherwise) and agree with C scanners the same way.
#[test]
fn owned_native_matchers_carry_their_tables() {
    let dir = scratch("matchers");
    let mut objects = Vec::new();
    for name in ["hex_run", "ident_run", "hex_scan", "ident_scan"] {
        let assembly = dir.join(format!("{name}.s"));
        let stdout = compiled_in(MATCHERS, name, &["--asm", assembly.to_str().unwrap()]);
        let declaration = format!("uint64_t {name}(const uint8_t *p1, uint64_t p1_len);");
        assert!(stdout.contains(&declaration), "{stdout}");
        objects.push(assembly);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
uint64_t hex_run(const uint8_t *s, uint64_t s_len);
uint64_t ident_run(const uint8_t *s, uint64_t s_len);
uint64_t hex_scan(const uint8_t *s, uint64_t s_len);
uint64_t ident_scan(const uint8_t *s, uint64_t s_len);

static int is_hex(uint8_t b) { return (b >= '0' && b <= '9') || (b >= 'a' && b <= 'f'); }
static int is_lower(uint8_t b) { return b >= 'a' && b <= 'z'; }
static uint64_t hex_ref(const uint8_t *s, size_t n) {
    if (n == 0) return 0;
    for (size_t i = 0; i < n; ++i) if (!is_hex(s[i])) return 0;
    return 1;
}
static uint64_t ident_ref(const uint8_t *s, size_t n) {
    if (n == 0 || !(is_lower(s[0]) || s[0] == '_')) return 0;
    for (size_t i = 1; i < n; ++i) if (!(is_lower(s[i]) || (s[i] >= '0' && s[i] <= '9') || s[i] == '_')) return 0;
    return 1;
}
static uint64_t hex_scan_ref(const uint8_t *s, size_t n) {
    size_t m = 0;
    while (m < n && is_hex(s[m])) ++m;
    return m == 0 ? 0 : m + 1;
}
static uint64_t ident_scan_ref(const uint8_t *s, size_t n) {
    if (n == 0 || !(is_lower(s[0]) || s[0] == '_')) return 0;
    size_t m = 1;
    while (m < n && (is_lower(s[m]) || (s[m] >= '0' && s[m] <= '9') || s[m] == '_')) ++m;
    return m + 1;
}

static uint64_t state = 1;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + 1; return state >> 33; }

int main(void) {
    static const uint8_t alphabet[] = "/09:`afgz{_A \xff";
    uint8_t buf[16];
    unsigned hex_hits = 0, ident_hits = 0, partial = 0;
    for (unsigned t = 0; t < 100000; ++t) {
        size_t n = next() % 12;
        for (size_t i = 0; i < n; ++i) buf[i] = alphabet[next() % (sizeof alphabet - 1)];
        uint64_t h = hex_run(buf, n), d = ident_run(buf, n);
        if (h != hex_ref(buf, n)) { printf("hex: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)h); return 3; }
        if (d != ident_ref(buf, n)) { printf("ident: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)d); return 4; }
        uint64_t hs = hex_scan(buf, n), ds = ident_scan(buf, n);
        if (hs != hex_scan_ref(buf, n)) { printf("hex_scan: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)hs); return 7; }
        if (ds != ident_scan_ref(buf, n)) { printf("ident_scan: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)ds); return 8; }
        partial += (hs > 1 && hs < n + 1) + (ds > 1 && ds < n + 1);
        hex_hits += (unsigned)h;
        ident_hits += (unsigned)d;
    }
    for (unsigned b = 0; b < 256; ++b) {
        uint8_t c = (uint8_t)b;
        if (hex_run(&c, 1) != hex_ref(&c, 1) || ident_run(&c, 1) != ident_ref(&c, 1)) { printf("byte %u\n", b); return 6; }
        if (hex_scan(&c, 1) != hex_scan_ref(&c, 1) || ident_scan(&c, 1) != ident_scan_ref(&c, 1)) { printf("scan byte %u\n", b); return 9; }
    }
    if (hex_hits < 1000 || hex_hits > 99000 || ident_hits < 1000 || ident_hits > 99000 || partial < 1000) {
        printf("hits %u %u, partial prefixes %u\n", hex_hits, ident_hits, partial);
        return 5;
    }
    printf("matchers agree with C: %u and %u matches, %u partial prefixes\n", hex_hits, ident_hits, partial);
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver).args(&objects).arg("-o").arg(&binary)
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    std::fs::remove_dir_all(dir).unwrap();
}

// A matcher whose table is past 256 words (`native_matcher def refname`,
// 340): the words are read from a long literal, laid out as two table
// pieces, and its certificate states its bytes a prefix at a time
// (issues/native-matcher-unsupported-cons.md). `refname_run` and
// `refname_scan` agree with a C matcher written by hand.
#[test]
fn owned_native_matcher_with_a_long_table() {
    let dir = scratch("refname");
    let mut objects = Vec::new();
    for name in ["refname_run", "refname_scan"] {
        let assembly = dir.join(format!("{name}.s"));
        let stdout = compiled_in(MATCHERS, name, &["--asm", assembly.to_str().unwrap()]);
        let declaration = format!("uint64_t {name}(const uint8_t *p1, uint64_t p1_len);");
        assert!(stdout.contains(&declaration), "{stdout}");
        objects.push(assembly);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stddef.h>
uint64_t refname_run(const uint8_t *s, uint64_t s_len);
uint64_t refname_scan(const uint8_t *s, uint64_t s_len);

static int is_tail(uint8_t b) { return (b >= 'a' && b <= 'z') || (b >= '0' && b <= '9') || b == '_' || b == '/'; }
// The longest prefix matching refs/(heads|tags)/[a-z0-9_/]+, 0 for none.
static size_t longest(const uint8_t *s, size_t n) {
    size_t head;
    if (n >= 11 && memcmp(s, "refs/heads/", 11) == 0) head = 11;
    else if (n >= 10 && memcmp(s, "refs/tags/", 10) == 0) head = 10;
    else return 0;
    size_t m = head;
    while (m < n && is_tail(s[m])) ++m;
    return m > head ? m : 0;
}

static uint64_t state = 1;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + 1; return state >> 33; }

int main(void) {
    static const char *stems[] = { "refs/heads/", "refs/tags/", "refs/head/", "refs/", "refs/tagsx", "" };
    static const uint8_t alphabet[] = "az09_/-A.\xff";
    uint8_t buf[32];
    unsigned whole = 0, partial = 0;
    for (unsigned t = 0; t < 100000; ++t) {
        const char *stem = stems[next() % 6];
        size_t k = strlen(stem), n = k + next() % 8;
        memcpy(buf, stem, k);
        for (size_t i = k; i < n; ++i) buf[i] = alphabet[next() % (sizeof alphabet - 1)];
        size_t m = longest(buf, n);
        uint64_t r = refname_run(buf, n), c = refname_scan(buf, n);
        if (r != (uint64_t)(m != 0 && m == n)) { printf("run: %.*s answered %lu\n", (int)n, (const char *)buf, (unsigned long)r); return 3; }
        if (c != (m == 0 ? 0 : m + 1)) { printf("scan: %.*s answered %lu\n", (int)n, (const char *)buf, (unsigned long)c); return 4; }
        whole += (unsigned)r;
        partial += (m != 0 && m < n);
    }
    if (whole < 1000 || partial < 1000) { printf("matches %u, partial prefixes %u\n", whole, partial); return 5; }
    printf("refname agrees with C: %u matches, %u partial prefixes\n", whole, partial);
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver).args(&objects).arg("-o").arg(&binary)
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    std::fs::remove_dir_all(dir).unwrap();
}

// A UTF-8 matcher (`native_matcher def word = "[a-zé€]+"`): `word_run`
// and `word_scan` agree with a strict C decoder (overlong forms, surrogates
// and cut sequences rejected) on strings built from whole, cut and invalid
// spellings.
#[test]
fn owned_native_utf8_matcher_agrees_with_a_decoder() {
    let dir = scratch("utf8_matcher");
    let mut objects = Vec::new();
    for name in ["word_run", "word_scan"] {
        let assembly = dir.join(format!("{name}.s"));
        let stdout = compiled_in(MATCHERS, name, &["--asm", assembly.to_str().unwrap()]);
        assert!(stdout.contains(&format!("uint64_t {name}(const uint8_t *p1, uint64_t p1_len);")), "{stdout}");
        objects.push(assembly);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
#include <string.h>
uint64_t word_run(const uint8_t *s, uint64_t s_len);
uint64_t word_scan(const uint8_t *s, uint64_t s_len);

/* One scalar value off the front, strictly; its length, or 0. */
static size_t decode(const uint8_t *s, size_t n, uint32_t *out) {
    if (n == 0) return 0;
    uint8_t b = s[0];
    size_t len; uint32_t c, min;
    if (b < 0x80) { *out = b; return 1; }
    else if ((b & 0xE0) == 0xC0) { len = 2; c = b & 0x1F; min = 0x80; }
    else if ((b & 0xF0) == 0xE0) { len = 3; c = b & 0x0F; min = 0x800; }
    else if ((b & 0xF8) == 0xF0) { len = 4; c = b & 0x07; min = 0x10000; }
    else return 0;
    if (n < len) return 0;
    for (size_t i = 1; i < len; ++i) {
        if ((s[i] & 0xC0) != 0x80) return 0;
        c = (c << 6) | (s[i] & 0x3F);
    }
    if (c < min || c > 0x10FFFF || (c >= 0xD800 && c <= 0xDFFF)) return 0;
    *out = c;
    return len;
}
static int in_set(uint32_t c) { return (c >= 'a' && c <= 'z') || c == 0xE9 || c == 0x20AC; }
static size_t run_of(const uint8_t *s, size_t n) {
    size_t i = 0; uint32_t c;
    for (;;) { size_t l = decode(s + i, n - i, &c); if (l == 0 || !in_set(c)) return i; i += l; }
}
static uint64_t word_ref(const uint8_t *s, size_t n) { return n > 0 && run_of(s, n) == n; }
static uint64_t scan_ref(const uint8_t *s, size_t n) { size_t m = run_of(s, n); return m == 0 ? 0 : m + 1; }

static uint64_t state = 7;
static uint64_t next(void) { state = state * UINT64_C(6364136223846793005) + 1; return state >> 33; }

int main(void) {
    static const char *pieces[] = {
        "a", "q", "z", "\xC3\xA9", "\xE2\x82\xAC", "!", "A", "\xC3", "\xE2\x82", "\xE9",
        "\xC3\xA8", "\xED\xA0\x80", "\xC0\xA1", "\xF0\x9F\x98\x80", "\x82", "\xF4\x90\x80\x80",
    };
    const size_t npieces = sizeof pieces / sizeof pieces[0];
    uint8_t buf[64];
    unsigned hits = 0, partial = 0;
    for (unsigned t = 0; t < 100000; ++t) {
        size_t n = 0, k = next() % 7;
        for (size_t i = 0; i < k; ++i) {
            const char *p = pieces[next() % npieces];
            size_t l = strlen(p);
            memcpy(buf + n, p, l);
            n += l;
        }
        uint64_t r = word_run(buf, n), sc = word_scan(buf, n);
        if (r != word_ref(buf, n)) { printf("word_run: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)r); return 3; }
        if (sc != scan_ref(buf, n)) { printf("word_scan: %u bytes, answered %lu\n", (unsigned)n, (unsigned long)sc); return 4; }
        hits += (unsigned)r;
        partial += sc > 1 && sc < n + 1;
    }
    if (hits < 1000 || partial < 1000) { printf("hits %u, partial %u\n", hits, partial); return 5; }
    printf("utf8 matcher agrees with C: %u matches, %u partial prefixes\n", hits, partial);
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver).args(&objects).arg("-o").arg(&binary)
        .output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let out = Command::new(&binary).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    std::fs::remove_dir_all(dir).unwrap();
}

// Each refusal names its stage and its reason, and writes nothing.
#[test]
fn owned_kernels_refusals_name_their_reason() {
    let dir = scratch("refused");
    let cases: [(&str, bool, &[&str], &[&str]); 6] = [
        ("byte_at", true, &[], &["placement (`owned::place_program`) refused it", "parameter `i` is a `Nat`"]),
        ("sum_down", true, &["--stack", "16"], &["the entry needs 120 bytes of stack", "raise --stack to at least 120"]),
        ("nope", true, &[], &["`nope` is not an `owned fn` of `kernels`"]),
        ("ident_end", true, &["--arg", "7"], &["`ident_end` takes 3 arguments (ident_end(text: &[u8], n: u64, start: u64) -> u64): --arg gave 1"]),
        ("add_into64", true, &["--arg", "str:ab", "--arg", "1", "--arg", "1"], &["`dst` is a sequence of 64-bit words: `str:` gives bytes"]),
        ("untab", false, &["--arg", "str:x", "--arg", "1"], &["--arg and --report are for the ELF"]),
    ];
    let queue = std::sync::Mutex::new((0..cases.len()).collect::<std::collections::VecDeque<_>>());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(idx) = queue.lock().unwrap().pop_front() else { break };
                let (function, with_elf, extra, reasons) = cases[idx];
                let out_path = dir.join(format!("out_{idx}"));
                let mut args: Vec<&str> = Vec::new();
                if with_elf {
                    args.extend(["--elf", out_path.to_str().unwrap()]);
                }
                args.extend_from_slice(extra);
                let result = compile_owned(function, &args);
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success(), "{function} {args:?} compiled");
                for reason in reasons { assert!(stderr.contains(reason), "{function} {args:?}: missing `{reason}` in:\n{stderr}"); }
                assert!(!out_path.exists() && !dir.join(format!("out_{idx}_certificate.hthr")).exists(), "{function}: wrote an output");
            });
        }
    });
    std::fs::remove_dir_all(dir).unwrap();
}

// The I/O filters as Linux programs: real standard input piped in, the
// exact bytes on standard output and the exit status checked; each one
// certified, the looping `cat`, `untab` and `wc_c` included.
#[test]
fn owned_filters_read_stdin_and_write_stdout() {
    let dir = scratch("filters");
    let path = |name: &str| dir.join(name);
    let echo = path("echo_once");
    let cat = path("cat");
    let untab = path("untab");
    let wc = path("wc_c");
    let builds: [(&str, &Path, &[&str]); 4] = [
        ("echo_once", &echo, &["--arg", "zeros:64"]),
        ("cat", &cat, &["--arg", "zeros:4096", "--arg", "4096"]),
        ("untab", &untab, &["--arg", "zeros:1"]),
        ("wc_c", &wc, &["--arg", "zeros:4096"]),
    ];
    std::thread::scope(|scope| {
        for (func, out, extra) in builds {
            scope.spawn(move || {
                let mut flags = vec!["--elf", out.to_str().unwrap()];
                flags.extend_from_slice(extra);
                compiled_in(FILTERS, func, &flags);
            });
        }
    });
    assert_eq!(run_piped(&echo, b"hello, world\n", None), (Some(0), b"hello, world\n".to_vec()));
    // One read, cut to the buffer's 64 bytes.
    let long = noise(200);
    assert_eq!(run_piped(&echo, &long, None), (Some(0), long[..64].to_vec()));
    assert_eq!(run_piped(&echo, b"", None), (Some(7), Vec::new()));

    let input = noise(100_000);
    assert_eq!(run_piped(&cat, &input, None), (Some(0), input.clone()));
    assert_eq!(run_piped(&cat, b"", None), (Some(0), Vec::new()));
    // A failed write (no space left on the device) ends it with status 1.
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(run_piped(&cat, b"abc", Some(full)).0, Some(1));

    assert_eq!(run_piped(&untab, b"a\tb\t\tc\n", None), (Some(0), b"a b  c\n".to_vec()));
    let input = noise(5_000);
    let want: Vec<u8> = input.iter().map(|&b| if b == 9 { 32 } else { b }).collect();
    assert_eq!(run_piped(&untab, &input, None), (Some(0), want));

    // `wc -c`: three loops in a row, the count's digits written into the
    // buffer the reads took.
    assert_eq!(run_piped(&wc, b"hello world\n", None), (Some(0), b"12\n".to_vec()));
    assert_eq!(run_piped(&wc, b"", None), (Some(0), b"0\n".to_vec()));
    assert_eq!(run_piped(&wc, b"x", None), (Some(0), b"1\n".to_vec()));
    // Several reads (4096 bytes at most each); 10, 100, … end in zeros.
    for n in [10, 100, 4096, 4097, 100_000, 1_234_567] {
        assert_eq!(run_piped(&wc, &noise(n), None), (Some(0), format!("{n}\n").into_bytes()), "{n} bytes");
    }
    let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(run_piped(&wc, b"abc", Some(full)).0, Some(1));
    std::fs::remove_dir_all(dir).unwrap();
}

// A filter that allocates its own 4096-byte buffer (`List::replicate`):
// lowered at the arena its ELF reserves, its certificate rechecked with no
// axiom reached, piped through, and with an arena smaller than the
// request stopped spent (an exit, not a fault).
#[test]
fn owned_fresh_buffer_allocates_from_the_arena() {
    let dir = scratch("fresh");
    let echo = dir.join("echo_fresh");
    let stdout = compiled_in(FRESH, "echo_fresh", &["--elf", echo.to_str().unwrap()]);
    assert!(stdout.contains("StartRunsDone") && stdout.contains("EndToEndArena"), "{stdout}");
    let certificate = dir.join("echo_fresh_certificate.hthr");
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["check", "--deny-axioms", "-L", "lib/std", "-L", "lib", "-L", "examples/owned-native"])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).arg(&certificate)
        .output().unwrap();
    assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(run_piped(&echo, b"hello, world\n", None), (Some(0), b"hello, world\n".to_vec()));
    // One read, cut to the fresh buffer's 4096 bytes.
    let long = noise(10_000);
    assert_eq!(run_piped(&echo, &long, None), (Some(0), long[..4096].to_vec()));
    assert_eq!(run_piped(&echo, b"", None), (Some(7), Vec::new()));

    // The exhaustion control: an arena of 1024 bytes cannot hold the
    // buffer, so the bump reaches the stop.
    let small = dir.join("echo_small");
    let stdout = compiled_in(FRESH, "echo_fresh", &["--arena", "1024", "--elf", small.to_str().unwrap()]);
    assert!(stdout.contains("certificate: "), "{stdout}");
    assert_eq!(run_piped(&small, b"abc", None), (Some(139), Vec::new()));

    // No `.s` shim: it has no arena to give.
    let out = compile_owned_in(FRESH, "echo_fresh", &["--asm", dir.join("echo_fresh.s").to_str().unwrap(), "--no-certify"]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("arena its ELF reserves"),
        "{}", String::from_utf8_lossy(&out.stderr));
    std::fs::remove_dir_all(dir).unwrap();
}

/// The ordinary Heather pass combinators prove refinement for any cost
/// function and reject a valid plan applied to the wrong mask.
#[test]
fn owned_client_refinement_tactics() {
    let _slot = heather_cli::showcase::bounded_compile_slot();
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["check", "--deny-axioms", "examples/owned-native/refinement.hthr"])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// The client imports its own rules. Only search sees the learner. The
/// written certificate must still replay the selected rule by its index.
#[test]
fn owned_client_rules_and_learners() {
    let dir = scratch("client-rules");
    let source = dir.join("own_optimizer.hthr");
    let library = dir.join("own_word_rules.hthr");
    let client = std::fs::read_to_string(root().join("examples/owned-native/own_optimizer.hthr")).unwrap();
    let rules = std::fs::read_to_string(root().join("examples/owned-native/own_word_rules.hthr")).unwrap();
    let compile = |name: &str, status: i32, uses_rule: bool, optimize: bool| {
        let elf = dir.join(name);
        let asm = dir.join(format!("{name}.s"));
        let mut args = vec!["--elf", elf.to_str().unwrap(), "--asm", asm.to_str().unwrap(), "--arg", "18446744073709551615"];
        if !optimize { args.push("--no-optimize"); }
        args.push("--explain-optimizer=all");
        let out = compiled_in(source.to_str().unwrap(), name, &args);
        if !optimize {
            assert!(out.contains("optimizer disabled by --no-optimize"), "{out}");
        } else if uses_rule {
            let rule = if name == "delta" { "sub_self" } else { "top_mask" };
            assert!(out.contains(&format!("by {rule}")), "{out}");
        } else if name == "low_seven_of_top_byte" {
            assert!(out.contains("not applied at") && out.contains("top_mask") && !out.contains("by top_mask"), "{out}");
        }
        assert!(out.contains("`EndToEnd`"), "{out}");
        assert_eq!(run(&elf).0, Some(status));
        let certificate = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert_eq!(certificate.contains("Edit::Rule("), uses_rule, "{name}");
        let text = std::fs::read_to_string(asm).unwrap();
        text.lines().filter_map(|line| line.trim().strip_prefix(".byte"))
            .flat_map(|line| line.split(',').map(|b| u8::from_str_radix(b.trim().trim_start_matches("0x"), 16).unwrap()))
            .collect::<Vec<_>>()
    };

    std::fs::write(&source, client.replace("import own_word_rules;", "")).unwrap();
    let plain = compile("delta", 0, false, true);
    std::fs::write(&source, client).unwrap();
    // Keep the theorem, but make the learner an ordinary unregistered definition.
    std::fs::write(&library, rules.replace("register def top_bits", "def top_bits")).unwrap();
    assert_ne!(plain, compile("delta", 0, true, true));
    let masked = compile("top_byte", 255, false, true);
    std::fs::write(&library, rules).unwrap();
    assert!(compile("top_byte", 255, true, true).len() < masked.len());
    // Same shift, wrong mask. Trusting the learner would return 255.
    compile("low_seven_of_top_byte", 127, false, true);
    compile("top_byte", 255, false, false);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Run the checked code as well as checking the shape of the evidence.
/// In particular the two sums differ in bit 8, invisible in an exit status.
#[test]
fn owned_range_evidence() {
    let dir = scratch("ranges");
    let check = |name: &str, inputs: &[&str], answer: u64, uses: usize, prunes: usize| {
        let asm = dir.join(format!("{name}.s"));
        let mut args = vec!["--report", "--run", "--asm", asm.to_str().unwrap()];
        // Asking for the search history reruns the optimizer even with a
        // checked certificate. Only these two cases inspect the explanation.
        if matches!(name, "high_byte_sum" | "below_256") {
            args.push("--explain-optimizer");
        }
        for input in inputs { args.extend(["--arg", *input]); }
        let out = compiled_in("examples/owned-native/own_ranges.hthr", name, &args);
        assert!(out.contains(&format!("ran: answer [{answer}]")), "{out}");
        if name == "high_byte_sum" {
            assert_eq!(out.matches("by high_byte_range").count(), 2, "{out}");
            assert!(out.contains("by within_add") && out.contains("by mask_low"), "{out}");
        }
        if name == "below_256" {
            assert!(out.contains("proved the true branch") && out.contains("by below_yes"), "{out}");
        }
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert_eq!(cert.matches("Edit::Using(").count(), uses, "{name}");
        assert_eq!(cert.matches("Edit::PruneBy(").count(), prunes, "{name}");
    };
    check("sum_mask", &["255", "255"], 510, 1, 0);
    check("high_byte_sum", &["0xff00000000000000", "0xff00000000000000"], 510, 1, 0);
    check("sum_low_byte", &["255", "255"], 254, 0, 0);
    check("masked_sum", &["255,1,2"], 258, 1, 0);
    check("guarded_mask", &["511"], 127, 1, 0);
    check("below_256", &["255"], 1, 0, 1);
    check("below_255", &["255"], 2, 0, 0);
    std::fs::remove_dir_all(dir).unwrap();
}

// A separate Heather client consumes the emitted certificates, including
// optimizer replay, and states the public results in terms of the source.
// Cover a guarded read and two lifted loops, including caller write-back.
#[test]
fn owned_public_read_and_fold_agree_with_source() {
    let dir = scratch("public");
    let source = dir.join("abi_read.hthr");
    let asm = dir.join("read.s");
    std::fs::write(&source, r#"import bitvec;
import list;
import nat;
import option;
import logic;
import owned;
import owned_pin;
import owned_pin_loop;
import owned_pin_mut_loop;
import owned_pin_auto;
import spec_auto;

owned fn fetch(xs: List<u64>, i, d: u64) → u64 { xs.nth(i.toNat()).unwrap_or(d) }
generate pin_auto("fetch", [fetch::ir]);

owned fn replace(xs: &mut List<u64>, i, v: u64) { xs[i.toNat()] := v; }
generate pin_auto("replace", [replace::ir]);

owned fn checksum(xs: List<u64>) → u64 {
    let mut acc: u64 = 0;
    for x in xs {
        acc := acc + x;
    }
    acc
}
generate prove_spec_total("checksum", checksum::program);
generate pin_auto("checksum", checksum::program);

owned fn histogram(keys: List<u64>, counts: &mut List<u64>) {
    for k in keys {
        let old = counts.nth(k.toNat()).unwrap_or(0);
        counts[k.toNat()] := old + 1;
    }
}

generate prove_spec_total("histogram", histogram::program);

generate pin_auto("histogram", histogram::program);
"#).unwrap();
    for (name, path) in [
        ("fetch", asm), ("replace", dir.join("replace.s")),
        ("checksum", dir.join("sum.s")), ("histogram", dir.join("histogram.s")),
    ] {
        let stdout = compiled_in(source.to_str().unwrap(), name, &["--asm", path.to_str().unwrap()]);
        let claim = format!("source: public System V entry (`abi_read_{name}_source_sysv_entry`)");
        assert!(stdout.contains(&claim), "{stdout}");
        assert!(std::fs::read_to_string(path).unwrap().contains(&claim));
    }
    let client = dir.join("client.hthr");
    std::fs::write(&client, r#"import bytes_level_placed;
import abi_read;
import read_certificate;
import replace_certificate;
import sum_certificate;
import histogram_certificate;
import owned_pin;
import owned_pin_loop;
import owned_pin_mut_loop;
import owned_pin_sysv;
import owned_spec;
import spec_world;
import bytes_memory;
import x86_64_fetch;
import x86_64_data_read;
import x86_64_stack;
import x86_64_asm_runs;
import x86_64_memory_contract;
import list;
import bitvec;
import nat;
import bool;

theorem public_read<M>(xs: List<u64>, i, d: u64, fits: xs.len() < Nat::pow(2, 64),
    access: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(access, data), top: Nat, spans: Spans, blocks: Blocks):
    PinnedSysvEntry<M>(read_tys(), spec_prog(read_tys(), spec_strs(fetch::schema), abi_read_fetch_pf(), spec_dflt(fetch::schema), True),
        abi_read_fetch_q(), Site<M>(access, data, abi_read_fetch_started().program, last, origin), stack, top, spans, blocks,
        read_args(xs, i, d), [owned_pin::read_word(fetch(xs, i, d))], [], [], rooms := abi_read_fetch_entry_rooms, depth := constant_rooms(abi_read_fetch_entry_rooms)) {
    abi_read_fetch_source_sysv_entry<M>(fetch_PinInput(xs, i, d, fits), access, data, last, origin, stack, top, spans, blocks)
}

theorem public_write<M>(xs: List<u64>, i, v: u64, fits: xs.len() < Nat::pow(2, 64),
    access: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(access, data), top: Nat, spans: Spans, blocks: Blocks):
    PinnedSysvEntry<M>(read_tys(), spec_prog(read_tys(), spec_strs(replace::schema), abi_read_replace_pf(), spec_dflt(replace::schema), True),
        abi_read_replace_q(), Site<M>(access, data, abi_read_replace_started().program, last, origin), stack, top, spans, blocks,
        read_args(xs, i, v), [write_result(replace(xs, i, v).after)], [], [], rooms := abi_read_replace_entry_rooms, depth := constant_rooms(abi_read_replace_entry_rooms)) {
    abi_read_replace_source_sysv_entry<M>(replace_PinInput(xs, i, v, fits), access, data, last, origin, stack, top, spans, blocks)
}

theorem public_fold<M>(xs: List<u64>, fits: xs.len() < Nat::pow(2, 64),
    access: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(access, data), top: Nat, spans: Spans, blocks: Blocks):
    PinnedSysvEntry<M>(read_tys(), spec_prog(read_tys(), spec_strs(checksum::schema), abi_read_checksum_pf(), spec_dflt(checksum::schema), True),
        abi_read_checksum_q(), Site<M>(access, data, abi_read_checksum_started().program, last, origin), stack, top, spans, blocks,
        fold_args(xs), [owned_pin::read_word(checksum(xs))], [], [], rooms := abi_read_checksum_entry_rooms, depth := constant_rooms(abi_read_checksum_entry_rooms)) {
    abi_read_checksum_source_sysv_entry<M>(checksum_PinInput(xs, fits), access, data, last, origin, stack, top, spans, blocks)
}

theorem public_histogram<M>(keys, counts: List<u64>, small: keys.len() < Nat::pow(2, 64), fits: counts.len() < Nat::pow(2, 64),
    access: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(access, data), top: Nat, spans: Spans, blocks: Blocks):
    PinnedSysvEntry<M>(read_tys(), spec_prog(read_tys(), spec_strs(histogram::schema), abi_read_histogram_pf(), spec_dflt(histogram::schema), True),
        abi_read_histogram_q(), Site<M>(access, data, abi_read_histogram_started().program, last, origin), stack, top, spans, blocks,
        update_args(keys, counts), [write_result(histogram(keys, counts).after)], [], [], rooms := abi_read_histogram_entry_rooms, depth := constant_rooms(abi_read_histogram_entry_rooms)) {
    abi_read_histogram_source_sysv_entry<M>(histogram_PinInput(keys, counts, small, fits), access, data, last, origin, stack, top, spans, blocks)
}
"#).unwrap();
    let _slot = heather_cli::showcase::bounded_compile_slot();
    let checked = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root())
        .args(["check", "-L", "lib", "-L", "lib/std", "-L"]).arg(&dir)
        .args(["--deny-axioms", "--kernel-workers", "1"])
        .args(heather_cli::showcase::native_image_args()).arg(client).output().unwrap();
    assert!(checked.status.success(), "{}\n{}", String::from_utf8_lossy(&checked.stdout), String::from_utf8_lossy(&checked.stderr));
    std::fs::remove_dir_all(dir).unwrap();
}

// Exercise the public symbols with arbitrary high bits. A wide call
// reads the original stack directly. The narrow call must leave both
// dirty caller words exactly as they arrived.
#[test]
fn owned_stack_arguments_from_c() {
    let dir = scratch("stack-arguments");
    let mut objects = Vec::new();
    let exports = [
        ("narrow_eight", "SysvManyEntry"),
        ("narrow_nine", "SysvManyEntry"),
        ("wide_nine", "SysvEntry"),
        ("wide_nineteen", "SysvEntry"),
        ("narrow_twenty_three", "SysvManyEntry"),
    ];
    let args = exports.iter().skip(1).map(|&(name, _)| name)
        .chain(["--asm-dir", dir.to_str().unwrap()]).collect::<Vec<_>>();
    let batch = compiled_in("examples/owned-native/stack_arguments.hthr", exports[0].0, &args);
    for (function, contract) in exports {
        let asm = dir.join(format!("{function}.s"));
        let (_, rest) = batch.split_once(&format!("export {function}\n")).unwrap();
        let stdout = rest.split("\nexport ").next().unwrap();
        assert!(stdout.contains("certificate: ") && stdout.contains("kernel-checked"), "{stdout}");
        let certificate = std::fs::read_to_string(dir.join(format!("{function}_certificate.hthr"))).unwrap();
        if function == "narrow_nine" {
            assert!(stdout.contains("source: public System V entry"), "{stdout}");
            assert!(certificate.contains("PinnedManyEntry<M>("));
            assert!(certificate.contains("stack_arguments_narrow_nine_source_sysv_entry<M>("));
            let text = std::fs::read_to_string(&asm).unwrap();
            assert_eq!(heather_cli::linked::OwnedSignature::read(&text, function).unwrap().stack.total, 56);
            assert!(certificate.contains("rooms := stack_arguments_narrow_nine_entry_rooms"));
        } else {
            assert!(stdout.contains("source: reflected program only"), "{stdout}");
        }
        assert!(certificate.contains(&format!("theorem stack_arguments_{function}_sysv_entry<M>")));
        assert!(certificate.contains(&format!("    {contract}<M>(")), "{function}");
        objects.push(asm);
    }
    let driver = dir.join("stack.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
typedef uint64_t W;
extern W dirty_eight(W,W,W,W,W,W,W,W);
extern W wide_nine(W,W,W,W,W,W,W,W,W);
extern W narrow_nine(W,W,W,W,W,W,W,W,W);
extern W wide_nineteen(W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W);
extern W narrow_twenty_three(W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W,W);

// Give narrow_eight aligned arguments, and compare its two caller slots
// with the originals above our return address before unwinding.
__asm__(".text\n.globl dirty_eight\ndirty_eight:\n"
        "subq $8,%rsp\npushq 24(%rsp)\npushq 24(%rsp)\ncall narrow_eight\n"
        "movq 32(%rsp),%rcx\ncmpq %rcx,(%rsp)\njne 1f\n"
        "movq 40(%rsp),%rcx\ncmpq %rcx,8(%rsp)\njne 1f\n"
        "addq $24,%rsp\nret\n1: ud2\n");

int main(void) {
    W z = 1;
    for (int round = 0; round < 10000; ++round) {
        W w[19], sum = 0;
        for (int i = 0; i < 19; ++i) {
            z = z * UINT64_C(6364136223846793005) + 1;
            w[i] = z;
            if (i < 18) sum += z;
        }
        if (dirty_eight(w[0],2,3,4,5,6,w[6],w[7]) !=
                (uint8_t)w[0] + UINT64_C(20) + (uint8_t)w[6] - (uint16_t)w[7]) return 1;
        if (narrow_nine(w[0],2,w[2],4,5,6,w[6],w[7],w[8]) !=
                w[0] + 17 + (uint32_t)w[2] + (uint16_t)w[6] - w[7] + (uint8_t)w[8]) return 5;
        if (wide_nine(w[0],2,3,4,5,6,w[6],w[7],w[8]) !=
                w[0] + 20 + w[6] - w[7] + w[8]) return 2;
        if (wide_nineteen(w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],
                w[10],w[11],w[12],w[13],w[14],w[15],w[16],w[17],w[18]) != sum - w[18]) return 3;
        if (narrow_twenty_three(w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],
                w[10],w[11],w[12],w[13],w[14],w[15],w[16],w[17],19,20,21,22,w[18])
                != sum + 82 - (uint8_t)w[18]) return 4;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("stack");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver)
        .args(&objects).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    std::fs::remove_dir_all(dir).unwrap();
}

// A dead suffix can shrink the private frame. It must never shrink the
// public signature or admit one more argument than the ABI permits.
#[test]
fn owned_last_stack_slot_from_c() {
    let dir = scratch("last-slot");
    let bound = heather_cli::owned_image::MAX_WORDS;
    let file = dir.join("boundary.hthr");
    let params = (1..=bound).map(|n| format!("x{n}")).collect::<Vec<_>>().join(", ");
    std::fs::write(&file, format!("import bitvec;\nimport list;\nimport owned;\n\
        owned fn last_arg({params}: u64) → u64 {{ x{bound} }}\n\
        owned fn first_nine({params}: u64) → u64 {{ x9 }}\n\
        owned fn one_too_many({params}, extra: u64) → u64 {{ x9 }}\n")).unwrap();
    let source = file.to_str().unwrap();
    let mut declarations = String::new();
    let mut command = Command::new("cc");
    for name in ["last_arg", "first_nine"] {
        let asm = dir.join(format!("{name}.s"));
        compiled_in(source, name, &["--asm", asm.to_str().unwrap()]);
        let text = std::fs::read_to_string(&asm).unwrap();
        let signature = heather_cli::linked::OwnedSignature::read(&text, name).unwrap();
        assert_eq!(signature.params.len(), bound);
        declarations.push_str(text.lines().find_map(|s| s.strip_prefix("# C: ")).unwrap());
        declarations.push('\n');
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains(&format!("theorem boundary_{name}_sysv_entry<M>(")));
        // The caller passes 262 words in both cases. Just one word is
        // live, even when the live word occupies the very last slot.
        assert_eq!((signature.stack.entry, signature.stack.total), (8, 8), "{name}");
        assert!(cert.contains(&format!("rooms := boundary_{name}_entry_rooms")));
        assert!(cert.contains("placed_tracks<M>(") && cert.contains("placed_step_emitted("));
        assert!(cert.contains("CallSlots(1), Slot(0,"), "{name}");
        command.arg(asm);
    }
    let asm = dir.join("one_too_many.s");
    let rejected = compile_owned_in(source, "one_too_many", &["--asm", asm.to_str().unwrap()]);
    let err = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success() && !asm.exists());
    assert!(err.contains(&format!("takes {} words", bound + 1)) && err.contains(&format!("{bound} input words")), "{err}");
    let args = (0..bound).map(|i| format!("x[{i}]")).collect::<Vec<_>>().join(", ");
    let driver = dir.join("boundary.c");
    std::fs::write(&driver, format!(r#"
#include <stdint.h>
{declarations}
int main(void) {{
    uint64_t x[{bound}], a = 7;
    for (unsigned k = 0; k < 2048; ++k) {{
        for (unsigned i = 0; i < {bound}; ++i) {{
            a = a * UINT64_C(6364136223846793005) + 1;
            x[i] = a;
        }}
        if (last_arg({args}) != x[{bound} - 1]) return 1;
        if (first_nine({args}) != x[8]) return 2;
    }}
    return 0;
}}
"#)).unwrap();
    let binary = dir.join("boundary");
    let linked = command.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(driver).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    std::fs::remove_dir_all(dir).unwrap();
}

// Keep the calls out of line and check the first and the fifteenth
// outgoing stack slots through the ELF harness as well as the public proof.
#[test]
fn owned_calls_with_stack_arguments() {
    let dir = scratch("stack-calls");
    for (name, argc, expected) in [("relay_nine", 9, 30), ("relay_twenty_one", 21, 191), ("forward_twenty_one", 21, 35),
        ("wide_fold", 7, 26)] {
        let asm = dir.join(format!("{name}.s"));
        let elf = dir.join(name);
        let mut args = vec!["--asm", asm.to_str().unwrap(), "--elf", elf.to_str().unwrap(), "--report"];
        if name.starts_with("relay_") { args.push("--no-optimize"); }
        if name == "wide_fold" { args.extend(["--arg", "1,2,3,4"]); }
        let values: Vec<_> = (1..=argc).map(|n| n.to_string()).collect();
        for value in &values { args.extend(["--arg", value]); }
        let stdout = compiled_in("examples/owned-native/stack_calls.hthr", name, &args);
        assert!(stdout.contains("placed as 2 routines"), "{stdout}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        let body = if name == "wide_fold" { "bytes_level::Loop(" } else { "bytes_level::Call(1," };
        assert!(cert.contains(body) && cert.contains("SysvEntry<M>(") && cert.contains("_end_to_end<M>("), "{name}");
        assert!(cert.contains("SysvTracks<M>(") && cert.contains("owned_end_to_end_tracked<M>("), "{name}");
        assert_eq!(cert.matches("placed_step_emitted(").count(), 2, "{name}");
        if name == "relay_nine" {
            // Include the callee and the ninth outgoing word, even if
            // fewer slots would suffice for the outer frame in isolation.
            assert!(cert.contains("room_table([88, 24])"));
            let text = std::fs::read_to_string(&asm).unwrap();
            assert_eq!(heather_cli::linked::OwnedSignature::read(&text, name).unwrap().stack.total, 88);
        }
        let (status, bytes) = run(&elf);
        assert_eq!(le_words(&bytes, 8), [expected], "{name}: {status:?}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

// A declaration named ::pin is only a proposal. A perfectly good proof of
// the wrong statement must neither certify the source nor publish code.
#[test]
fn owned_wrong_source_pin_is_refused() {
    let dir = scratch("wrong-pin");
    let path = dir.join("bad.hthr");
    let asm = dir.join("bad.s");
    std::fs::write(&path, r#"import bitvec;
import list;
import nat;
import option;
import logic;
import owned;
import owned_pin;

owned fn fetch(xs: List<u64>, i, d: u64) → u64 { xs.nth(i.toNat()).unwrap_or(d) }
record Args { xs: List<u64>, i: u64, d: u64 }
def fetch::PinInput: Type = Args;
fn fetch::pin_args(a: Args) → PinData(fetch::schema) { read_args(a.xs, a.i, a.d) }
fn fetch::pin_result(a: Args) → PinData(fetch::schema) { [read_word(fetch(a.xs, a.i, a.d))] }
theorem fetch::pin(_a: Args): True { trivial }
"#).unwrap();
    let result = compile_owned_in(path.to_str().unwrap(), "fetch", &["--asm", asm.to_str().unwrap()]);
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && stderr.contains("certificate"), "{stderr}");
    assert!(!asm.exists() && !dir.join("bad_certificate.hthr").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

// The structure address consumes RDI. Exercise a private register
// argument that arrives on the public stack, dirty narrow stack words,
// and a result pointer surrounded by caller-owned sentinels.
#[test]
fn owned_indirect_results_from_c() {
    let dir = scratch("indirect");
    let mut objects = Vec::new();
    for function in ["indirect_five", "indirect_nine", "indirect_mixed", "indirect_all"] {
        let asm = dir.join(format!("{function}.s"));
        compiled_in("examples/owned-native/indirect_arguments.hthr", function, &["--asm", asm.to_str().unwrap()]);
        let certificate = std::fs::read_to_string(dir.join(format!("{function}_certificate.hthr"))).unwrap();
        assert!(certificate.contains("SysvWideEntry<M>("));
        if matches!(function, "indirect_mixed" | "indirect_nine") {
            assert!(certificate.contains("owned_sysv::narrow_stack("));
        }
        if function == "indirect_mixed" {
            let text = std::fs::read_to_string(&asm).unwrap();
            assert_eq!(heather_cli::linked::OwnedSignature::read(&text, function).unwrap().stack.total, 72);
            assert!(certificate.contains("rooms := indirect_arguments_indirect_mixed_entry_rooms"));
        }
        if matches!(function, "indirect_mixed" | "indirect_all") {
            assert!(certificate.contains("PinnedWideEntry<M>("));
            assert!(certificate.contains(&format!("indirect_arguments_{function}_source_sysv_entry<M>(")));
        }
        objects.push(asm);
    }
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
typedef uint64_t W;
typedef struct { W x, y, z, w; } Quad;
extern Quad indirect_five(W,W,W,W,W);
extern Quad indirect_nine(W,W,W,W,W,W,W,W,W);
// The actual ABI takes a result pointer in RDI and returns it in RAX.
// Declare that directly to inspect it and supply dirty high bits.
extern Quad *indirect_mixed(Quad *,W,W,W,W,W,W,W,W,W);
typedef struct { W word[9]; } Nine;
extern Nine *indirect_all(Nine *,W,W);

int main(void) {
    W z = UINT64_C(0x8c3f49227e198d63);
    for (int round = 0; round < 10000; ++round) {
        z = z * UINT64_C(6364136223846793005) + 1;
        W a = z, e = z >> 8, f = z ^ UINT64_C(0x871b69), g = ~z, h = z >> 7, i = ~e;
        Quad q = indirect_five(a,2,3,4,e);
        if (q.x != a+e || q.y != 2+e || q.z != 3+e || q.w != 4+e) return 1;
        q = indirect_nine(a,2,3,4,e,f,g,h,i);
        if (q.x != a+f || q.y != 2+g || q.z != 3+h || q.w != 4+e+i) return 2;
        struct { W before; Quad dst; W after; } buf = { a, {0}, h };
        if (indirect_mixed(&buf.dst,a,2,3,4,e,f,g,h,i) != &buf.dst) return 3;
        if (buf.before != a || buf.after != h) return 4;
        q = buf.dst;
        if (q.x != (W)(uint8_t)a + (uint16_t)f || q.y != (W)2 + (uint8_t)g
                || q.z != 3+h || q.w != 4+e+(uint32_t)i) return 5;
        struct { W before; Nine dst; W after; } all = { a, {{0}}, i };
        W saved = e;
        __asm__ volatile ("" : "+b"(saved));
        if (indirect_all(&all.dst, f, h) != &all.dst) return 6;
        __asm__ volatile ("" : "+b"(saved));
        if (saved != e || all.before != a || all.after != i) return 7;
        if (all.dst.word[0] != f || all.dst.word[1] != h) return 8;
        for (W k = 2; k < 9; ++k) if (all.dst.word[k] != k) return 9;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror"]).arg(&driver)
        .args(&objects).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    std::fs::remove_dir_all(dir).unwrap();
}

// Verify the public recursive call with dirty incoming words and enough
// room for a short recursion. The same entry must stop at its guard when
// the requested depth would run beyond the supplied budget.
#[test]
fn owned_guarded_stack_arguments_from_c() {
    let dir = scratch("guarded-stack");
    let asm = dir.join("guarded_nine.s");
    compiled_in("examples/owned-native/stack_arguments.hthr", "guarded_nine",
        &["--stack", "4096", "--asm", asm.to_str().unwrap()]);
    let cert = std::fs::read_to_string(dir.join("guarded_nine_certificate.hthr")).unwrap();
    // Guarded calls still track the floor and the conservative bound.
    assert!(cert.contains("lower_program_tracks<M>(") && !cert.contains("_entry_rooms("));
    assert!(cert.contains("SysvGuardEntry<M>(") && cert.contains("owned_sysv::narrow_stack([1, 8, 2], 6)"));
    assert!(cert.contains("[SysvNarrow(0, 1)], [1, 8, 2], 4096, [0x40,"));
    let text = std::fs::read_to_string(&asm).unwrap();
    assert!(text.contains("guarded System V entry bytes are certified") && text.contains("the shim's 48 "), "{text}");
    let driver = dir.join("main.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
typedef uint64_t W;
extern W checked(W,W,W,W,W,W,W,W,W);
// Preserve alignment and set RBP to a known value. Check all three
// original stack arguments after the call, before releasing the copies.
__asm__(".text\n.globl checked\nchecked:\n"
        "pushq %rbp\nsubq $8, %rsp\nmovq $12345, %rbp\n"
        "pushq 40(%rsp)\npushq 40(%rsp)\npushq 40(%rsp)\n"
        "call guarded_nine\n"
        "cmpq $12345, %rbp\njne 1f\n"
        "movq (%rsp), %rdx\ncmpq 48(%rsp), %rdx\njne 1f\n"
        "movq 8(%rsp), %rdx\ncmpq 56(%rsp), %rdx\njne 1f\n"
        "movq 16(%rsp), %rdx\ncmpq 64(%rsp), %rdx\nje 2f\n"
        "1: ud2\n2: addq $32, %rsp\npopq %rbp\nret\n");

int main(int argc, char **argv) {
    (void)argv;
    if (argc > 1) {
        (void)checked(1,2,3,4,5,6,7,1000000,9);
        return 2;
    }
    W z = 1;
    for (W k = 0; k < 4096; ++k) {
        z = z * UINT64_C(6364136223846793005) + 1;
        W a = ~z, g = z << 1, n = k % 17, i = z >> 3;
        W want = (W)(uint8_t)a + z - 3 + 4 - 5 + 6 - (uint8_t)g + (uint16_t)i + n*(n+1)/2;
        if (checked(a,z,3,4,5,6,g,n,i) != want) return 1;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("main");
    let linked = Command::new("cc").args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]).arg(&driver)
        .arg(&asm).arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    let spent = Command::new(&binary).arg("spent").output().unwrap();
    assert_eq!(spent.status.code(), Some(139));
    std::fs::remove_dir_all(dir).unwrap();
}

// Saving both RBP and the destination changes the incoming stack offsets.
// Exercise the compact four-result and the extended borrowed layout.
#[test]
fn owned_guarded_indirect_results_from_c() {
    let dir = scratch("guarded-results");
    let mut link = Command::new("cc");
    for (name, entry, room) in [
        ("guarded_pack", "SysvGuardWideEntry<M>(", 64),
        ("guarded_part", "SysvGuardViewEntry<M>(", 32),
    ] {
        let asm = dir.join(format!("{name}.s"));
        compiled_in("examples/owned-native/guarded_results.hthr", name, &["--stack", "4096", "--asm", asm.to_str().unwrap()]);
        let text = std::fs::read_to_string(&asm).unwrap();
        assert!(text.contains("guarded hidden-result System V entry bytes are certified") &&
            text.contains(&format!("the shim's {room} ")), "{text}");
        let cert = std::fs::read_to_string(dir.join(format!("{name}_certificate.hthr"))).unwrap();
        assert!(cert.contains(entry) && cert.contains("4096, [0x48, 0x83, 0xc4, 0xf8"), "{name}");
        if name == "guarded_pack" {
            assert!(cert.contains("PinnedGuardWideEntry<M>(") && cert.contains("guarded_results_guarded_pack_source_sysv_entry<M>("));
            assert!(cert.contains("9, 4, [SysvNarrow(0, 1), SysvNarrow(5, 2)], [1, 8, 4], 4096"));
            assert!(text.contains("precondition: closed"));
        }
        link.arg(asm);
    }
    let driver = dir.join("guarded.c");
    std::fs::write(&driver, r#"
#include <stdint.h>
#include <string.h>
typedef uint64_t W;
struct pack { W x, y, z, t; };
struct part { W lo, hi, size, addr, len; };
struct pack *checked_pack(struct pack *, W, W, W, W, W, W, W, W, W);
struct part guarded_part(const uint8_t *, W, W, W);

// Call with nonzero high bits in narrow words. Verify that the four
// incoming stack slots and RBP are unchanged before returning to C.
__asm__(".text\n.globl checked_pack\nchecked_pack:\n"
        "pushq %rbp\nmovq $12345, %rbp\n"
        "pushq 40(%rsp)\npushq 40(%rsp)\npushq 40(%rsp)\npushq 40(%rsp)\n"
        "call guarded_pack\n"
        "cmpq $12345, %rbp\njne 1f\n"
        "movq (%rsp), %rcx\ncmpq 48(%rsp), %rcx\njne 1f\n"
        "movq 8(%rsp), %rcx\ncmpq 56(%rsp), %rcx\njne 1f\n"
        "movq 16(%rsp), %rcx\ncmpq 64(%rsp), %rcx\njne 1f\n"
        "movq 24(%rsp), %rcx\ncmpq 72(%rsp), %rcx\njne 1f\n"
        "addq $32, %rsp\npopq %rbp\nret\n1: ud2\n");

int main(int argc, char **argv) {
    (void)argv;
    uint8_t text[16], saved[16];
    for (unsigned i = 0; i < sizeof text; ++i) text[i] = i * 13 + 7;
    memcpy(saved, text, sizeof text);
    for (W k = 0; k < 4096; ++k) {
        struct { W before; struct pack r; W after; } out;
        out.before = ~k;
        out.after = k;
        W a = ~k, b = 321 * k, c = k * k, d = k + 13, e = ~d;
        W f = UINT64_C(0xfafafafafafa0000) + 127 * k;
        W g = UINT64_C(0xdead000000001100) + 3 * k;
        W n = argc > 1 ? 65536 : k % 8;
        W i = UINT64_C(0xfffe000000000000) + k * 1733091;
        struct pack *r = checked_pack(&out.r, a, b, c, d, e, f, g, n, i);
        if (r != &out.r || out.before != ~k || out.after != k) return 1;
        if (r->x != (uint8_t)a + b || r->y != c - d || r->z != e + (uint16_t)f ||
            r->t != (uint8_t)g + n - (uint32_t)i) return 2;
        W start = (k / 8) % (sizeof text + 1 - n);
        struct part view = guarded_part(text, sizeof text, start, n);
        if (view.lo != start || view.hi != start + n || view.len != n || view.size != n ||
            view.addr != (uintptr_t)(text + start)) return 3;
        if (memcmp(saved, text, sizeof text) != 0) return 4;
    }
    return 0;
}
"#).unwrap();
    let binary = dir.join("guarded");
    let linked = link.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]).arg(&driver)
        .arg("-o").arg(&binary).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert_eq!(run(&binary), (Some(0), Vec::new()));
    let spent = Command::new(&binary).arg("spent").output().unwrap();
    assert_eq!(spent.status.code(), Some(139));
    std::fs::remove_dir_all(dir).unwrap();
}
