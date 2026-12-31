//! Programs that get their memory from Linux, themselves or through a vector.
mod place;
use place::{Place, ROOT};
use std::{fs, os::unix::process::CommandExt, process::Command};

/// Keeps how long each argument is and then the numbers that it reads, and prints all of them backwards.
const KEEPS: &str = r#"import std::std;
import std::word;
import std::world::error;
import std::world::text;
import std::world::read;
import std::world::input;
import std::world::linux;
import std::world::output;
import std::world::tell;
import std::memory::memory;
import std::memory::memory::growing;
import std::memory::vec::at;
import std::memory::examples::backwards;
import native::growing;
import native::examples::primes::on_linux;

fn main(args: List<Text>, input: &mut Input<File<StandardInput>>, memory: &mut Growing, out: &mut Output, errors: &mut Errors) → Result<u8, Error> {
    let mut all := VecAt::none;
    let mut n: u64 := 0;
    let mut enough := true;
    for a in args {
        if enough { enough := all.push(&mut memory, BitVec::of_nat(a.len())); }
    }
    keep_all(&mut all, &mut n, &mut memory, &mut enough, &mut input)?;
    if enough {
        say_all(all, memory, &mut out);
        Ok(0)
    } else { Ok(errors.out_of_memory()) }
}
"#;

/// Nobody says how much memory it may have. It asks Linux, and if there is no more, it says so.
#[test]
fn a_program_gets_its_memory_from_linux() {
    let at = Place::new("memory");
    at.write("keeps.hthr", KEEPS);
    at.beside(&["build", "keeps.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.Made(main, file)"));
    let backwards = |count: u32| (1..=count).rev().chain([0, 2, 1]).map(|n| format!("{n}\n")).collect::<String>();
    let run = |count: u32, limit: &str| {
        at.write("in", &(1..=count).map(|n| format!("{n}\n")).collect::<String>());
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./keeps a bc '' < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    // It keeps all of them, and nothing says how many there are.
    for count in [0, 1, 5, 40_000] { assert!(run(count, "") == (Some(0), backwards(count), String::new()), "{count}") }
    // With less and less room Linux refuses at some point. Then it says so.
    let (mut enough, mut refused) = (0, 0);
    for size in [240, 400, 800, 1600, 3200, 6400] {
        match run(40_000, &format!("ulimit -v {size};")) {
            (Some(0), out, errors) => { enough += 1; assert!(out == backwards(40_000) && errors.is_empty(), "{size}") }
            (Some(71), out, errors) => { refused += 1; assert_eq!((out.as_str(), errors.as_str()), ("", "out of memory\n"), "{size}") }
            other => panic!("{size}: {other:?}"),
        }
    }
    assert!(enough > 0 && refused > 0, "{enough} {refused}");
    // An input that breaks off is another ending. Linux can't read a directory like a file.
    let out = Command::new(at.0.join("keeps")).arg0("keeps").args(["a", "bc"]).stdin(fs::File::open(&at.0).unwrap()).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(1), &b""[..], &b"keeps: is a directory\n"[..]));
}

/// Fills bytes that lie packed in memory from Linux, and goes over them with routines for a list of bytes.
const RUNS: &str = r#"import std::std;
import std::word;
import std::world::error;
import std::world::text;
import std::world::output;
import std::world::tell;
import std::memory::memory;
import std::memory::memory::growing;
import native::growing;
import native::examples::primes::on_linux;
import native::examples::packed_run;

fn say(memory: Growing, out: &mut Output, b, n: u64) { out.number(BitVec::resize(one_by_one(memory, b, n), 64)); }

fn main(memory: &mut Growing, out: &mut Output, errors: &mut Errors) → u8 {
    let mut enough := true;
    for n in (70: u64) {
        match memory.take((n >> 3) + 2) {
            None => { enough := false; },
            Some(b) => {
                fill_block(&mut memory, b, n + 8);
                out.number(BitVec::resize(checked_block(memory, b, n), 64));
                say(memory, &mut out, b, n);
                keyed_block(&mut memory, b, n, 77);
                say(memory, &mut out, b, n);
                say(memory, &mut out, b, n + 8);
            },
        }
    }
    if enough { 0 } else { errors.out_of_memory() }
}
"#;

/// A routine for a list of bytes runs on a part of that memory: with vector registers, and also one that writes there.
#[test]
fn a_routine_for_bytes_works_on_packed_memory() {
    let at = Place::new("runs");
    at.write("runs.hthr", RUNS);
    at.beside(&["build", "runs.hthr"]);
    let out = Command::new(at.0.join("runs")).output().unwrap();
    // The bytes are `i * i + i / 8`.
    let check = |n: u64, key: u8, end: u64| (0..end).fold(0, |c, i| c ^ (i * i + i / 8) as u8 ^ if i < n { key } else { 0 });
    let right: String = (0..70).flat_map(|n| [check(n, 0, n), check(n, 0, n), check(n, 77, n), check(n, 77, n + 8)]).map(|c| format!("{c}\n")).collect();
    assert_eq!((out.status.code(), std::str::from_utf8(&out.stdout).unwrap()), (Some(0), &*right));
}

/// A program with a vector says nothing about memory, and gets it from Linux all the same.
#[test]
fn a_program_with_a_vector_gets_memory_by_itself() {
    let at = Place::new("vector");
    at.ok(&["build", &format!("{ROOT}/lib/native/examples/last_first.hthr"), "--out", "last_first", "--proof", "proof.hthr", "--profile", "build.json"]);
    // Its routines are small enough. Another try would take longer than all that a better choice could save.
    // Since its output waits in a page, there are two (issues/start-with-a-page-is-one-large-proof.md).
    let profile: serde_json::Value = serde_json::from_str(&at.read("build.json")).unwrap();
    let opens = |phase: &str| -> u64 {
        profile["jobs"].as_array().unwrap().iter().flat_map(|job| job["phases"].as_array().unwrap()).filter(|p| p[0] == phase).map(|p| p[2].as_u64().unwrap()).sum()
    };
    let (base_opens, tries) = (opens("open the library"), opens("open choosing round"));
    assert!(base_opens <= 1, "base_opens={base_opens}");
    assert!(tries <= 2, "tries={tries}");
    let proof = at.read("proof.hthr");
    // It does what the source says, or the growing heap ran out of room on an allocation it requested.
    for part in ["EndsOn(there, olds, words, o,", "theorem made: whole.MadeSo(promise, file)"] { assert!(proof.contains(part), "{part}") }
    assert!(!proof.contains("Linux_refused"));
    let run = |input: &str, limit: &str| {
        at.write("in", input);
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./last_first < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let lines = |ns: &mut dyn Iterator<Item = u32>| ns.map(|n| format!("{n}\n")).collect::<String>();
    for count in [0, 1, 4, 5, 40_000] { assert!(run(&lines(&mut (1..=count)), "") == (Some(0), lines(&mut (1..=count).rev()), String::new()), "{count}") }
    // The last line hasn't ended, so its number isn't there yet.
    assert_eq!(run("7\n8\n9", ""), (Some(0), "8\n7\n".into(), String::new()));
    let (mut enough, mut refused) = (0, 0);
    for size in [240, 400, 800, 1600, 3200, 6400] {
        match run(&lines(&mut (1..=40_000)), &format!("ulimit -v {size};")) {
            (Some(0), out, errors) => { enough += 1; assert!(out == lines(&mut (1..=40_000).rev()) && errors.is_empty(), "{size}") }
            (Some(71), out, errors) => { refused += 1; assert_eq!((out.as_str(), errors.as_str()), ("", "out of memory\n"), "{size}") }
            other => panic!("{size}: {other:?}"),
        }
    }
    assert!(enough > 0 && refused > 0, "{enough} {refused}");
    let out = Command::new(at.0.join("last_first")).stdin(fs::File::open(&at.0).unwrap()).output().unwrap();
    assert!(out.status.code() == Some(1) && out.stdout.is_empty() && String::from_utf8(out.stderr).unwrap().ends_with("/last_first: is a directory\n"));
}

/// What the programs below begin with.
const WITH_VECTOR: &str = "import std::word;\nimport std::num;\nimport std::memory::vec::room;\nimport std::world::error;\nimport std::world::input;\nimport std::world::linux;\nimport std::world::output;\nimport std::world::read;\nimport std::world::tell;\n\n";

/// A function returns a vector and another one gets it. `main` says no status, and there is one if memory runs out.
#[test]
fn a_program_with_only_an_output_can_run_out_of_memory() {
    let at = Place::new("squares");
    at.write("squares.hthr", &format!("{WITH_VECTOR}{}", r#"fn squares(n: u64) → RoomVec<u64> {
    let mut all := RoomVec::new<u64>();
    for i in n { all.push(i * i); }
    all
}

fn say(all: RoomVec<u64>, out: &mut Output) {
    for i in all.len {
        let _ := write_number(&mut out, all[i]);
        let _ := out.write(b"\n");
    }
}

fn main(out: &mut Output) { say(squares(5), &mut out); }
"#));
    at.beside(&["build", "squares.hthr", "--proof", "proof.hthr"]);
    // Its proof has the promise in the words of the source, tied to actual allocations via `LinuxShort`.
    let proof = at.read("proof.hthr");
    for part in ["AllOrOutOfMemory(", "LinuxShort(there, olds, words, o,"] { assert!(proof.contains(part), "{part}") }
    assert!(!proof.contains("Linux_refused"));
    let run = |limit: &str| {
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./squares")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    assert_eq!(run(""), (Some(0), "0\n1\n4\n9\n16\n".into(), String::new()));
    // With the least that Linux needs to start it, there is nothing left for the program. How much that is depends on its size.
    let least = (100..1000).step_by(4).map(|limit| run(&format!("ulimit -v {limit};"))).find(|out| out.0.is_some());
    assert_eq!(least.unwrap(), (Some(71), String::new(), "out of memory\n".into()));
}

/// Where the arguments lie could matter for whether the memory is enough, so the promise is about any place.
#[test]
fn a_program_with_a_vector_takes_arguments() {
    let at = Place::new("arguments-vector");
    at.write("bytes.hthr", &format!("{WITH_VECTOR}{}", r#"fn add(all: &mut RoomVec<u64>, a: List<u8>) {
    for b in a { all.push(BitVec::resize(b, 64)); }
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut all := RoomVec::new<u64>();
    for a in args { add(&mut all, a); }
    for i in all.len {
        write_number(&mut out, all[i])?;
        out.write(b" ")?;
    }
    Ok(())
}
"#));
    at.beside(&["build", "bytes.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.MadeSo(promise, file)"));
    let out = Command::new(at.0.join("bytes")).args(["ab", "", "c"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"97 98 99 "[..], &b""[..]));
}

/// A place in memory has one owner. Who changes a vector and the one from before gets two, each with its own items.
#[test]
fn a_vector_that_is_changed_twice_becomes_two() {
    let at = Place::new("owners");
    at.write("again.hthr", &format!("{WITH_VECTOR}{}", r#"fn last(v: RoomVec<u64>) → u64 { if some: 0 < v.len { v[v.len - 1] } else { 0 } }

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut all := RoomVec::new<u64>();
    for a in args { all.push(1); }
    let mut old := all;
    all.push(5);
    old.push(6);
    write_number(&mut out, last(all) * 10 + last(old))
}
"#));
    at.beside(&["build", "again.hthr"]);
    let out = Command::new(at.0.join("again")).args(["a", "b"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"56"[..], &b""[..]));
}

/// The blocks of each width have routines of their own in the memory, and a program gets those that it uses.
#[test]
fn vectors_of_bytes_and_other_small_words_get_memory() {
    let at = Place::new("small-items");
    at.write("small.hthr", &format!("{WITH_VECTOR}{}", r#"fn bytes(args: List<List<u8>>) → RoomVec<u8> {
    let mut all := RoomVec::new<u8>();
    for a in args {
        for b in a { all.push(b); }
    }
    all
}

// The last one first.
fn sums(all: RoomVec<u8>) → RoomVec<u16> {
    let mut sums := RoomVec::new<u16>();
    let mut sum: u16 := 0;
    for i in all.len {
        sum := sum * 7 + all[all.len - 1 - i].resize(16);
        sums.push(sum);
    }
    sums
}

fn twice(all: RoomVec<u16>) → RoomVec<u32> {
    let mut wide := RoomVec::new<u32>();
    for i in all.len { wide.push(all[i].resize(32) * 65537); }
    wide
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let wide := twice(sums(bytes(args)));
    for i in wide.len {
        write_number(&mut out, wide[i].resize(64))?;
        out.write(b" ")?;
    }
    Ok(())
}
"#));
    at.beside(&["build", "small.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("Uses { use8: true, use16: true, use32: true }"));
    let expected = |args: &[&str]| {
        let sums = args.concat().bytes().rev().scan(0u16, |sum, b| { *sum = sum.wrapping_mul(7).wrapping_add(b.into()); Some(*sum) }).collect::<Vec<_>>();
        sums.iter().map(|&s| format!("{} ", u32::from(s) * 65537)).collect::<String>()
    };
    let many = "0123456789".repeat(5000);
    for args in [&["abc", "", "de f"][..], &[], &[&many, &many]] {
        let out = Command::new(at.0.join("small")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), expected(args).as_bytes(), &b""[..]));
    }
}

/// Importing vectors asks for nothing.
#[test]
fn a_program_that_imports_vectors_and_has_none_is_as_any_other() {
    let at = Place::new("no-vector");
    at.write("counts.hthr", &format!("{WITH_VECTOR}{}", r#"fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut n: u64 := 0;
    for _ in args { n := n + 1; }
    write_number(&mut out, n)
}
"#));
    at.beside(&["build", "counts.hthr", "--proof", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.Made(main, file)"));
    let out = Command::new(at.0.join("counts")).args(["a", "b"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"2"[..], &b""[..]));
}

/// A program that opens a file still works when stdin, stdout, or stderr is closed at `execve`:
/// `_start` reserves closed standard descriptors with `O_PATH | O_CLOEXEC` so `openat` always
/// allocates fd >= 3 while preserving `-EBADF` on writes to a closed standard descriptor, and
/// exits 126 if reservation itself fails (e.g., `RLIMIT_NOFILE = 0`).
#[test]
fn a_file_opening_program_handles_closed_standard_descriptors() {
    let at = Place::new("closed-fds");
    at.write("show.hthr", r#"import std::std;
import std::world::disk;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;

fn main(out: &mut Output, disk: &mut StandardDisk, errors: &mut Errors) → u8 {
    match disk.open(b"greeting") {
        Ok(opened) => {
            let mut file := opened;
            let copied := copy(&mut file, &mut out);
            disk.close(file);
            match copied {
                Ok(_) => 0,
                Err(CopyError::reading(why)) => BitVec::resize(why.number, 8),
                Err(CopyError::writing(why)) => {
                    let _ := errors.write(b"write_err\n");
                    BitVec::resize(why.number, 8)
                },
            }
        },
        Err(why) => {
            let _ := errors.write(b"open_err\n");
            BitVec::resize(why.number, 8)
        },
    }
}
"#);
    at.beside(&["build", "show.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    assert!(at.read("proof.hthr").contains("theorem made: whole.Made(main, file)"));
    at.write("greeting", "hello with closed fds!\n");

    let run = |cmd: &str| {
        let out = Command::new("sh").current_dir(&at.0).args(["-c", cmd]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    // Normal invocation.
    assert_eq!(run("exec ./show"), (Some(0), "hello with closed fds!\n".into(), String::new()));
    // Closed stdin (`0<&-`): without `_start` reservation, `openat("greeting")` would return fd 0.
    assert_eq!(run("exec ./show 0<&-"), (Some(0), "hello with closed fds!\n".into(), String::new()));
    // Closed stderr (`2>&-`) and closed stdin + stderr (`0<&- 2>&-`).
    assert_eq!(run("exec ./show 2>&-"), (Some(0), "hello with closed fds!\n".into(), String::new()));
    assert_eq!(run("exec ./show 0<&- 2>&-"), (Some(0), "hello with closed fds!\n".into(), String::new()));
    // Closed stdout (`1>&-`): `O_PATH` keeps fd 1 occupied so `openat` gets fd 3, and `write(1, ...)`
    // still returns `-EBADF` (9) rather than silently discarding output.
    assert_eq!(run("exec ./show 1>&-"), (Some(9), String::new(), "write_err\n".into()));
    assert_eq!(run("exec ./show 0<&- 1>&-"), (Some(9), String::new(), "write_err\n".into()));
    // Under `RLIMIT_NOFILE = 0` with closed stdin, `openat("/")` fails with `-EMFILE` and `_start`
    // exits cleanly with status 126 rather than running `main` with unreserved fd 0.
    assert_eq!(run("exec 0<&-; ulimit -n 0; exec ./show"), (Some(126), String::new(), String::new()));
}

/// `--stack segment` works with `RoomVec` (`Growing` `mmap` heap): the dedicated BSS stack at
/// `0x0e00000000` sits cleanly below `later_start` (`0x10_0000_0000`), `Executable.room = 0`, and
/// `mmap` heap growth works cleanly under a small `ulimit -s`.
#[test]
fn segment_stack_works_with_growing_heap() {
    let at = Place::new("segment-growing");
    at.write("grow.hthr", &format!("{WITH_VECTOR}{}", r#"fn squares(n: u64) → RoomVec<u64> {
    let mut all := RoomVec::new<u64>();
    for i in n { all.push(i * i); }
    all
}

fn sum_of(all: RoomVec<u64>) → u64 {
    let mut total: u64 := 0;
    for i in all.len { total := total + all[i]; }
    total
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut count: u64 := 0;
    for a in args { count := count + BitVec::of_nat(a.len()); }
    let all := squares(count);
    write_number(&mut out, sum_of(all))?;
    out.write(b"\n")
}
"#));
    at.beside(&["build", "grow.hthr", "--stack", "segment", "--out", "grow_seg", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("Native::StackMode::segment"), "{proof}");
    assert!(proof.contains("theorem made: whole.MadeSo(promise, file)"), "{proof}");

    // Verify `Executable.room = 0` directly in the kernel.
    at.write("check_room.hthr", "import proof;\n\ntheorem zero_room: Proof::whole.file().room = 0 { Refl() }\n");
    at.beside(&["check", "check_room.hthr"]);

    // Verify `readelf -lW` shows the dedicated `PF_R` `.rodata` segment and the zero-file-byte
    // BSS stack at `0x0e00000000` disjoint from `later_start` (`0x10_0000_0000`).
    let readelf = Command::new("readelf").args(["-lW"]).arg(at.0.join("grow_seg")).output().unwrap();
    assert!(readelf.status.success(), "readelf failed: {}", String::from_utf8_lossy(&readelf.stderr));
    let listing = String::from_utf8(readelf.stdout).unwrap();
    assert!(listing.lines().any(|l| l.contains("LOAD") && !l.contains("0x000000 ") && l.contains(" R ") && !l.contains(" R E ") && !l.contains(" RW ")), "missing PF_R .rodata LOAD:\n{listing}");
    let stack_line = listing.lines().find(|l| l.contains("LOAD") && l.contains("0x0000000e00000000")).expect("readelf missing 0x0e00000000 LOAD");
    assert!(stack_line.contains("0x000000") && stack_line.contains(" RW ") && !stack_line.contains("RWE"), "{stack_line}");

    let elf = fs::read(at.0.join("grow_seg")).unwrap();
    let u16_at = |at: usize| u16::from_le_bytes(elf[at..at + 2].try_into().unwrap());
    let u32_at = |at: usize| u32::from_le_bytes(elf[at..at + 4].try_into().unwrap());
    let u64_at = |at: usize| u64::from_le_bytes(elf[at..at + 8].try_into().unwrap());
    let (phoff, phentsize, phnum) = (usize::try_from(u64_at(32)).unwrap(), usize::from(u16_at(54)), usize::from(u16_at(56)));
    let stack_memsz = (0..phnum)
        .filter_map(|i| {
            let b = phoff + i * phentsize;
            (u32_at(b) == 1 && u64_at(b + 16) == 0x0e_0000_0000).then(|| {
                assert_eq!((u32_at(b + 4), u64_at(b + 8), u64_at(b + 32)), (6, 0, 0));
                u64_at(b + 40)
            })
        })
        .next()
        .expect("missing BSS stack PT_LOAD");
    assert!(stack_memsz >= 4096 && stack_memsz % 4096 == 0, "bad stack memsz: {stack_memsz:#x}");
    assert!(0x0e_0000_0000 + stack_memsz < 0x10_0000_0000, "stack segment must stay below later_start = 0x10_0000_0000");

    // Exercise both small and large inputs (forcing `Growing` `mmap` heap expansion across multiple pages),
    // both normally and under `ulimit -s 64`.
    let sum_sq = |n: u64| -> u64 { (0..n).map(|i| i * i).sum() };
    let big = "a".repeat(20_000);
    for (args, n) in [(&["hello", "world"][..], 10u64), (&[big.as_str()][..], 20_000u64)] {
        let expected = format!("{}\n", sum_sq(n));
        let out = Command::new(at.0.join("grow_seg")).args(args).output().unwrap();
        assert_eq!((out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap()), (Some(0), expected.clone(), String::new()));
        let limited = Command::new("env")
            .current_dir(&at.0)
            .args(["-i", "sh", "-c", &format!("ulimit -s 64 && exec ./grow_seg {}", args.join(" "))])
            .output()
            .unwrap();
        assert_eq!((limited.status.code(), String::from_utf8(limited.stdout).unwrap(), String::from_utf8(limited.stderr).unwrap()), (Some(0), expected, String::new()));
    }

    // Also confirm the output-only `whole.keeps_less(keeps_on_linux(...))` proof path builds and checks with `--stack segment`.
    at.write("only_out.hthr", &format!("{WITH_VECTOR}{}", r#"fn main(out: &mut Output) {
    let mut all := RoomVec::new<u64>();
    for i in (8: u64) { all.push(i + 1); }
    let _ := write_number(&mut out, all[7]);
}
"#));
    at.beside(&["build", "only_out.hthr", "--stack", "segment", "--out", "only_out", "--proof", "only_out_proof.hthr"]);
    at.beside(&["check", "only_out_proof.hthr"]);
    assert!(at.read("only_out_proof.hthr").contains("Native::StackMode::segment"));
    let out = Command::new(at.0.join("only_out")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"8"[..], &b""[..]));
}

/// `--pie` works with `RoomVec` (`Growing` `mmap` heap), both with the default system stack and
/// composed with `--stack segment`, producing proved `MadePieSo` certificates and executing heap
/// growth cleanly under `ulimit -s 64`.
#[test]
fn static_pie_works_with_growing_heap_and_segment_stack() {
    let at = Place::new("pie-growing");
    at.write("grow.hthr", &format!("{WITH_VECTOR}{}", r#"fn squares(n: u64) → RoomVec<u64> {
    let mut all := RoomVec::new<u64>();
    for i in n { all.push(i * i); }
    all
}

fn sum_of(all: RoomVec<u64>) → u64 {
    let mut total: u64 := 0;
    for i in all.len { total := total + all[i]; }
    total
}

fn main(args: List<List<u8>>, out: &mut Output) → Result<Unit, Error> {
    let mut count: u64 := 0;
    for a in args { count := count + BitVec::of_nat(a.len()); }
    let all := squares(count);
    write_number(&mut out, sum_of(all))?;
    out.write(b"\n")
}
"#));

    // 1. `--pie` (system stack) + `MadePieSo` proof.
    at.beside(&["build", "grow.hthr", "--pie", "--out", "grow_pie", "--proof", "proof_pie.hthr"]);
    at.beside(&["check", "proof_pie.hthr"]);
    let proof_pie = at.read("proof_pie.hthr");
    assert!(proof_pie.contains("theorem passes: whole.pie_passes(file) = true"), "{proof_pie}");
    assert!(proof_pie.contains("theorem made: whole.MadePieSo(promise, file)"), "{proof_pie}");

    // 2. `--pie --stack segment` + `MadePieSo` proof + `pie_file().room = 0`.
    at.beside(&["build", "grow.hthr", "--pie", "--stack", "segment", "--out", "grow_pie_seg", "--proof", "proof_pie_seg.hthr"]);
    at.beside(&["check", "proof_pie_seg.hthr"]);
    let proof_seg = at.read("proof_pie_seg.hthr");
    assert!(proof_seg.contains("Native::StackMode::segment"), "{proof_seg}");
    assert!(proof_seg.contains("theorem made: whole.MadePieSo(promise, file)"), "{proof_seg}");
    at.write("check_pie_seg_room.hthr", "import proof_pie_seg;\n\ntheorem zero_room: Proof::whole.pie_file().room = 0 { Refl() }\n");
    at.beside(&["check", "check_pie_seg_room.hthr"]);

    // Verify `readelf -h -lW -dW` on both binaries.
    for (bin, expect_seg_stack) in [("grow_pie", false), ("grow_pie_seg", true)] {
        let p = at.0.join(bin);
        let h = String::from_utf8(Command::new("readelf").args(["-h"]).arg(&p).output().unwrap().stdout).unwrap();
        assert!(h.contains("Type:") && h.contains("DYN") && h.contains("0x1000"), "{bin}:\n{h}");
        let d = String::from_utf8(Command::new("readelf").args(["-dW"]).arg(&p).output().unwrap().stdout).unwrap();
        assert!(d.contains("FLAGS_1") && d.contains("PIE") && d.contains("(NULL)"), "{bin}:\n{d}");
        let l = String::from_utf8(Command::new("readelf").args(["-lW"]).arg(&p).output().unwrap().stdout).unwrap();
        assert!(l.lines().any(|line| line.contains("LOAD") && line.contains("0x001000 0x0000000000001000") && line.contains(" R E ")), "{bin}:\n{l}");
        assert!(l.lines().any(|line| line.contains("LOAD") && !line.contains("0x000000 ") && line.contains(" R ") && !line.contains(" R E ") && !line.contains(" RW ")), "{bin} missing PF_R .rodata LOAD:\n{l}");
        assert!(!l.contains("INTERP"), "{bin}:\n{l}");
        let has_stack_seg = l.lines().any(|line| {
            line.contains("LOAD")
                && line.contains("0x0000000010000000")
                && line.contains("0x000000")
                && line.contains(" RW ")
                && !line.contains("RWE")
        });
        assert_eq!(has_stack_seg, expect_seg_stack, "{bin}:\n{l}");
    }

    // Run both on small and large inputs (forcing multi-page `mmap` heap growth), and run
    // `grow_pie_seg` under `ulimit -s 64`.
    let sum_sq = |n: u64| -> u64 { (0..n).map(|i| i * i).sum() };
    let big = "a".repeat(20_000);
    for (args, n) in [(&["hello", "world"][..], 10u64), (&[big.as_str()][..], 20_000u64)] {
        let expected = format!("{}\n", sum_sq(n));
        for bin in ["grow_pie", "grow_pie_seg"] {
            let out = Command::new(at.0.join(bin)).args(args).output().unwrap();
            assert_eq!(
                (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap()),
                (Some(0), expected.clone(), String::new()),
                "{bin} n={n}",
            );
        }
        let limited = Command::new("env")
            .current_dir(&at.0)
            .args(["-i", "sh", "-c", &format!("ulimit -s 64 && exec ./grow_pie_seg {}", args.join(" "))])
            .output()
            .unwrap();
        assert_eq!(
            (limited.status.code(), String::from_utf8(limited.stdout).unwrap(), String::from_utf8(limited.stderr).unwrap()),
            (Some(0), expected, String::new()),
            "grow_pie_seg ulimit -s 64 n={n}",
        );
    }

    // Also confirm the output-only `AllOrOutOfMemory` / `keeps_less` path with `--pie --stack segment`.
    at.write("only_out.hthr", &format!("{WITH_VECTOR}{}", r#"fn main(out: &mut Output) {
    let mut all := RoomVec::new<u64>();
    for i in (8: u64) { all.push(i + 1); }
    let _ := write_number(&mut out, all[7]);
}
"#));
    at.beside(&["build", "only_out.hthr", "--pie", "--stack", "segment", "--out", "only_out_pie", "--proof", "only_out_pie_proof.hthr"]);
    at.beside(&["check", "only_out_pie_proof.hthr"]);
    assert!(at.read("only_out_pie_proof.hthr").contains("theorem made: whole.MadePieSo(promise, file)"));
    let out = Command::new(at.0.join("only_out_pie")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"8"[..], &b""[..]));
}


