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
        if enough { enough := all.push(&mut memory, BitVec::ofNat(a.len())); }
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
    let tries: u64 = profile["jobs"].as_array().unwrap().iter().flat_map(|job| job["phases"].as_array().unwrap()).filter(|p| p[0] == "open the library").map(|p| p[2].as_u64().unwrap()).sum();
    assert!(tries <= 2, "{tries}");
    let proof = at.read("proof.hthr");
    // It does what the source says, or Linux refused.
    for part in ["Ends_on(there.ks, there.at_,", "theorem made: whole.MadeSo(promise, file)"] { assert!(proof.contains(part), "{part}") }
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
    // Its proof has the promise in the words of the source.
    assert!(at.read("proof.hthr").contains("AllOrOutOfMemory("));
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

/// The same with the vector of the library, whose items are a list. It is compiled as a `RawVec`, and the promise is about this
/// `main`. The proof says so by itself.
#[test]
fn a_program_with_vec_is_compiled_with_room() {
    let at = Place::new("vec");
    at.write("sorted.hthr", &format!("{}{}", WITH_VECTOR.replace("vec::room;", "vec;"), r#"// The even and the odd numbers of the lines, each in a vector of a struct.
struct Sorted { even: Vec<u64>, odd: Vec<u64>, sum: u64 }

fn Sorted::add(self: &mut Sorted, n: u64) {
    if n & 1 = 0 { self.even.push(n); } else { self.odd.push(n); }
    self.sum := self.sum + n;
}

fn all<W: Write>(v: Vec<u64>, out: &mut W) → Result<Unit, Error> {
    for i in v.len() {
        write_number(&mut out, v[i])?;
        out.write(b" ")?;
    }
    out.write(b"\n")
}

fn main(input: &mut Input<File<StandardInput>>, out: &mut Output) → Result<Unit, Error> {
    let mut s := Sorted { even: Vec::new<u64>(), odd: Vec::new<u64>(), sum: 0 };
    let mut now: u64 := 0;
    for piece in &mut input {
        for b in piece? {
            if b = 10 { s.add(now); now := 0; } else { now := now * 10 + (b - 48).resize(64); }
        }
    }
    all(s.even, &mut out)?;
    all(s.odd, &mut out)?;
    write_number(&mut out, s.sum)?;
    out.write(b"\n")
}
"#));
    at.beside(&["build", "sorted.hthr", "--proof", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    for part in ["namespace with_room {", "even: RawVec<u64>, odd: RawVec<u64>", "∨ Native::Owning::InHeap::Too_large(old, words, o)", "(by through: ", "theorem made: whole.MadeSo(promise, file)"] { assert!(proof.contains(part), "{part}") }
    assert!(!proof.contains("import with_room"));
    at.beside(&["check", "--deny-axioms", "proof.hthr"]);
    let run = |input: &str, limit: &str| {
        at.write("in", input);
        let out = Command::new("sh").current_dir(&at.0).args(["-c", &format!("{limit} exec ./sorted < in")]).output().unwrap();
        (out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let expected = |count: u64| {
        let all = |rest: u64| (1..=count).filter(|n| n % 2 == rest).map(|n| format!("{n} ")).collect::<String>();
        format!("{}\n{}\n{}\n", all(0), all(1), count * (count + 1) / 2)
    };
    let lines = |count: u64| (1..=count).map(|n| format!("{n}\n")).collect::<String>();
    for count in [0, 1, 9, 40_000] { assert!(run(&lines(count), "") == (Some(0), expected(count), String::new()), "{count}") }
    assert_eq!(run(&lines(40_000), "ulimit -v 400;"), (Some(71), String::new(), "out of memory\n".into()));
}

/// Nothing is said about `RawVec` to someone who wrote `Vec`.
#[test]
fn what_is_wrong_with_a_vec_is_said_of_a_vec() {
    let at = Place::new("vec-refused");
    for (body, why) in [("BitVec::ofNat(v.itms.len())", "error: unknown field or method `itms` on `Vec`"), ("BitVec::ofNat(v.items.len())", "Its `items`, the list of what is in it, are for proofs")] {
        at.write("items.hthr", &format!("{}fn sum(v: Vec<u64>) → u64 {{ {body} }}\n\nfn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {{\n    let mut v := Vec::new<u64>();\n    for a in args {{ v.push(1); }}\n    write_number(&mut out, sum(v))\n}}\n", WITH_VECTOR.replace("vec::room;", "vec;")));
        let (good, said) = at.heather(&["build", "items.hthr"]);
        assert!(!good && said.contains(why) && !said.contains("RawVec"), "{said}");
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
