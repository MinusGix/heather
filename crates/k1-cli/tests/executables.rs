//! Programs that `heather build` makes without a linker: their output, input, arguments and status, and what is
//! refused. What they do is proved. These check what the proof assumes about Linux.
mod place;
use place::{IMPORTS, Place};
use std::{fs, os::{fd::OwnedFd, unix::{net::UnixDatagram, process::CommandExt}}, process::{Command, Stdio}};

/// The types of a function say which way it goes, and the output says which way
/// it went.
const PRINTS: &str = r#"import std::std;
import std::world::output;

fn greet<F: Send>(out: &mut F, loud: Bool) { let _ := out.send(if loud { b"HELLO\n" } else { b"hello\n" }); }

fn dots(out: &mut Output) { for _ in b"abc" { let _ := out.send(b"."); } }

fn main(errors: &mut Errors, out: &mut Output) → u8 {
    dots(&mut out);
    greet(&mut out, true);
    greet(&mut errors, false);
    match out.send(b"end\n") {
        Answer::did(n) => if n == 4 { BitVec::resize(n + 196, 8) } else { 2 },
        Answer::interrupted => 1,
        Answer::failed(why) => BitVec::resize(why.number, 8),
    }
}
"#;

fn assert_page_separated_elf(elf: &[u8], expect_rodata: bool) {
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    let u16_at = |at| u16::from_le_bytes(elf[at..at + 2].try_into().unwrap());
    let u32_at = |at| u32::from_le_bytes(elf[at..at + 4].try_into().unwrap());
    let u64_at = |at| u64::from_le_bytes(elf[at..at + 8].try_into().unwrap());
    assert_eq!(&elf[..4], b"\x7fELF");
    assert_eq!(u64_at(24), 0x40_1000, "e_entry should be page-aligned at 0x401000");
    let phoff = usize::try_from(u64_at(32)).unwrap();
    let phentsize = usize::from(u16_at(54));
    let phnum = usize::from(u16_at(56));
    assert_eq!((phoff, phentsize), (64, 56));
    let min_phdrs = 3 + usize::from(expect_rodata);
    assert!(phnum >= min_phdrs, "expected at least {min_phdrs} phdrs (expect_rodata={expect_rodata}), got {phnum}");
    let phdr = |i: usize| {
        let base = phoff + i * phentsize;
        (u32_at(base), u32_at(base + 4), u64_at(base + 8), u64_at(base + 16), u64_at(base + 32), u64_at(base + 40), u64_at(base + 48))
    };
    // phdr[0]: PT_GNU_STACK RW (non-executable)
    assert_eq!(phdr(0), (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0));
    // phdr[1]: PF_R read-only ELF header segment at p_offset = 0, p_vaddr = 0x400000
    let header_len = (64 + phnum * 56) as u64;
    assert_eq!(phdr(1), (PT_LOAD, PF_R, 0, 0x40_0000, header_len, header_len, 4096));
    // phdr[2]: PF_R | PF_X executable code segment at p_offset = 0x1000, p_vaddr = 0x401000
    let (c_type, c_flags, c_off, c_vaddr, c_filesz, c_memsz, c_align) = phdr(2);
    assert_eq!((c_type, c_flags, c_off, c_vaddr, c_align), (PT_LOAD, PF_R | PF_X, 0x1000, 0x40_1000, 4096));
    assert!(c_filesz > 0 && c_filesz == c_memsz);
    // Optional phdr[3]: dedicated PF_R read-only `.rodata` segment iff constants are non-empty.
    let bss_start = if expect_rodata {
        let ro_off = (0x1000 + c_filesz).next_multiple_of(4096);
        let ro_vaddr = 0x40_0000 + ro_off;
        let (r_type, r_flags, r_off, r_vaddr, r_filesz, r_memsz, r_align) = phdr(3);
        assert_eq!((r_type, r_flags, r_off, r_vaddr, r_align), (PT_LOAD, PF_R, ro_off, ro_vaddr, 4096));
        assert!(r_filesz > 0 && r_filesz == r_memsz, "bad .rodata sizes: filesz={r_filesz}, memsz={r_memsz}");
        4
    } else {
        3
    };
    // Every PT_LOAD has page-aligned p_offset and p_vaddr, and honors W^X; any remaining LOADs are RW BSS.
    for i in 1..phnum {
        let (p_type, p_flags, p_off, p_vaddr, p_filesz, _, p_align) = phdr(i);
        assert_eq!(p_type, PT_LOAD);
        assert_eq!(p_off % 4096, 0, "phdr[{i}] p_offset {p_off:#x} not page-aligned");
        assert_eq!(p_vaddr % 4096, 0, "phdr[{i}] p_vaddr {p_vaddr:#x} not page-aligned");
        assert_eq!(p_align, 4096);
        assert_ne!(p_flags & (PF_W | PF_X), PF_W | PF_X, "phdr[{i}] violates W^X");
        if i >= bss_start {
            assert_eq!((p_flags, p_filesz), (PF_R | PF_W, 0), "unexpected non-BSS phdr[{i}] after code/rodata");
        }
    }
}

#[test]
fn a_main_becomes_a_program_without_a_linker() {
    let at = Place::new("program");
    at.write("prints.hthr", PRINTS);
    let said = at.beside(&["build", "prints.hthr", "--proof", "proof.hthr"]);
    // The first build after a change of the compiler also says that it checks the compiler.
    assert!(said.contains("Proved: when Linux starts the program, ") && said.contains("\nwrote prints, proof.hthr\n"), "{said}");
    assert_page_separated_elf(&fs::read(at.0.join("prints")).unwrap(), true);
    let start = |to: Stdio| Command::new(at.0.join("prints")).env_clear().stdout(to).stderr(Stdio::piped()).output().unwrap();
    let out = start(Stdio::piped());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(200), &b"...HELLO\nend\n"[..], &b"hello\n"[..]));
    // The answer of Linux decides, and here it says that there is no room.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(start(full.into()).status.code(), Some(28));
    // The proof is about these bytes, from the first instruction to the exit status.
    at.beside(&["check", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("theorem made: whole.Made(main, file)"), "{proof}");
    at.write("wrong.hthr", &proof.replacen("\\x7f\\x45", "\\x7f\\x46", 1));
    let (good, said) = at.heather(&["check", "wrong.hthr"]);
    assert!(!good, "{said}");
}

/// Parts of a buffer, and `send_all`, which is two loops.
const SENDS: &str = r#"import std::std;
import std::world::linux;
import std::world::output;

fn main(out: &mut Output, errors: &mut Errors) → u8 {
    let t := b"Hello\n";
    let n := errors.call(t);
    let _ := errors.call(t.drop((n - 3).to_nat()));
    let _ := errors.call(t.drop((n - 5).to_nat()).take((n - 5).to_nat()));
    let _ := errors.call(t.drop((n + 1).to_nat()));
    let _ := errors.call(t.take((n + 1).to_nat()));
    match File::send_all(&mut out, b"TEXT") {
        Ok(_) => 0,
        Err(why) => BitVec::resize(why.number, 8),
    }
}
"#;

#[test]
fn a_text_is_sent_to_its_end_or_the_program_knows_why() {
    let at = Place::new("sends");
    let text: String = (0..60).map(|i| format!("line {i:02} of a longer text\n")).collect();
    at.write("sends.hthr", &SENDS.replace("TEXT", &text.replace('\n', "\\n")));
    at.beside(&["build", "sends.hthr"]);
    let out = Command::new(at.0.join("sends")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), text.as_bytes(), &b"Hello\nlo\neHello\n"[..]));
    // The file may have one block of 512 or 1024 bytes. So Linux takes a part of the text. The program asks it to
    // take the rest, and the answer to that is the error 27.
    let cut = Command::new("sh").current_dir(&at.0).args(["-c", "trap '' XFSZ; ulimit -f 1; exec ./sends > cut 2> /dev/null"]).status().unwrap();
    let there = at.read("cut");
    assert!(cut.code() == Some(27) && [512, 1024].contains(&there.len()) && text.starts_with(&there), "{cut} {}", there.len());
}

/// A small `cat`, with the page of the input. It ends with the number of what went wrong.
const PASSES: &str = r#"import std::std;
import std::world::input;
import std::world::linux;
import std::world::output;
import std::world::read;

fn pass<R: Read>(input: &mut R, out: &mut Output) → Result<Unit, Error> {
    for piece in &mut input {
        out.write(piece?)?;
    }
    Ok(())
}

fn main(errors: &mut Errors, input: &mut Input<File<StandardInput>>, out: &mut Output) → u8 {
    match pass(&mut input, &mut out) {
        Ok(_) => 0,
        Err(why) => {
            let _ := errors.write(b"it stopped\n");
            BitVec::resize(why.number, 8)
        },
    }
}
"#;

#[test]
fn a_program_reads_its_input_to_the_end() {
    let at = Place::new("reads");
    at.write("passes.hthr", PASSES);
    at.beside(&["build", "passes.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    assert_page_separated_elf(&fs::read(at.0.join("passes")).unwrap(), true);
    let start = |program: &str, input: Stdio| Command::new(at.0.join(program)).stdin(input).output().unwrap();
    // One byte, exactly a page, one more, and several pages.
    for size in [0, 1, 4096, 4097, 50_000] {
        let text: Vec<u8> = (0..size).map(|i: u32| (i * i % 251) as u8).collect();
        fs::write(at.0.join("text"), &text).unwrap();
        let out = start("passes", fs::File::open(at.0.join("text")).unwrap().into());
        assert!(out.status.code() == Some(0) && out.stdout == text && out.stderr.is_empty(), "{size}: {}", out.status);
    }
    // Linux can't read a directory like a file. That is the error 21.
    let out = start("passes", fs::File::open(&at.0).unwrap().into());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(21), &b""[..], &b"it stopped\n"[..]));
    // Nor is there room on this device. That is the error 28, and the loop is left.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("passes")).stdin(fs::File::open(at.0.join("text")).unwrap()).stdout(full).output().unwrap();
    assert_eq!((out.status.code(), &*out.stderr), (Some(28), &b"it stopped\n"[..]));
    // Pieces come as they are written, and not when there is a whole page.
    let slow = Command::new("sh").current_dir(&at.0).args(["-c", "(printf one; sleep 0.2; printf two) | ./passes"]).output().unwrap();
    assert_eq!((slow.status.code(), &*slow.stdout), (Some(0), &b"onetwo"[..]));
    // Any `R: Read` will do, and nothing else is needed.
    at.write("lines.hthr", "import std::std;\nimport std::word;\nimport std::world::read;\n\nfn main<R: Read>(input: &mut R) → u8 {\n    let mut n: u64 := 0;\n    for piece in &mut input {\n        match piece {\n            Ok(t) => { for b in t { if b = 10 { n := n + 1; } } },\n            Err(_) => {},\n        }\n    }\n    BitVec::resize(n, 8)\n}\n");
    at.beside(&["build", "lines.hthr"]);
    fs::write(at.0.join("text"), "a line\n".repeat(1234)).unwrap();
    assert_eq!(start("lines", fs::File::open(at.0.join("text")).unwrap().into()).status.code(), Some(1234 % 256));
}

/// Prints each argument on a line of its own.
const SAYS: &str = r#"import std::std;
import std::world::error;
import std::world::output;
import std::world::text;

fn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {
    for a in args {
        out.write(a)?;
        out.write(b"\n")?;
    }
    Ok(())
}
"#;

#[test]
fn a_program_takes_its_arguments_apart() {
    let at = Place::new("apart");
    at.write("copies.hthr", "import std::std;
import std::world::error;
import std::world::output;
import std::world::text;

fn main(args: List<Text>, out: &mut Output) → Result<u8, Error> {
    match args {
        [from, to] => {
            out.write(from)?;
            out.write(b\" to \")?;
            out.write(to)?;
            Ok(0)
        },
        [name] => {
            out.write(name)?;
            Ok(1)
        },
        _ => Ok(2),
    }
}
");
    at.beside(&["build", "copies.hthr"]);
    for (args, status, said) in [(&["a", "bc"][..], 0, "a to bc"), (&["", ""], 0, " to "), (&["a"], 1, "a"), (&[], 2, ""), (&["a", "b", "c"], 2, "")] {
        let out = Command::new(at.0.join("copies")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(status), said), "{args:?}");
    }
    // The rest can be gone through, as a pattern names it or as `drop` gives it.
    at.write("rest.hthr", "import std::world;

fn main<O: Write>(args: List<Text>, out: &mut O) → Result<u8, Error> {
    match args {
        [word, ..names] => {
            for name in names {
                out.write(word)?;
                out.write(name)?;
            }
            for name in args.drop(2) { out.write(name)?; }
            Ok(0)
        },
        _ => Ok(2),
    }
}
");
    at.beside(&["build", "rest.hthr"]);
    for (args, status, said) in [(&["-", "a", "bc", ""][..], 0, "-a-bc-bc"), (&["-", "a"], 0, "-a"), (&["-"], 0, ""), (&[], 2, "")] {
        let out = Command::new(at.0.join("rest")).args(args).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(status), said), "{args:?}");
    }
}

#[test]
fn a_program_gets_its_arguments() {
    let at = Place::new("arguments");
    at.write("says.hthr", SAYS);
    at.beside(&["build", "says.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    let long = "x".repeat(100_000);
    let many: Vec<_> = (0..3000).map(|i| i.to_string()).collect();
    // The texts lie in any order for the program, and nobody says where the last one ends.
    let cases: [&[&str]; 5] = [&[], &["a", "bc", "", "three words", "\u{e4}\n", ""], &["", "", ""], &[&long, "short"], &many.iter().map(String::as_str).collect::<Vec<_>>()];
    for args in cases {
        for clear in [false, true] {
            let mut says = Command::new(at.0.join("says"));
            if clear { says.env_clear(); }
            let out = says.args(args).output().unwrap();
            assert!(out.status.success() && out.stdout == args.iter().map(|a| format!("{a}\n")).collect::<String>().into_bytes(), "{} arguments: {}", args.len(), out.status);
        }
    }
    // One line about a full disk, and not one for each argument: after the first trouble nothing more is written.
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("says")).args(["a", "b"]).stdout(full).output().unwrap();
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(1), format!("{}: no space left\n", at.0.join("says").display()).into()));
    // With all else that a program can get, in another order, and for any types. Its own memory comes first in the call then.
    let imports = SAYS.split("fn main").next().unwrap().trim_end();
    at.write("all.hthr", &format!("{imports}
import std::world::read;
import std::world::copy;
import std::world::write;

fn main<R: Read, O: Write, E: Write>(errors: &mut E, input: &mut R, args: List<Text>, out: &mut O) → u8 {{
    for a in args {{ let _ := errors.write(a); }}
    let _ := copy(&mut input, &mut out);
    BitVec::of_nat(args.len())
}}
"));
    at.beside(&["build", "all.hthr"]);
    at.write("text", "from the input\n");
    let out = Command::new(at.0.join("all")).args(["one", "two"]).stdin(fs::File::open(at.0.join("text")).unwrap()).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(2), &b"from the input\n"[..], &b"onetwo"[..]));
}

/// Linux allows `execve(path, {NULL}, envp)` (`argc == 0`): no program name and no arguments.
#[test]
fn a_program_runs_with_empty_argv_argc_zero() {
    let at = Place::new("argc_zero");
    // Reads `args: List<Text>` and writes their count and contents to `out: &mut Output`.
    at.write("count_args.hthr", r#"import std::std;
import std::word;
import std::world::output;
import std::world::tell;
import std::world::text;

fn main(args: List<Text>, out: &mut Output) → u8 {
    let _ := write_number(&mut out, BitVec::of_nat(args.len()));
    let _ := out.write(b":");
    for a in args {
        let _ := out.write(a);
        let _ := out.write(b"|");
    }
    let _ := out.write(b"\n");
    BitVec::of_nat(args.len())
}
"#);
    // Returns `Result<u8, Error>` so an `Err` formats the program's name on stderr.
    at.write("fails_args.hthr", r#"import std::std;
import std::word;
import std::world::error;
import std::world::output;
import std::world::text;

fn main(args: List<Text>) → Result<u8, Error> {
    match args {
        [] => Err(Error { number: 2 }),
        _ => Ok(BitVec::of_nat(args.len())),
    }
}
"#);
    at.beside(&["build", "count_args.hthr", "--proof", "count_proof.hthr"]);
    at.beside(&["check", "count_proof.hthr"]);
    at.beside(&["build", "fails_args.hthr", "--proof", "fails_proof.hthr"]);
    at.beside(&["check", "fails_proof.hthr"]);

    // Sanity check with ordinary non-empty `argv`.
    let out = Command::new(at.0.join("count_args")).args(["a", "bc"]).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(2), &b"2:a|bc|\n"[..], &b""[..]));
    let out = Command::new(at.0.join("fails_args")).arg0("fails_args").output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(1), &b""[..], &b"fails_args: no such file\n"[..]));

    // Real Linux `execve(bin, {NULL}, envp)` with `argc == 0` (both inherited and empty `envp`).
    at.write("exec_empty.c", r#"#include <stddef.h>
#include <unistd.h>

extern char **environ;

int main(int argc, char **argv) {
    if (argc < 2) return 125;
    char *const empty_argv[] = { NULL };
    char *const empty_envp[] = { NULL };
    execve(argv[1], empty_argv, argc >= 3 ? empty_envp : environ);
    return 126;
}
"#);
    let cc = Command::new("cc").current_dir(&at.0).args(["-std=c99", "-Wall", "-Wextra", "-Werror", "exec_empty.c", "-o", "exec_empty"]).status().unwrap();
    assert!(cc.success(), "cc failed: {cc}");

    for clear in [false, true] {
        let mut run = Command::new(at.0.join("exec_empty"));
        run.arg(at.0.join("count_args"));
        if clear { run.arg("clear"); }
        let out = run.output().unwrap();
        assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"0:\n"[..], &b""[..]), "count_args clear={clear}");

        let mut run = Command::new(at.0.join("exec_empty"));
        run.arg(at.0.join("fails_args"));
        if clear { run.arg("clear"); }
        let out = run.output().unwrap();
        assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(1), &b""[..], &b": no such file\n"[..]), "fails_args clear={clear}");
    }
}

/// An `Err` that `main` returns is a line on the errors, and the status 1.
#[test]
fn a_program_says_what_went_wrong() {
    let at = Place::new("fails");
    let imports = "import std::std;\nimport std::word;\nimport std::world::error;\nimport std::world::output;\nimport std::world::text;\n\n";
    at.write("says.hthr", &format!("{imports}fn main(out: &mut Output) → Result<Unit, Error> {{ out.write(b\"Hello!\\n\") }}\n"));
    at.beside(&["build", "says.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    let says = |out: Stdio| Command::new(at.0.join("says")).stdout(out).output().unwrap();
    let out = says(Stdio::piped());
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(0), &b"Hello!\n"[..], &b""[..]));
    let out = says(fs::OpenOptions::new().write(true).open("/dev/full").unwrap().into());
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stderr)), (Some(1), format!("{}: no space left\n", at.0.join("says").display()).into()));
    // The number of an error can be any word, and it is written without zeros in front. Here `main` has a status and `errors` too.
    at.write("numbers.hthr", &format!("{imports}fn main(args: List<Text>, errors: &mut Errors) → Result<u8, Error> {{
    let mut n: u64 := 0;
    for a in args {{ n := n * 10 + (BitVec::of_nat(a.len()): u64); }}
    if n = 7 {{ Ok(7) }} else {{ Err(Error {{ number: n - 1 }}) }}
}}\n"));
    at.beside(&["build", "numbers.hthr"]);
    for (lengths, status, line) in [(&[7][..], 7, ""), (&[], 1, "error 18446744073709551615\n"), (&[1], 1, "impossible answer\n"), (&[3], 1, "no such file\n"), (&[3, 3], 1, "broken pipe\n"), (&[8], 1, "error 7\n"), (&[1, 0, 0, 2], 1, "error 1001\n")] {
        let out = Command::new(at.0.join("numbers")).arg0("numbers").args(lengths.iter().map(|&n| "x".repeat(n))).output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(status), &*(if line.is_empty() { String::new() } else { format!("numbers: {line}") })));
    }
}

#[test]
fn a_program_chooses_its_status_for_an_error() {
    let at = Place::new("failed");
    let says = "import std::std;\nimport std::word;\nimport std::world::error;\nimport std::world::output;\nimport std::world::text;\n
fn main(out: &mut Output) → Result<Unit, Error> { out.write(b\"Hello!\\n\") }\n\n";
    // What a program has under `main::` for itself is its own matter.
    at.write("says.hthr", &format!("{says}namespace main {{\n    fn failed() → u8 {{ 2 }}\n\n    fn twice(n: u8) → u8 {{ n + n }}\n\n    fn greeting() → Text {{ b\"Hello!\" }}\n}}\n"));
    at.beside(&["build", "says.hthr"]);
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    let out = Command::new(at.0.join("says")).arg0("says").stdout(full).output().unwrap();
    assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(2), "says: no space left\n"));
    for (more, why) in [
        ("fn main::fialed() → u8 { 2 }", "nothing asks for `main::fialed`\nThe exit status for an `Err` is 1, or what `fn main::failed() → u8` gives"),
        ("fn main::failed() → u64 { 2 }", "`main::failed` takes nothing and gives a `u8`"),
    ] {
        at.write("other.hthr", &format!("{says}{more}\n"));
        let (good, said) = at.heather(&["build", "other.hthr"]);
        assert!(!good && said.contains(why), "{said}");
    }
}

/// What a program writes waits in a page, and at the end the rest goes out. A socket for messages gets one for each call of
/// Linux.
#[test]
fn the_output_of_a_program_waits_in_a_page() {
    let at = Place::new("paged");
    at.write("marks.hthr", r#"import std::world;

// Each piece of the input with a mark behind it, then the arguments, and how many bytes there were.
fn main(args: List<Text>, input: &mut impl Read, out: &mut impl Write) → Result<Unit, Error> {
    let mut n: u64 := 0;
    for piece in &mut input {
        let t := piece?;
        n := n + BitVec::of_nat(t.len());
        out.write(t)?;
        out.write(b"|")?;
    }
    for a in args { out.write(f"{a}\n")?; }
    out.write(f"{n} bytes\n")
}
"#);
    at.write("hello.hthr", "import std::world;\n\nfn main<W: Write>(out: &mut W) { let _ := out.write(b\"Hello!\\n\"); }\n");
    at.beside(&["build", "marks.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    assert_page_separated_elf(&fs::read(at.0.join("marks")).unwrap(), true);
    at.beside(&["build", "hello.hthr"]);
    // Here nothing comes from outside. The kernel could run it to see what it gives, and that would take too long.
    at.write("many.hthr", r#"import std::world;

fn main(out: &mut impl Write) → Result<Unit, Error> {
    let mut i: u64 := 0;
    while i < 3000 {
        out.write(b"Hello!\n")?;
        i := i + 1;
    }
    Ok(())
}
"#);
    at.beside(&["build", "many.hthr"]);
    let out = Command::new(at.0.join("many")).output().unwrap();
    assert_eq!((out.status.code(), out.stdout), (Some(0), b"Hello!\n".repeat(3000)));
    at.write("roses", &"a rose is a rose\n".repeat(9000));
    let marks = |to: Stdio| {
        let mut run = Command::new(at.0.join("marks"));
        run.arg0("marks").args(["one", "", "two"]).stdin(fs::File::open(at.0.join("roses")).unwrap()).stdout(to).stderr(Stdio::piped());
        run
    };
    let (here, there) = UnixDatagram::pair().unwrap();
    here.set_read_timeout(Some(std::time::Duration::from_secs(60))).unwrap();
    let mut child = marks(OwnedFd::from(there).into()).spawn().unwrap();
    let text = fs::read(at.0.join("roses")).unwrap();
    let whole = [text.chunks(1 << 16).flat_map(|piece| [piece, b"|"].concat()).collect(), b"one\n\ntwo\n153000 bytes\n".to_vec()].concat();
    let mut sent: Vec<Vec<u8>> = Vec::new();
    while sent.concat().len() < whole.len() {
        let mut message = vec![0; 2 * 4096];
        let size = here.recv(&mut message).unwrap();
        sent.push(message[..size].to_vec());
    }
    assert!(child.wait().unwrap().success());
    assert_eq!(sent, whole.chunks(4096).map(<[u8]>::to_vec).collect::<Vec<_>>());
    // Trouble with what waited is told, also if `main` doesn't look at it.
    let full = || fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    for mut run in [marks(full().into()), { let mut run = Command::new(at.0.join("hello")); run.arg0("marks").stdout(full()); run }] {
        let out = run.output().unwrap();
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(1), "marks: no space left\n"));
    }
    let out = Command::new(at.0.join("hello")).output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout), (Some(0), &b"Hello!\n"[..]));
}

/// A name that no `import` takes.
#[test]
fn a_file_can_be_called_like_a_word_of_the_language() {
    let at = Place::new("names");
    for name in ["by", "match", "two words"] {
        at.write(&format!("{name}.hthr"), "import std::word;\nfn main() → u8 { 7 }\n");
        at.beside(&["build", &format!("{name}.hthr")]);
        assert_eq!(Command::new(at.0.join(name)).status().unwrap().code(), Some(7));
    }
    let (good, said) = at.heather(&["build", "by.hthr", "--proof", "p.hthr"]);
    assert!(!good && said.contains("it needs a name that `import` takes"), "{said}");
}

#[test]
fn a_main_that_no_program_can_start_is_refused_with_the_reason() {
    let at = Place::new("mains");
    let again = "fn again(out: &mut Output, n: u64) → Unit decreases n.to_nat() { if n = 0 { () } else { let _ := out.send(b\".\"); again(&mut out, n - 1) } }\nfn again::native → Native(again) { by read }\nregister native again::native;\n";
    for (before, main, args, why) in [
        ("", "fn main(n: u64) {}", &[][..], "a program has nothing to pass for `n: u64`. It has `args: List<Text>`, and it can lend `input: &mut Input<File<StandardInput>>`, `disk: &mut StandardDisk`, `disk: &mut SplitDisk`, `out: &mut Output`, `errors: &mut Errors` and `memory: &mut Growing`"),
        ("import std::world::split_disk;\n", "fn main(a: &mut SplitDisk, b: &mut SplitDisk) {}", &[], "it takes `&mut SplitDisk` twice"),
        ("import std::world::split_disk;\nimport std::world::disk;\n", "fn main(a: &mut SplitDisk, b: &mut StandardDisk) {}", &[], "it takes two disks"),
        ("import std::world::split_disk;\nimport std::world::read;\n", "fn main<R: Read>(a: &mut R, b: &mut SplitDisk) {}", &[], "it takes an input and a disk"),
        ("", "fn main(a: &mut Output, b: &mut Output) { let _ := a.send(b\"a\"); }", &[], "it takes `&mut Output` twice"),
        ("import std::world::text;\n", "fn main(a: List<Text>, b: List<Text>) {}", &[], "it takes a `List<Text>` twice"),
        ("import std::world::read;\n", "fn main<R: Read>(a: &mut R, b: &mut R) { let _ := a.next(); }", &[], "it takes `&mut Input<File<StandardInput>>` twice"),
        ("", "fn main() → u64 { 42 }", &[], "it returns `u64`. A program can return its exit status, a `u8`, or a `Result<Unit, Error>` or `Result<u8, Error>`"),
        (again, "fn main(out: &mut Output) { again(&mut out, 5) }", &["--stack", "segment"], "cannot size a fixed stack segment"),
        ("", "fn other(n: u64) → u64 { n }", &[], "f.hthr has no `fn main`"),
        // Not that there is no `main`.
        ("", "fn main() → u8 { 42 as u8 }", &[], "expected"),
        ("", "fn main() {}", &["--obj", "f.o"], "--obj is for an object file, and no function is exported"),
        ("", "fn f(n: u64) → u64 { n }", &["--export", "f", "--out", "f"], "--out is for a program"),
        ("", "fn f(out: &mut Output) { let _ := out.send(b\"a\"); }", &["--export", "f", "--obj", "f.o"], "only a program can lend it `out: &mut Output`"),
        ("", "fn main() {}", &["--out", "f.hthr"], "overwrite"),
    ] {
        at.write("f.hthr", &format!("{IMPORTS}import std::std;\nimport std::world::output;\nimport native::native::{{ Native }};\nimport native::lent;\n{before}{main}\n"));
        let (good, said) = at.heather(&[&["build", "f.hthr"], args].concat());
        assert!(!good && said.contains(why), "{main}\n{said}");
    }
}

#[test]
fn wrong_requests_are_refused() {
    let at = Place::new("requests");
    let source = format!("{IMPORTS}fn more(n: Nat) → Nat {{ Succ(n) }}\nfn inc(x: u8) → u8 {{ x + 1 }}\nfn double(x: u8) → u8 {{ x + x }}\nspec fn next(x: u8) → u8 {{ x + 1 }}\nfn calls(x: u8) → u8 {{ next(x) }}\nfn unused(xs: List<Nat>, x: u8) → u8 {{ x }}\nfn assumes(x: u8, h: 1 < 2) → u8 {{ x }}\nfn small(x: u8, h: next(x) < 9) → u8 {{ x }}\n");
    at.write("axiom.hthr", &format!("{IMPORTS}axiom trusted: Nat;\nfn inc(x: u8) → u8 {{ x + 1 }}\n"));
    at.write("f.hthr", &source);
    at.write("f.o", "saved");
    for (args, why) in [
        (&["--export", "more", "--obj", "f.o"][..], "Use a word, such as `u64`"),
        (&["--export", "next", "--obj", "f.o"], "cannot compile next: `read` can't make code for `next`: it is a `spec fn`, which is only for proofs"),
        (&["--export", "calls", "--obj", "f.o"], "cannot compile calls: `read` can't make code for `next`: it is a `spec fn`, which is only for proofs"),
        (&["--export", "unused", "--obj", "f.o"], "a call can't pass `xs: List<Nat>`, and it says nothing about the other arguments"),
        (&["--export", "assumes", "--obj", "f.o"], "a call can't pass `h: 1 < 2`, and it says nothing about the other arguments"),
        (&["--export", "double", "--obj", "f.o"], "C has another meaning for this name"),
        (&["--export", "ince", "--obj", "f.o"], "Did you mean `inc`?"),
        (&["--export", "inc", "--obj", "f.o", "--header", "f.o"], "distinct"),
        (&["--export", "inc", "--obj", "f.hthr"], "overwrite"),
    ] {
        let (good, said) = at.heather(&[&["build", "f.hthr"], args].concat());
        assert!(!good && said.contains(why), "{args:?}\n{said}");
    }
    let (good, said) = at.heather(&["build", "axiom.hthr", "--export", "inc", "--obj", "f.o"]);
    assert!(!good && said.contains("axiom.hthr has the axiom `trusted`"), "{said}");
    // It shows every error, and counts no file that isn't there.
    at.write("wrong.hthr", &format!("{IMPORTS}fn inc(x: u8) → u8 {{ true }}\nfn dec(x: u8) → u8 {{ false }}\n"));
    let (good, said) = at.heather(&["build", "wrong.hthr", "--export", "inc", "--obj", "f.o"]);
    assert!(!good && said.matches(": error: ").count() == 2 && said.trim_end().ends_with("\n2 errors in 1 file"), "{said}");
    // A precondition may mention a `spec fn`.
    let (good, said) = at.heather(&["build", "f.hthr", "--export", "small", "--obj", "small.o"]);
    assert!(good, "{said}");
    // Whatever goes wrong, the files that are there stay.
    assert_eq!((at.read("f.hthr"), at.read("f.o")), (source, "saved".into()));
}

/// `--stack segment` places the call stack in a dedicated zero-file-byte `PF_R | PF_W` BSS `PT_LOAD`
/// segment at `0x0e00000000` with a large unmapped guard gap below it, switches `RSP` in `_start`
/// after reading kernel `argv`, and proves `Executable.room = 0` so `RLIMIT_STACK` is never needed
/// for program frames.
#[test]
fn segment_stack_runs_under_small_ulimit_s_with_args_and_disk() {
    let at = Place::new("stack-segment");
    at.write("app.hthr", r#"import std::std;
import std::world;
import std::world::disk;
import std::world::files;
import std::world::copy;

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut impl Write) → Result<Unit, Error> {
    for a in args {
        out.write(f"arg:{a}\n")?;
    }
    let mut file := disk.open(b"note.txt")?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    match copied {
        Ok(_) => Ok(()),
        Err(CopyError::reading(why)) => Err(why),
        Err(CopyError::writing(why)) => Err(why),
    }
}
"#);
    at.write("note.txt", "from disk under segment stack\n");

    // Build with `--stack segment` and verify the standalone proof.
    at.beside(&["build", "app.hthr", "--stack", "segment", "--out", "app_seg", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("Native::StackMode::segment"), "{proof}");
    assert!(proof.contains("theorem made: whole.Made(main, file)"), "{proof}");

    // Prove directly in the kernel that `Executable.room = 0` (vacuous `RLIMIT_STACK` requirement).
    at.write("check_room.hthr", "import proof;\n\ntheorem zero_room: Proof::whole.file().room = 0 { Refl() }\n");
    at.beside(&["check", "check_room.hthr"]);

    // Tampering with the proof (switching stack mode or corrupting a byte) must be rejected.
    at.write("wrong_mode.hthr", &proof.replacen("Native::StackMode::segment", "Native::StackMode::system", 1));
    let (good, said) = at.heather(&["check", "wrong_mode.hthr"]);
    assert!(!good, "switching stack mode in proof should fail:\n{said}");
    at.write("wrong_byte.hthr", &proof.replacen("\\x7f\\x45", "\\x7f\\x46", 1));
    let (good, said) = at.heather(&["check", "wrong_byte.hthr"]);
    assert!(!good, "corrupting ELF magic in proof should fail:\n{said}");

    // Verify raw ELF program headers: W^X, page separation, PF_R .rodata, and BSS stack at 0x0e00000000.
    let seg_elf = fs::read(at.0.join("app_seg")).unwrap();
    assert_page_separated_elf(&seg_elf, true);
    let u16_at = |elf: &[u8], at: usize| u16::from_le_bytes(elf[at..at + 2].try_into().unwrap());
    let u32_at = |elf: &[u8], at: usize| u32::from_le_bytes(elf[at..at + 4].try_into().unwrap());
    let u64_at = |elf: &[u8], at: usize| u64::from_le_bytes(elf[at..at + 8].try_into().unwrap());
    let phdrs = |elf: &[u8]| {
        let phoff = usize::try_from(u64_at(elf, 32)).unwrap();
        let phentsize = usize::from(u16_at(elf, 54));
        let phnum = usize::from(u16_at(elf, 56));
        (0..phnum)
            .map(|i| {
                let b = phoff + i * phentsize;
                (u32_at(elf, b), u32_at(elf, b + 4), u64_at(elf, b + 8), u64_at(elf, b + 16), u64_at(elf, b + 32), u64_at(elf, b + 40), u64_at(elf, b + 48))
            })
            .collect::<Vec<_>>()
    };
    let seg_phdrs = phdrs(&seg_elf);
    let stack_phdr = seg_phdrs.iter().copied().find(|p| p.3 == 0x0e_0000_0000).expect("missing BSS stack PT_LOAD at 0x0e00000000");
    // PT_LOAD = 1, PF_R | PF_W = 6, p_offset = 0, p_vaddr = 0x0e00000000, p_filesz = 0, p_memsz >= 4096 page-aligned
    assert_eq!((stack_phdr.0, stack_phdr.1, stack_phdr.2, stack_phdr.3, stack_phdr.4, stack_phdr.6), (1, 6, 0, 0x0e_0000_0000, 0, 4096));
    assert!(stack_phdr.5 >= 4096 && stack_phdr.5 % 4096 == 0, "bad stack memsz: {:#x}", stack_phdr.5);
    assert!(stack_phdr.3 + stack_phdr.5 < 0x10_0000_0000, "stack segment must sit below Growing mmap heap at 0x1000000000");
    // Large unmapped guard gap directly below 0x0e00000000 (> 23 GiB after room_at + room <= 0x0810000000).
    let highest_below = seg_phdrs.iter().filter(|p| p.0 == 1 && p.3 < 0x0e_0000_0000).map(|p| p.3 + p.5).max().unwrap();
    assert!(highest_below <= 0x08_1000_0000, "expected >23 GiB unmapped guard gap below stack segment, got highest end {highest_below:#x}");

    // Also inspect via `readelf -lW`.
    let readelf = Command::new("readelf").args(["-lW"]).arg(at.0.join("app_seg")).output().unwrap();
    assert!(readelf.status.success(), "readelf failed: {}", String::from_utf8_lossy(&readelf.stderr));
    let listing = String::from_utf8(readelf.stdout).unwrap();
    assert!(listing.lines().any(|l| l.contains("GNU_STACK") && l.contains("RW") && !l.contains("RWE")), "{listing}");
    assert!(listing.lines().any(|l| l.contains("LOAD") && l.contains("0x0000000000400000") && l.contains(" R ")), "{listing}");
    assert!(listing.lines().any(|l| l.contains("LOAD") && l.contains("0x0000000000401000") && l.contains(" R E ")), "{listing}");
    let stack_line = listing.lines().find(|l| l.contains("LOAD") && l.contains("0x0000000e00000000")).expect("readelf missing 0x0e00000000 LOAD");
    assert!(stack_line.contains("0x000000") && stack_line.contains(" RW ") && !stack_line.contains("RWE"), "{stack_line}");

    // Execute normally and under tiny `ulimit -s` (64 KiB and 16 KiB) with real arguments + disk I/O.
    let expected = "arg:alpha\narg:\narg:beta gamma\nfrom disk under segment stack\n";
    let normal = Command::new(at.0.join("app_seg")).current_dir(&at.0).args(["alpha", "", "beta gamma"]).output().unwrap();
    assert_eq!((normal.status.code(), String::from_utf8(normal.stdout).unwrap(), String::from_utf8(normal.stderr).unwrap()), (Some(0), expected.into(), String::new()));
    for kb in [64, 16] {
        let limited = Command::new("env")
            .current_dir(&at.0)
            .args(["-i", "sh", "-c", &format!("ulimit -s {kb} && exec ./app_seg alpha '' 'beta gamma'")])
            .output()
            .unwrap();
        assert_eq!(
            (limited.status.code(), String::from_utf8(limited.stdout).unwrap(), String::from_utf8(limited.stderr).unwrap()),
            (Some(0), expected.into(), String::new()),
            "failed under ulimit -s {kb}",
        );
    }

    // Default (`--stack` omitted) and `--stack system` are byte-identical, distinct from `--stack segment`,
    // and have no `0x0e00000000` stack segment (also checks cache key separation).
    at.beside(&["build", "app.hthr", "--out", "app_default"]);
    at.beside(&["build", "app.hthr", "--stack", "system", "--out", "app_sys"]);
    let default_elf = fs::read(at.0.join("app_default")).unwrap();
    let sys_elf = fs::read(at.0.join("app_sys")).unwrap();
    assert_eq!(default_elf, sys_elf, "omitted --stack and --stack system must be byte-identical");
    assert_ne!(sys_elf, seg_elf, "--stack system and --stack segment must not collide in cache");
    assert!(phdrs(&sys_elf).iter().all(|p| p.3 != 0x0e_0000_0000), "--stack system must not emit 0x0e00000000 segment");

    // CLI rejections: invalid stack mode and `--stack` combined with `--export`.
    let (good, said) = at.heather(&["build", "app.hthr", "--stack", "bogus"]);
    assert!(!good && said.contains("unknown --stack `bogus`"), "{said}");
    at.write("lib.hthr", &format!("{IMPORTS}fn inc(x: u8) → u8 {{ x + 1 }}\n"));
    let (good, said) = at.heather(&["build", "lib.hthr", "--export", "inc", "--obj", "lib.o", "--stack", "segment"]);
    assert!(!good && said.contains("--stack is for a program"), "{said}");
}

fn assert_static_pie_elf(elf: &[u8], expect_rodata: bool, expected_bss_vaddrs: &[u64]) -> Option<(u64, u64)> {
    const ET_DYN: u16 = 3;
    const PT_LOAD: u32 = 1;
    const PT_DYNAMIC: u32 = 2;
    const PT_INTERP: u32 = 3;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;
    const DT_NULL: u64 = 0;
    const DT_FLAGS_1: u64 = 0x6fff_fffb;
    const DF_1_PIE: u64 = 0x0800_0000;

    let u16_at = |at| u16::from_le_bytes(elf[at..at + 2].try_into().unwrap());
    let u32_at = |at| u32::from_le_bytes(elf[at..at + 4].try_into().unwrap());
    let u64_at = |at| u64::from_le_bytes(elf[at..at + 8].try_into().unwrap());

    assert_eq!(&elf[..4], b"\x7fELF");
    assert_eq!(u16_at(16), ET_DYN, "e_type must be ET_DYN (3) for static PIE");
    assert_eq!(u64_at(24), 0x1000, "e_entry must be 0x1000 for static PIE");
    let phoff = usize::try_from(u64_at(32)).unwrap();
    let phentsize = usize::from(u16_at(54));
    let phnum = usize::from(u16_at(56));
    assert_eq!((phoff, phentsize), (64, 56));
    let ro_count = usize::from(expect_rodata);
    assert_eq!(
        phnum,
        4 + ro_count + expected_bss_vaddrs.len(),
        "expected GNU_STACK + DYNAMIC + hdr LOAD + code LOAD + {ro_count} rodata LOAD + {} BSS LOADs",
        expected_bss_vaddrs.len(),
    );

    let phdr = |i: usize| {
        let base = phoff + i * phentsize;
        (u32_at(base), u32_at(base + 4), u64_at(base + 8), u64_at(base + 16), u64_at(base + 32), u64_at(base + 40), u64_at(base + 48))
    };
    // phdr[0]: PT_GNU_STACK RW (non-executable)
    assert_eq!(phdr(0), (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0));
    // phdr[1]: PT_DYNAMIC PF_R pointing at the 32-byte Elf64_Dyn table immediately after phdrs
    let dyn_off = (64 + phnum * 56) as u64;
    assert_eq!(phdr(1), (PT_DYNAMIC, PF_R, dyn_off, dyn_off, 32, 32, 8));
    let dyn_at = usize::try_from(dyn_off).unwrap();
    assert_eq!((u64_at(dyn_at), u64_at(dyn_at + 8)), (DT_FLAGS_1, DF_1_PIE), "missing DT_FLAGS_1 = DF_1_PIE");
    assert_eq!((u64_at(dyn_at + 16), u64_at(dyn_at + 24)), (DT_NULL, 0), "missing DT_NULL terminator");
    // phdr[2]: PF_R header PT_LOAD at p_offset = 0, p_vaddr = 0
    let hdr_len = dyn_off + 32;
    assert_eq!(phdr(2), (PT_LOAD, PF_R, 0, 0, hdr_len, hdr_len, 4096));
    // phdr[3]: PF_R | PF_X executable code PT_LOAD at p_offset = 0x1000, p_vaddr = 0x1000
    let (c_type, c_flags, c_off, c_vaddr, c_filesz, c_memsz, c_align) = phdr(3);
    assert_eq!((c_type, c_flags, c_off, c_vaddr, c_align), (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 4096));
    assert!(c_filesz > 0 && c_filesz == c_memsz);

    // Optional phdr[4]: dedicated PF_R `.rodata` PT_LOAD iff constants are non-empty.
    let rodata = if expect_rodata {
        let ro_expected = (0x1000 + c_filesz).next_multiple_of(4096);
        let (r_type, r_flags, r_off, r_vaddr, r_filesz, r_memsz, r_align) = phdr(4);
        assert_eq!((r_type, r_flags, r_off, r_vaddr, r_align), (PT_LOAD, PF_R, ro_expected, ro_expected, 4096));
        assert!(r_filesz > 0 && r_filesz == r_memsz, "bad .rodata sizes: filesz={r_filesz}, memsz={r_memsz}");
        Some((r_off, r_vaddr))
    } else {
        None
    };

    // Zero PT_INTERP and W^X clean across all phdrs.
    for i in 0..phnum {
        let (p_type, p_flags, ..) = phdr(i);
        assert_ne!(p_type, PT_INTERP, "static PIE must not have PT_INTERP");
        if p_type == PT_LOAD {
            assert_ne!(p_flags & (PF_W | PF_X), PF_W | PF_X, "phdr[{i}] violates W^X");
        }
    }
    // Check each zero-file-byte BSS PT_LOAD matches expected vaddrs in order.
    let mut bss_vaddrs = Vec::new();
    for i in (4 + ro_count)..phnum {
        let (p_type, p_flags, p_off, p_vaddr, p_filesz, p_memsz, p_align) = phdr(i);
        assert_eq!((p_type, p_flags, p_off, p_filesz, p_align), (PT_LOAD, PF_R | PF_W, 0, 0, 4096));
        assert!(p_memsz > 0 && p_vaddr % 4096 == 0, "bad BSS phdr[{i}]: vaddr={p_vaddr:#x}, memsz={p_memsz:#x}");
        bss_vaddrs.push(p_vaddr);
    }
    assert_eq!(bss_vaddrs, expected_bss_vaddrs);
    rodata
}

fn assert_pie_external_tools(path: &std::path::Path) {
    let file_out = Command::new("file").arg(path).output().unwrap();
    assert!(file_out.status.success(), "file failed: {}", String::from_utf8_lossy(&file_out.stderr));
    let file_desc = String::from_utf8(file_out.stdout).unwrap();
    assert!(
        file_desc.contains("pie executable") && file_desc.contains("static-pie linked") && !file_desc.contains("interpreter"),
        "unexpected `file` output: {file_desc}",
    );

    let ehdr = Command::new("readelf").args(["-h"]).arg(path).output().unwrap();
    assert!(ehdr.status.success(), "readelf -h failed: {}", String::from_utf8_lossy(&ehdr.stderr));
    let ehdr_s = String::from_utf8(ehdr.stdout).unwrap();
    assert!(ehdr_s.contains("Type:") && ehdr_s.contains("DYN"), "{ehdr_s}");
    assert!(ehdr_s.contains("Entry point address:") && ehdr_s.contains("0x1000"), "{ehdr_s}");

    let phdrs = Command::new("readelf").args(["-lW"]).arg(path).output().unwrap();
    assert!(phdrs.status.success(), "readelf -lW failed: {}", String::from_utf8_lossy(&phdrs.stderr));
    let phdrs_s = String::from_utf8(phdrs.stdout).unwrap();
    assert!(phdrs_s.lines().any(|l| l.contains("GNU_STACK") && l.contains("RW") && !l.contains("RWE")), "{phdrs_s}");
    assert!(phdrs_s.lines().any(|l| l.contains("DYNAMIC") && l.contains(" R ")), "{phdrs_s}");
    assert!(phdrs_s.lines().any(|l| l.contains("LOAD") && l.contains("0x000000 0x0000000000000000") && l.contains(" R ")), "{phdrs_s}");
    assert!(phdrs_s.lines().any(|l| l.contains("LOAD") && l.contains("0x001000 0x0000000000001000") && l.contains(" R E ")), "{phdrs_s}");
    assert!(!phdrs_s.contains("INTERP"), "static PIE must have no INTERP:\n{phdrs_s}");

    let dyn_out = Command::new("readelf").args(["-dW"]).arg(path).output().unwrap();
    assert!(dyn_out.status.success(), "readelf -dW failed: {}", String::from_utf8_lossy(&dyn_out.stderr));
    let dyn_s = String::from_utf8(dyn_out.stdout).unwrap();
    assert!(dyn_s.contains("FLAGS_1") && dyn_s.contains("PIE"), "{dyn_s}");
    assert!(dyn_s.contains("(NULL)"), "{dyn_s}");

    let rel_out = Command::new("readelf").args(["-rW"]).arg(path).output().unwrap();
    assert!(rel_out.status.success(), "readelf -rW failed: {}", String::from_utf8_lossy(&rel_out.stderr));
    let rel_s = String::from_utf8(rel_out.stdout).unwrap();
    assert!(rel_s.contains("no relocations"), "static PIE should have zero relocations:\n{rel_s}");
}

/// `--pie` emits zero-relocation static PIE (`ET_DYN` + `DF_1_PIE`, no `PT_INTERP`) across 0-BSS,
/// 1-BSS, and 2-BSS + args + disk shapes, composes orthogonally with `--stack segment`, proves
/// `MadePie` for arbitrary valid page-aligned ASLR load bias, and rejects tampering.
#[test]
fn static_pie_executables_cover_all_bss_shapes_and_segment_stack() {
    let at = Place::new("static-pie");

    // 1. 0-BSS (`Output` + `Errors`).
    at.write("prints.hthr", PRINTS);
    at.beside(&["build", "prints.hthr", "--pie", "--out", "prints_pie", "--proof", "proof0.hthr"]);
    at.beside(&["check", "proof0.hthr"]);
    let proof0 = at.read("proof0.hthr");
    assert!(proof0.contains("theorem passes: whole.pie_passes(file) = true"), "{proof0}");
    assert!(proof0.contains("theorem made: whole.MadePie(main, file)"), "{proof0}");
    at.write("wrong0.hthr", &proof0.replacen("\\x7f\\x45", "\\x7f\\x46", 1));
    let (good, said) = at.heather(&["check", "wrong0.hthr"]);
    assert!(!good, "tampered 0-BSS PIE proof must fail:\n{said}");
    let pie0 = fs::read(at.0.join("prints_pie")).unwrap();
    assert_static_pie_elf(&pie0, true, &[]);
    assert_pie_external_tools(&at.0.join("prints_pie"));
    let out = Command::new(at.0.join("prints_pie")).env_clear().output().unwrap();
    assert_eq!((out.status.code(), &*out.stdout, &*out.stderr), (Some(200), &b"...HELLO\nend\n"[..], &b"hello\n"[..]));
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(Command::new(at.0.join("prints_pie")).env_clear().stdout(full).stderr(Stdio::piped()).output().unwrap().status.code(), Some(28));

    // Cache separation: non-PIE build of the same source must produce ET_EXEC (distinct bytes).
    at.beside(&["build", "prints.hthr", "--out", "prints_exec"]);
    let exec0 = fs::read(at.0.join("prints_exec")).unwrap();
    assert_page_separated_elf(&exec0, true);
    assert_ne!(pie0, exec0, "--pie and non-PIE must not collide in cache");

    // 2. 1-BSS (`Input` + `Output` + `Errors`, 64 KiB BSS at 0x10000000).
    at.write("passes.hthr", PASSES);
    at.beside(&["build", "passes.hthr", "--pie", "--out", "passes_pie", "--proof", "proof1.hthr"]);
    at.beside(&["check", "proof1.hthr"]);
    assert!(at.read("proof1.hthr").contains("theorem made: whole.MadePie(main, file)"));
    assert_static_pie_elf(&fs::read(at.0.join("passes_pie")).unwrap(), true, &[0x1000_0000]);
    assert_pie_external_tools(&at.0.join("passes_pie"));
    let payload: Vec<u8> = (0..50_000u32).map(|i| (i * 37 % 251) as u8).collect();
    fs::write(at.0.join("payload"), &payload).unwrap();
    let out = Command::new(at.0.join("passes_pie")).stdin(fs::File::open(at.0.join("payload")).unwrap()).output().unwrap();
    assert_eq!((out.status.code(), &out.stdout, &*out.stderr), (Some(0), &payload, &b""[..]));

    // 3. 2-BSS + `args` + `StandardDisk` + buffered `Write` (BSS at 0x0ff00000 and 0x10000000).
    at.write("app.hthr", r#"import std::std;
import std::world;
import std::world::disk;
import std::world::files;
import std::world::copy;

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut impl Write) → Result<Unit, Error> {
    for a in args {
        out.write(f"arg:{a}\n")?;
    }
    let mut file := disk.open(b"note.txt")?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    match copied {
        Ok(_) => Ok(()),
        Err(CopyError::reading(why)) => Err(why),
        Err(CopyError::writing(why)) => Err(why),
    }
}
"#);
    at.write("note.txt", "from disk under static PIE\n");
    at.beside(&["build", "app.hthr", "--pie", "--out", "app_pie", "--proof", "proof2.hthr"]);
    at.beside(&["check", "proof2.hthr"]);
    let proof2 = at.read("proof2.hthr");
    assert!(proof2.contains("theorem made: whole.MadePie(main, file)"), "{proof2}");
    at.write("wrong2.hthr", &proof2.replacen("\\x7f\\x45", "\\x7f\\x46", 1));
    let (good, said) = at.heather(&["check", "wrong2.hthr"]);
    assert!(!good, "tampered 2-BSS PIE proof must fail:\n{said}");
    let pie2 = fs::read(at.0.join("app_pie")).unwrap();
    assert_static_pie_elf(&pie2, true, &[0x0ff0_0000, 0x1000_0000]);
    assert_pie_external_tools(&at.0.join("app_pie"));
    let expected = "arg:alpha\narg:\narg:beta gamma\nfrom disk under static PIE\n";
    let out = Command::new(at.0.join("app_pie")).current_dir(&at.0).args(["alpha", "", "beta gamma"]).output().unwrap();
    assert_eq!((out.status.code(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap()), (Some(0), expected.into(), String::new()));
    // Also exercise `_start` fd-reservation under closed stdin (`0<&-`) in static PIE mode.
    let closed = Command::new("sh").current_dir(&at.0).args(["-c", "exec ./app_pie alpha '' 'beta gamma' 0<&-"]).output().unwrap();
    assert_eq!((closed.status.code(), String::from_utf8(closed.stdout).unwrap(), String::from_utf8(closed.stderr).unwrap()), (Some(0), expected.into(), String::new()));

    // 4. Orthogonal composition: `--pie --stack segment` (2-BSS + compact BSS stack at 0x10110000,
    //    1 MiB past the 64 KiB BSS segment at 0x10000000 so Linux `binfmt_elf` `ET_DYN`
    //    `total_mapping_size` stays ~257 MiB under `RLIMIT_AS`).
    at.beside(&["build", "app.hthr", "--pie", "--stack", "segment", "--out", "app_pie_seg", "--proof", "proof_seg.hthr"]);
    at.beside(&["check", "proof_seg.hthr"]);
    let proof_seg = at.read("proof_seg.hthr");
    assert!(proof_seg.contains("Native::StackMode::segment"), "{proof_seg}");
    assert!(proof_seg.contains("theorem made: whole.MadePie(main, file)"), "{proof_seg}");
    at.write("check_pie_room.hthr", "import proof_seg;\n\ntheorem zero_pie_room: Proof::whole.pie_file().room = 0 { Refl() }\n");
    at.beside(&["check", "check_pie_room.hthr"]);
    at.write("wrong_seg.hthr", &proof_seg.replacen("Native::StackMode::segment", "Native::StackMode::system", 1));
    let (good, said) = at.heather(&["check", "wrong_seg.hthr"]);
    assert!(!good, "switching stack mode in PIE proof must fail:\n{said}");
    let pie_seg = fs::read(at.0.join("app_pie_seg")).unwrap();
    assert_ne!(pie_seg, pie2, "--pie --stack segment must not collide with --pie in cache");
    assert_static_pie_elf(&pie_seg, true, &[0x0ff0_0000, 0x1000_0000, 0x1011_0000]);
    assert_pie_external_tools(&at.0.join("app_pie_seg"));
    for kb in [64, 16] {
        let limited = Command::new("env")
            .current_dir(&at.0)
            .args(["-i", "sh", "-c", &format!("ulimit -s {kb} && exec ./app_pie_seg alpha '' 'beta gamma'")])
            .output()
            .unwrap();
        assert_eq!(
            (limited.status.code(), String::from_utf8(limited.stdout).unwrap(), String::from_utf8(limited.stderr).unwrap()),
            (Some(0), expected.into(), String::new()),
            "--pie --stack segment failed under ulimit -s {kb}",
        );
    }

    // 5. CLI rejection: `--pie` combined with `--export`.
    at.write("lib.hthr", &format!("{IMPORTS}fn inc(x: u8) → u8 {{ x + 1 }}\n"));
    let (good, said) = at.heather(&["build", "lib.hthr", "--export", "inc", "--obj", "lib.o", "--pie"]);
    assert!(!good && said.contains("--pie is for a program"), "{said}");
}

/// Real Linux ASLR verification: a Heather `--pie` binary prints `/proc/self/maps` across 5 runs.
/// On every run, the read-only header page (`r--p`), executable code page (`r-xp`), and dedicated
/// read-only `.rodata` page (`r--p`) are loaded at a page-aligned relocated base `hdr != 0x400000`
/// with `code - hdr == 0x1000` and `rodata - hdr == ro_rel`; when Linux ASLR is enabled
/// (`/proc/sys/kernel/randomize_va_space != 0`), at least two distinct load bases occur.
#[test]
fn static_pie_randomizes_load_address_under_linux_aslr() {
    let at = Place::new("pie-aslr");
    at.write("show_maps.hthr", r#"import std::std;
import std::world::disk;
import std::world::files;
import std::world::output;
import std::world::copy;
import std::world::error;

fn main(disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut file := disk.open(b"/proc/self/maps")?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    match copied {
        Ok(_) => Ok(()),
        Err(CopyError::reading(why)) => Err(why),
        Err(CopyError::writing(why)) => Err(why),
    }
}
"#);
    at.beside(&["build", "show_maps.hthr", "--pie", "--out", "show_maps", "--proof", "maps_proof.hthr"]);
    at.beside(&["check", "maps_proof.hthr"]);
    let (ro_off, ro_rel) = assert_static_pie_elf(&fs::read(at.0.join("show_maps")).unwrap(), true, &[0x1000_0000]).unwrap();

    let mut bases = std::collections::BTreeSet::new();
    let mut observed = Vec::new();
    for run_idx in 0..5 {
        let out = Command::new(at.0.join("show_maps")).output().unwrap();
        assert!(out.status.success(), "run {run_idx} failed: {} {}", out.status, String::from_utf8_lossy(&out.stderr));
        let maps = String::from_utf8(out.stdout).unwrap();
        let mut hdr_vaddr: Option<u64> = None;
        let mut code_vaddr: Option<u64> = None;
        let mut rodata_vaddr: Option<u64> = None;
        for line in maps.lines() {
            let cols: Vec<&str> = line.split_whitespace().collect();
            if cols.len() < 6 || !cols[5].ends_with("/show_maps") {
                continue;
            }
            let start_hex = cols[0].split('-').next().unwrap();
            let start = u64::from_str_radix(start_hex, 16).unwrap();
            let perms = cols[1];
            let file_off = u64::from_str_radix(cols[2], 16).unwrap();
            if perms == "r--p" && file_off == 0 {
                hdr_vaddr = Some(start);
            } else if perms == "r-xp" && file_off == 0x1000 {
                code_vaddr = Some(start);
            } else if perms == "r--p" && file_off == ro_off {
                rodata_vaddr = Some(start);
            }
        }
        let hdr = hdr_vaddr.unwrap_or_else(|| panic!("run {run_idx}: missing r--p header mapping in:\n{maps}"));
        let code = code_vaddr.unwrap_or_else(|| panic!("run {run_idx}: missing r-xp code mapping in:\n{maps}"));
        let rodata = rodata_vaddr.unwrap_or_else(|| panic!("run {run_idx}: missing r--p rodata mapping at offset {ro_off:#x} in:\n{maps}"));
        assert_eq!(code - hdr, 0x1000, "run {run_idx}: expected code - hdr == 0x1000, got hdr={hdr:#x} code={code:#x}");
        assert_eq!(rodata - hdr, ro_rel, "run {run_idx}: expected rodata - hdr == {ro_rel:#x}, got hdr={hdr:#x} rodata={rodata:#x}");
        assert_eq!(hdr % 4096, 0, "run {run_idx}: hdr {hdr:#x} not page-aligned");
        assert_ne!(hdr, 0x40_0000, "run {run_idx}: PIE must not load at fixed ET_EXEC 0x400000");
        bases.insert(hdr);
        observed.push((hdr, code, rodata));
    }
    eprintln!("static PIE ASLR bases (hdr, code, rodata): {observed:x?}");
    if let Ok(aslr) = fs::read_to_string("/proc/sys/kernel/randomize_va_space")
        && aslr.trim() != "0"
    {
        assert!(bases.len() >= 2, "Linux ASLR enabled (randomize_va_space={}) but all 5 runs loaded at same base: {observed:x?}", aslr.trim());
    }
}

/// Programs with zero constant bytes omit the `.rodata` `PT_LOAD` segment completely (zero extra
/// phdrs and zero extra pages) in `ET_EXEC`, `--pie`, and `--pie --stack segment` modes.
#[test]
fn zero_constant_executables_omit_rodata_segment() {
    let at = Place::new("no-rodata");
    at.write("seven.hthr", "import std::word;\n\nfn main() → u8 { 7 }\n");

    // 1. ET_EXEC: exactly 3 phdrs (PT_GNU_STACK + PF_R header + PF_R|PF_X code).
    at.beside(&["build", "seven.hthr", "--out", "seven_exec", "--proof", "proof_exec.hthr"]);
    at.beside(&["check", "proof_exec.hthr"]);
    let exec_elf = fs::read(at.0.join("seven_exec")).unwrap();
    assert_page_separated_elf(&exec_elf, false);
    assert_eq!(u16::from_le_bytes(exec_elf[56..58].try_into().unwrap()), 3, "0-constant ET_EXEC must emit exactly 3 phdrs");
    assert_eq!(Command::new(at.0.join("seven_exec")).output().unwrap().status.code(), Some(7));

    // 2. --pie (system stack): exactly 4 phdrs (zero .rodata phdr).
    at.beside(&["build", "seven.hthr", "--pie", "--out", "seven_pie", "--proof", "proof_pie.hthr"]);
    at.beside(&["check", "proof_pie.hthr"]);
    let pie_elf = fs::read(at.0.join("seven_pie")).unwrap();
    assert!(assert_static_pie_elf(&pie_elf, false, &[]).is_none());
    assert_pie_external_tools(&at.0.join("seven_pie"));
    assert_eq!(Command::new(at.0.join("seven_pie")).output().unwrap().status.code(), Some(7));

    // 3. --pie --stack segment: 5 phdrs (zero .rodata phdr, 1 BSS stack at 0x10000000).
    at.beside(&["build", "seven.hthr", "--pie", "--stack", "segment", "--out", "seven_pie_seg", "--proof", "proof_pie_seg.hthr"]);
    at.beside(&["check", "proof_pie_seg.hthr"]);
    let pie_seg_elf = fs::read(at.0.join("seven_pie_seg")).unwrap();
    assert!(assert_static_pie_elf(&pie_seg_elf, false, &[0x1000_0000]).is_none());
    assert_pie_external_tools(&at.0.join("seven_pie_seg"));
    assert_eq!(Command::new(at.0.join("seven_pie_seg")).output().unwrap().status.code(), Some(7));
}

/// Recursive `fn main` (calling a recursive helper, both I/O and pure) builds, runs, and proves
/// in `ET_EXEC` and `--pie` modes under `StackMode::system`, surfaces `stack=system(recursive)` in
/// `--contract` and `--note`, and refuses `--stack segment` with a clear reason.
#[test]
fn recursive_standalone_builds_runs_and_proves() {
    let at = Place::new("recursive");
    at.write("rec.hthr", concat!(
        "import std::core;\n",
        "import std::num::nat;\n",
        "import std::word;\n",
        "import std::world::output;\n",
        "import std::world::tell;\n",
        "\n",
        "fn dots(out: &mut Output, n: u64) → Unit decreases n.to_nat() {\n",
        "    if n = 0 { () } else { let _ := out.send(b\".\"); dots(&mut out, n - 1) }\n",
        "}\n",
        "\n",
        "fn fact(n: u64) → u64 decreases n.to_nat() {\n",
        "    if n = 0 { 1 } else { n * fact(n - 1) }\n",
        "}\n",
        "\n",
        "fn main(out: &mut Output) → u8 {\n",
        "    dots(&mut out, 5);\n",
        "    let _ := out.send(b\" \");\n",
        "    let _ := write_number(&mut out, fact(5));\n",
        "    let _ := out.send(b\"\\n\");\n",
        "    0\n",
        "}\n",
    ));

    // 1. ET_EXEC + --proof + --contract + --note.
    at.beside(&[
        "build", "rec.hthr", "--out", "rec_exec",
        "--proof", "proof_exec.hthr", "--contract", "rec.contract.txt", "--note",
    ]);
    at.beside(&["check", "proof_exec.hthr"]);
    let exec_out = Command::new(at.0.join("rec_exec")).output().unwrap();
    assert_eq!((exec_out.status.code(), &*exec_out.stdout, &*exec_out.stderr), (Some(0), &b"..... 120\n"[..], &b""[..]));
    let contract = at.read("rec.contract.txt");
    assert!(contract.contains("recursive"), "expected recursive stack clause in contract:\n{contract}");
    let proof_exec = at.read("proof_exec.hthr");
    assert!(proof_exec.contains("theorem made: whole.MadeWithNotes(main, notes, file)"), "{proof_exec}");
    let exec_bytes = fs::read(at.0.join("rec_exec")).unwrap();
    assert!(exec_bytes.windows(b"stack=system(recursive)".len()).any(|w| w == b"stack=system(recursive)"));

    // 2. --pie + --proof + --note.
    at.beside(&[
        "build", "rec.hthr", "--pie", "--out", "rec_pie",
        "--proof", "proof_pie.hthr", "--note",
    ]);
    at.beside(&["check", "proof_pie.hthr"]);
    let pie_out = Command::new(at.0.join("rec_pie")).output().unwrap();
    assert_eq!((pie_out.status.code(), &*pie_out.stdout, &*pie_out.stderr), (Some(0), &b"..... 120\n"[..], &b""[..]));
    let proof_pie = at.read("proof_pie.hthr");
    assert!(proof_pie.contains("theorem made: whole.MadePieWithNotes(main, notes, file)"), "{proof_pie}");

    // 3. --pie --stack segment is refused clearly.
    let (good, said) = at.heather(&["build", "rec.hthr", "--pie", "--stack", "segment", "--out", "rec_seg"]);
    assert!(!good && said.contains("cannot size a fixed stack segment"), "{said}");
}
