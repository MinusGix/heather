//! Programs that open files.
mod place;
use place::{Place, ROOT};
use std::{fs, os::unix::process::CommandExt, process::{Command, Stdio}};

/// Three files by their names, of which one isn't there. The disk has one page, so one of them is open at a time.
const SHOWS: &str = r#"import std::std;
import std::world::disk;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;

fn print_file<R: Read, D: Files<R>>(disk: &mut D, name: Text, out: &mut Output) → Result<Unit, CopyError> {
    let mut file := disk.open(name).map_err(CopyError::reading)?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    copied
}

fn main(out: &mut Output, disk: &mut StandardDisk, errors: &mut Errors) → u8 {
    let mut status: u8 := 0;
    for i in (3: u64) {
        let name := if i = 0 { b"roses" } else { if i = 1 { b"lilies" } else { b"violets" } };
        match print_file(&mut disk, name, &mut out) {
            Ok(_) => {},
            Err(CopyError::reading(why)) => {
                let _ := errors.write(b"no ");
                let _ := errors.write(name);
                let _ := errors.write(b"\n");
                status := BitVec::resize(why.number, 8);
            },
            Err(CopyError::writing(_)) => {
                return 1;
            },
        }
    }
    status
}
"#;

#[test]
fn a_program_shows_files_by_their_names() {
    let at = Place::new("shows");
    at.write("shows.hthr", SHOWS);
    at.beside(&["build", "shows.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let roses: String = (0..2000).map(|i| format!("rose {i}\n")).collect();
    at.write("roses", &roses);
    at.write("violets", "Violets are blue.\n");
    let start = |to: Stdio| Command::new(at.0.join("shows")).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
    let out = start(Stdio::piped());
    assert_eq!((out.status.code(), String::from_utf8_lossy(&out.stdout), &*out.stderr), (Some(2), format!("{roses}Violets are blue.\n").into(), &b"no lilies\n"[..]));
    // A directory can be opened, and not read.
    fs::create_dir(at.0.join("lilies")).unwrap();
    assert_eq!(start(Stdio::piped()).status.code(), Some(21));
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(start(full.into()).status.code(), Some(1));

    // One that isn't closed, and two at once.
    let start = &SHOWS[..SHOWS.find("fn print_file").unwrap()];
    for (second, closes) in [("0", ""), ("match disk.open(b\"roses\") { Ok(_) => 0, Err(_) => 7 }", "disk.close(file);")] {
        at.write("open.hthr", &format!("{start}fn main(out: &mut Output, disk: &mut StandardDisk) → u8 {{
    match disk.open(b\"violets\") {{
        Ok(opened) => {{
            let mut file := opened;
            let second: u8 := {second};
            let _ := copy(&mut file, &mut out);
            {closes}
            second
        }},
        Err(_) => 1,
    }}
}}\n"));
        let (good, said) = at.heather(&["build", "open.hthr"]);
        assert!(!good && said.contains("Are two files open at once, or is one not closed?"), "{said}");
    }
}

/// The names come from Linux, as many in one call as fit.
#[test]
fn a_program_lists_a_folder() {
    let at = Place::new("ls");
    at.write("ls.hthr", &fs::read_to_string(format!("{ROOT}/examples/world/ls.hthr")).unwrap());
    at.beside(&["build", "ls.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let ls = |name: &str| {
        let out = Command::new(at.0.join("ls")).arg0("ls").arg(name).current_dir(&at.0).output().unwrap();
        let mut names: Vec<String> = String::from_utf8(out.stdout).unwrap().lines().map(str::to_owned).collect();
        names.sort();
        (out.status.code().unwrap(), names, String::from_utf8(out.stderr).unwrap())
    };
    fs::create_dir_all(at.0.join("poems/old")).unwrap();
    for name in ["rose", "lily", ".hidden"] { at.write(&format!("poems/{name}"), "") }
    assert_eq!(ls("poems"), (0, vec!["lily".into(), "old/".into(), "rose".into()], String::new()));
    // These need more than one call: an entry of such a name takes more than 200 bytes.
    let many: Vec<String> = (1000..2000).map(|i| format!("{i}{}", "x".repeat(200))).collect();
    for name in &many { at.write(&format!("poems/old/{name}"), "") }
    assert_eq!(ls("poems/old"), (0, many, String::new()));
    assert_eq!(ls("lilies"), (1, vec![], "ls: no such file\n".into()));
}

/// The example as it stands, with its theorems.
#[test]
fn a_program_finds_the_lines_with_a_word() {
    let at = Place::new("hgrep");
    at.write("hgrep.hthr", &fs::read_to_string(format!("{ROOT}/examples/world/hgrep.hthr")).unwrap());
    at.beside(&["build", "hgrep.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let hgrep = |args: &[&str], to: Stdio| {
        let out = Command::new(at.0.join("hgrep")).arg0("hgrep").args(args).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
        (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    let found = |word: &str, text: &str| {
        at.write("text", text);
        hgrep(&[word, "text"], Stdio::piped())
    };
    // The lines of many pages. Their lengths go through all from 0 to 200, so that a page ends at each place of a line.
    let lines: Vec<String> = (0..5000).map(|i| format!("{}{}{}\n", "-".repeat(i * 7 % 201), if i % 3 == 0 { "rose" } else { "ros" }, i)).collect();
    let roses: String = lines.iter().filter(|l| l.contains("rose")).cloned().collect();
    assert_eq!(found("rose", &lines.concat()), (0, roses, String::new()));
    assert_eq!(found("rose1", "a rose\n"), (1, String::new(), String::new()));
    assert_eq!(found("rose", ""), (1, String::new(), String::new()));
    // The last line needs no newline and gets one, and each line has the empty word.
    assert_eq!(found("rose", "is\na rose"), (0, "a rose\n".into(), String::new()));
    assert_eq!(found("", "\n\nis"), (0, "\n\nis\n".into(), String::new()));
    // A line may have 16 MiB with its newline, and no more. It is read in many parts.
    let line = |size: usize| format!("rose\n{}rose\n", "-".repeat(size - 5));
    for size in [4096, 4097, (1 << 16) + 1, 1 << 24] {
        let (status, lines, said) = found("rose", &line(size));
        assert!(status == 0 && lines == line(size) && said.is_empty(), "{size}: {status} {said}");
    }
    assert_eq!(found("rose", &line((1 << 24) + 1)), (2, "rose\n".into(), "hgrep: text: line too long\n".into()));
    // Of several files each line says where it is from. One that isn't there doesn't stop it.
    at.write("one", "a rose\nis\n");
    at.write("two", "no rose");
    let several = |names: &[&str]| hgrep(&[&["rose"], names].concat(), Stdio::piped());
    assert_eq!(several(&["one", "two", "one"]), (0, "one:a rose\ntwo:no rose\none:a rose\n".into(), String::new()));
    assert_eq!(several(&["one", "lilies", "two"]), (2, "one:a rose\ntwo:no rose\n".into(), "hgrep: lilies: no such file\n".into()));
    assert_eq!(hgrep(&["rose", "lilies"], Stdio::piped()), (2, String::new(), "hgrep: lilies: no such file\n".into()));
    assert_eq!(hgrep(&["rose"], Stdio::piped()), (2, String::new(), "usage: hgrep WORD FILE...\n".into()));
    // A folder, and those in it. Linux gives the names in any order. A link isn't followed, so one to a folder around it is no circle.
    fs::create_dir_all(at.0.join("poems/old/none")).unwrap();
    std::os::unix::fs::symlink("..", at.0.join("poems/old/up")).unwrap();
    at.write("poems/new", "a rose\nis\n");
    at.write("poems/.hidden", "a rose\n");
    // The paths of these need more than one block of memory, and their names more than one call.
    let many: Vec<String> = (1000..3000).map(|i| format!("poems/old/{i}{}", "x".repeat(100))).collect();
    for name in &many { at.write(name, "is\na rose") }
    let sorted = |(status, lines, said): (i32, String, String)| {
        let mut lines: Vec<String> = lines.lines().map(str::to_owned).collect();
        lines.sort();
        (status, lines, said)
    };
    let mut all: Vec<String> = many.iter().map(|name| format!("{name}:a rose")).chain(["poems/new:a rose".into()]).collect();
    all.sort();
    assert_eq!(sorted(several(&["poems"])), (0, all.clone(), String::new()));
    all.insert(0, "one:a rose".into());
    assert_eq!(sorted(several(&["one", "poems/"])), (0, all, String::new()));
    assert_eq!(several(&["poems/old/none"]), (1, String::new(), String::new()));
    // One path too long for Linux doesn't stop it either.
    let inside = "d".repeat(200);
    let half = [inside.as_str(); 12].join("/");
    for folder in ["deep", "half"] { fs::create_dir_all(at.0.join(folder).join(&half)).unwrap() }
    fs::rename(at.0.join("half"), at.0.join("deep").join(&half).join("half")).unwrap();
    at.write("deep/one", "a rose\n");
    let (status, lines, said) = several(&["deep"]);
    assert!(status == 2 && lines == "deep/one:a rose\n" && said.starts_with(&format!("hgrep: deep/{inside}/")) && said.ends_with("/: error 36\n"), "{status} {lines} {said}");
    at.write("text", "a rose\n");
    let full = fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
    assert_eq!(hgrep(&["rose", "text"], full.into()), (2, String::new(), "hgrep: no space left\n".into()));
}

/// `cat a b c`, with nothing in it about machine code, and for any disk and outputs.
const CAT: &str = r#"import std::std;
import std::world::disk;
import std::world::error;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;
import std::world::tell;
import std::world::text;
import std::world::write;

fn print_file<R: Read, D: Files<R>, O: Write>(disk: &mut D, name: Text, out: &mut O) → Result<Unit, CopyError> {
    let mut file := disk.open(name).map_err(CopyError::reading)?;
    let copied := copy(&mut file, &mut out);
    disk.close(file);
    copied
}

fn complain<E: Write>(errors: &mut E, name: Text, why: Error) → Result<Unit, Error> {
    errors.write(b"cat: ")?;
    errors.write(name)?;
    errors.write(b": ")?;
    write_error(&mut errors, why)?;
    errors.write(b"\n")
}

fn main<R: Read, D: Files<R>, O: Write, E: Write>(args: List<Text>, out: &mut O, errors: &mut E, disk: &mut D) → Result<u8, Error> {
    let mut status: u8 := 0;
    for name in args {
        match print_file(&mut disk, name, &mut out) {
            Ok(_) => {},
            Err(CopyError::reading(why)) => {
                complain(&mut errors, name, why)?;
                status := 1;
            },
            Err(CopyError::writing(why)) => {
                return Err(why);
            },
        }
    }
    Ok(status)
}
"#;

#[test]
fn a_program_gets_arguments_and_opens_the_files_with_these_names() {
    let at = Place::new("cat");
    at.write("cat.hthr", CAT);
    at.beside(&["build", "cat.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr", "--deny-axioms"]);
    let roses: String = (0..2000).map(|i| format!("rose {i}\n")).collect();
    at.write("roses", &roses);
    at.write("violets", "Violets are blue.\n");
    let cat = |names: &[&str], to: Stdio| {
        let out = Command::new(at.0.join("cat")).arg0("cat").args(names).current_dir(&at.0).stdout(to).stderr(Stdio::piped()).output().unwrap();
        (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap())
    };
    assert_eq!(cat(&[], Stdio::piped()), (0, String::new(), String::new()));
    assert_eq!(cat(&["roses", "violets", "roses"], Stdio::piped()), (0, format!("{roses}Violets are blue.\n{roses}"), String::new()));
    // One that can't be read doesn't stop it.
    assert_eq!(cat(&["lilies", ".", "violets"], Stdio::piped()), (1, "Violets are blue.\n".into(), "cat: lilies: no such file\ncat: .: is a directory\n".into()));
    // If the output takes no more, there is no use in going on. It is seen when a page is full, or at the end.
    let full = || Stdio::from(fs::OpenOptions::new().write(true).open("/dev/full").unwrap());
    assert_eq!(cat(&["roses", "lilies"], full()), (1, String::new(), "cat: no space left\n".into()));
    assert_eq!(cat(&["violets", "lilies"], full()), (1, String::new(), "cat: lilies: no such file\ncat: no space left\n".into()));
}
