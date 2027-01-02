//! Linux executables and objects using linear resources, generic file
//! handles and kernel-checked ownership and lowering proofs.
mod place;
use place::Place;
use std::process::{Command, Stdio};

const CAT_WITH_DEFER: &str = r#"import std::std;
import std::world::disk;
import std::world::files;
import std::world::output;
import std::world::read;
import std::world::copy;

fn print_file<R: Read, D: Files<R>>(disk: &mut D, name: Text, out: &mut Output) → Result<Unit, CopyError> {
    let mut file := disk.open(name).map_err(CopyError::reading)?;
    defer disk.close(file);
    copy(&mut file, &mut out)
}

fn main(args: List<Text>, out: &mut Output, disk: &mut StandardDisk, errors: &mut Errors) → u8 {
    let mut status: u8 := 0;
    for name in args {
        match print_file(&mut disk, name, &mut out) {
            Ok(_) => {},
            Err(CopyError::reading(_)) => {
                let _ := errors.write(b"missing: ");
                let _ := errors.write(name);
                let _ := errors.write(b"\n");
                status := 1;
            },
            Err(CopyError::writing(_)) => {
                return 2;
            },
        }
    }
    status
}
"#;

#[test]
fn cat_with_defer_compiles_proves_and_runs() {
    let at = Place::new("cat-defer");
    at.write("cat_defer.hthr", CAT_WITH_DEFER);
    at.beside(&["build", "cat_defer.hthr", "--proof", "proof.hthr"]);
    at.beside(&["check", "proof.hthr"]);
    at.write("a.txt", "hello\n");
    at.write("b.txt", "world\n");
    let out = Command::new(at.0.join("cat_defer"))
        .args(["a.txt", "nope.txt", "b.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "hello\nworld\n");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "missing: nope.txt\n");

    // The next open needs both the disk and the page returned by the
    // previous reader. Exercise multiple refills and an empty file.
    let page: Vec<u8> = (0..131121).map(|i| (i * 29) as u8).collect();
    std::fs::write(at.0.join("large"), &page).unwrap();
    at.write("empty", "");
    let again = Command::new(at.0.join("cat_defer"))
        .args(["large", "empty", "b.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(again.status.code(), Some(0), "{}", String::from_utf8_lossy(&again.stderr));
    assert!(again.stderr.is_empty());
    assert_eq!(again.stdout, [page.as_slice(), b"world\n"].concat());
}

const COPY_TWO: &str = r#"import std::std;
import std::world::split_disk;
import std::world::output;

fn show_line(file: &mut ReadFile, page: &mut Text, out: &mut Output) → Result<Bool, Error> {
    match file.read_line(&mut page)? {
        None => Ok(false),
        Some(n) => {
            if fits: n.to_nat() <= page.len() { out.write(page.take(n.to_nat()))?; }
            Ok(true)
        },
    }
}

fn interleave(disk: &mut SplitDisk, p1, p2: Text, out: &mut Output) → Result<Unit, Error> {
    let mut a := disk.open_read(p1)?;
    defer disk.close_read(a);
    let mut b := disk.open_read(p2)?;
    defer disk.close_read(b);
    for _ in (65536: u64) {
        let got_a := show_line(&mut a, &mut disk.page, &mut out)?;
        if got_a { out.write(b"\n")?; }
        let got_b := show_line(&mut b, &mut disk.page, &mut out)?;
        if got_b { out.write(b"\n")?; }
        if ! got_a && ! got_b { break; }
    }
    Ok(())
}

fn main(args: List<Text>, out: &mut Output, disk: &mut SplitDisk) → Result<Unit, Error> {
    match args {
        [p1, p2] => interleave(&mut disk, p1, p2, &mut out),
        _ => Err(Error::no_sense),
    }
}
"#;

const NON_LIFO: &str = r#"import std::std;
import std::world::split_disk;
import std::world::output;

fn show_line(file: &mut ReadFile, page: &mut Text, out: &mut Output) → Result<Bool, Error> {
    match file.read_line(&mut page)? {
        None => Ok(false),
        Some(n) => {
            if fits: n.to_nat() <= page.len() { out.write(page.take(n.to_nat()))?; }
            Ok(true)
        },
    }
}

fn main(args: List<Text>, disk: &mut SplitDisk, out: &mut Output) → Result<Unit, Error> {
    match args {
        [p1, p2] => {
            let mut a := disk.open_read(p1)?;
            let mut b := match disk.open_read(p2) {
                Ok(f) => f,
                Err(e) => {
                    disk.close_read(a);
                    return Err(e);
                },
            };
            let _ := match show_line(&mut a, &mut disk.page, &mut out) {
                Ok(v) => v,
                Err(e) => {
                    disk.close_read(a);
                    disk.close_read(b);
                    return Err(e);
                },
            };
            let _ := match out.write(b"|") {
                Ok(_) => (),
                Err(e) => {
                    disk.close_read(a);
                    disk.close_read(b);
                    return Err(e);
                },
            };
            let _ := match show_line(&mut b, &mut disk.page, &mut out) {
                Ok(v) => v,
                Err(e) => {
                    disk.close_read(a);
                    disk.close_read(b);
                    return Err(e);
                },
            };
            // Explicitly close `a` BEFORE `b` (non-LIFO order).
            disk.close_read(a);
            disk.close_read(b);
            out.write(b"\n")
        },
        _ => Err(Error::no_sense),
    }
}
"#;

#[test]
fn copy_two_simultaneous_open_files_with_defer_and_non_lifo() {
    // Part A: `copy_two` opening 2 files simultaneously with `defer disk.close_read(...)`
    let at = Place::new("copy-two");
    at.write("copy_two.hthr", COPY_TWO);
    at.beside(&["build", "copy_two.hthr", "--proof", "proof.hthr", "--contract", "copy_two.contract"]);
    let contract = at.read("copy_two.contract");
    for method in ["open_read", "close_read"] {
        assert!(contract.contains(&format!("[presumed] resource-primitive std::world::split_disk::SplitDisk::{method}")), "{contract}");
    }
    assert!(!contract.contains("[presumed] resource-primitive std::world::split_disk::ReadFile::read_line"), "{contract}");
    let proof = at.read("proof.hthr");
    assert!(
        proof.contains("theorem resource_0: Native::Resource::Bridge::check_part("),
        "expected kernel-checked resource theorem in proof.hthr:\n{proof}"
    );
    at.beside(&["check", "proof.hthr"]);

    at.write("left.txt", "L1\nL2\nL3\n");
    at.write("right.txt", "R1\nR2\n");
    let out = Command::new(at.0.join("copy_two"))
        .args(["left.txt", "right.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "L1\nR1\nL2\nR2\nL3\n");
    assert!(out.stderr.is_empty());

    // Missing second file exercises `?` early-error exit closing `a` via `defer`.
    let err_out = Command::new(at.0.join("copy_two"))
        .args(["left.txt", "missing.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(err_out.status.code(), Some(1));
    assert!(err_out.stdout.is_empty());

    // Part B: Non-LIFO close order (`a` closed before `b`)
    at.write("non_lifo.hthr", NON_LIFO);
    at.beside(&["build", "non_lifo.hthr", "--proof", "non_lifo_proof.hthr"]);
    let nl_proof = at.read("non_lifo_proof.hthr");
    assert!(nl_proof.contains("theorem resource_0: Native::Resource::Bridge::check_part("));
    at.beside(&["check", "non_lifo_proof.hthr"]);

    let nl_out = Command::new(at.0.join("non_lifo"))
        .args(["left.txt", "right.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(nl_out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&nl_out.stdout), "L1|R1\n");
}

#[test]
fn copy_between_buffered_reader_and_writer() {
    let at = Place::new("copy-files");
    at.write("file_copy.hthr", include_str!("../../../examples/world/file_copy.hthr"));
    at.beside(&["build", "file_copy.hthr", "--proof", "proof.hthr", "--contract", "copy.contract", "--note"]);
    at.beside(&["check", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("InFiles::keeps_with_files("));
    assert!(proof.contains("Native::Resource::Compose::ProgChecked(resource_prog)"));
    let contract = at.read("copy.contract");
    for method in ["open_buffered", "close_buffered", "open_write", "close_write"] {
        assert!(contract.contains(&format!("[presumed] resource-primitive std::world::split_disk::SplitDisk::{method}")), "{contract}");
    }
    let notes = at.beside(&["inspect", "file_copy", "--proof", "proof.hthr", "--notes"]);
    assert!(notes.contains("VERIFIED (executable, 0 axioms"), "{notes}");
    let copy = |from: &str, to: &str| Command::new(at.0.join("file_copy"))
        .args([from, to]).current_dir(&at.0).output().unwrap();
    let dest = at.0.join("to");
    let input: Vec<_> = (0..(2 * 65536 + 57)).map(|i| (i * 37) as u8).collect();
    std::fs::write(at.0.join("from"), &input).unwrap();

    // Create a file and stream binary data across more than two pages.
    let copied = copy("from", "to");
    assert_eq!(copied.status.code(), Some(0), "{}", String::from_utf8_lossy(&copied.stderr));
    assert!(copied.stdout.is_empty() && copied.stderr.is_empty());
    assert_eq!(std::fs::read(&dest).unwrap(), input);

    // Neither a failed source open nor an identical name may truncate it.
    assert_eq!(copy("missing", "to").status.code(), Some(1));
    assert_eq!(copy("to", "to").status.code(), Some(1));
    assert_eq!(std::fs::read(&dest).unwrap(), input);
    assert_eq!(copy("from", ".").status.code(), Some(1));

    // Even with no standard descriptors, neither file may become stdin,
    // stdout or stderr. Only creation applies 0666 & ~umask.
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt};
    for mask in 0..8 {
        let close: String = (0..3).filter(|fd| mask & (1 << fd) != 0)
            .map(|fd| format!(" {fd}>&-")).collect();
        let name = format!("new{mask}");
        let cmd = format!("umask 027; exec ./file_copy from {name}{close}");
        let result = Command::new("sh").args(["-c", &cmd]).current_dir(&at.0).output().unwrap();
        assert!(result.status.success(), "{cmd}: {result:?}");
        let path = at.0.join(&name);
        assert_eq!(std::fs::read(&path).unwrap(), input);
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o640);
    }

    // argv consists of raw bytes. Linux's 4096-byte limit includes the zero.
    let raw = std::ffi::OsStr::from_bytes(b"copy-\xff");
    let result = Command::new(at.0.join("file_copy")).arg("from").arg(raw).current_dir(&at.0).output().unwrap();
    assert!(result.status.success(), "{result:?}");
    assert_eq!(std::fs::read(at.0.join(raw)).unwrap(), input);
    let prefix = "./".repeat(2046);
    let fits = format!("{prefix}out");
    let long = format!("{prefix}from");
    assert_eq!(copy("from", &fits).status.code(), Some(0));
    assert_eq!(copy(&fits, "to").status.code(), Some(0));
    assert_eq!(std::fs::read(&dest).unwrap(), input);
    assert_eq!(copy(&long, "to").status.code(), Some(1));
    assert_eq!(copy("to", &long).status.code(), Some(1));
    assert_eq!(std::fs::read(&dest).unwrap(), input);

    // Replace a longer file, then copy an empty file over it.
    at.write("short", "abc");
    std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(0o604)).unwrap();
    assert_eq!(copy("short", "to").status.code(), Some(0));
    assert_eq!(at.read("to"), "abc");
    assert_eq!(dest.metadata().unwrap().permissions().mode() & 0o777, 0o604);
    at.write("empty", "");
    assert_eq!(copy("empty", "to").status.code(), Some(0));
    assert!(std::fs::read(&dest).unwrap().is_empty());

    // A directory can be opened for reading, then fails on read(2).
    assert_eq!(copy(".", "to").status.code(), Some(1));
    if std::path::Path::new("/dev/full").exists() {
        assert_eq!(copy("from", "/dev/full").status.code(), Some(1));
    }
}

#[test]
fn paste_dynamic_files_with_defer_and_drain() {
    let at = Place::new("paste-files");
    at.write("paste.hthr", include_str!("../../../examples/world/paste_files.hthr"));
    at.beside(&["build", "paste.hthr", "--proof", "proof.hthr"]);
    let proof = at.read("proof.hthr");
    assert!(
        proof.contains("theorem resource_0: Native::Resource::Bridge::check_part("),
        "expected kernel-checked resource theorem in paste proof.hthr"
    );
    at.beside(&["check", "proof.hthr"]);

    at.write("a.txt", "a1\na2\n");
    at.write("b.txt", "b1\nb2\nb3\n");
    at.write("c.txt", "c1\n");

    // 3 simultaneously open files with uneven lengths.
    let out = Command::new(at.0.join("paste"))
        .args(["a.txt", "b.txt", "c.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "a1\tb1\tc1\na2\tb2\t\n\tb3\t\n");

    // Two leading empty files, a blank line and a final line without a
    // newline. The all-EOF round must leave no trailing tabs.
    at.write("empty.txt", "");
    at.write("lines.txt", "\nlast");
    let delayed = Command::new(at.0.join("paste"))
        .args(["empty.txt", "empty.txt", "lines.txt", "empty.txt"])
        .current_dir(&at.0)
        .output()
        .unwrap();
    assert_eq!(delayed.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&delayed.stderr));
    assert_eq!(delayed.stdout, b"\t\t\t\n\t\tlast\t\n");

    // 0 files -> empty stdout, exit 0.
    let empty_out = Command::new(at.0.join("paste"))
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(empty_out.status.code(), Some(0));
    assert!(empty_out.stdout.is_empty());

    // Failure to open the third file triggers the deferred drain for the first two.
    let fail_out = Command::new(at.0.join("paste"))
        .args(["a.txt", "b.txt", "missing.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(1));
    assert!(fail_out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&fail_out.stderr).contains("no such file"));

    // Every file must return to the owning vector even when a read fails.
    let failed_read = Command::new(at.0.join("paste"))
        .args([".", "c.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(failed_read.status.code(), Some(1));
    assert!(failed_read.stdout.is_empty());

    // A read error in the middle leaves one processed file and one still waiting.
    let partial = Command::new(at.0.join("paste"))
        .args(["a.txt", ".", "b.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(partial.status.code(), Some(1));
    assert_eq!(partial.stdout, b"a1");

    // The same drain also runs when a column has no final newline.
    at.write("d.txt", "d1");
    let drain_out = Command::new(at.0.join("paste"))
        .args(["a.txt", "d.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(drain_out.status.code(), Some(0));
    assert_eq!(drain_out.stdout, b"a1\td1\na2\t\n");

    // An empty line differs from EOF. A line too large for the scratch
    // page is an error and must never become two rows.
    at.write("empty-line", "\n");
    let blank = Command::new(at.0.join("paste"))
        .args(["empty-line", "c.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(blank.status.code(), Some(0));
    assert_eq!(blank.stdout, b"\tc1\n");
    // The number of rows is independent of the page size.
    let rows = "x\n".repeat(65537);
    at.write("rows", &rows);
    let all = Command::new(at.0.join("paste"))
        .arg("rows").current_dir(&at.0).output().unwrap();
    assert_eq!(all.status.code(), Some(0));
    assert_eq!(all.stdout, rows.as_bytes());
    let fits = "a".repeat(4111) + "\n";
    at.write("fits", &fits);
    let full = Command::new(at.0.join("paste"))
        .arg("fits").current_dir(&at.0).output().unwrap();
    assert_eq!(full.status.code(), Some(0));
    assert_eq!(full.stdout, fits.as_bytes());
    at.write("long-line", &("a".repeat(4112) + "\n"));
    let long = Command::new(at.0.join("paste"))
        .arg("long-line").current_dir(&at.0).output().unwrap();
    assert_eq!(long.status.code(), Some(1));
    assert!(long.stdout.is_empty());
}

#[test]
fn resource_refusal_diagnostics_and_pin_steadiness() {
    let at = Place::new("resource-refusals");
    let header = "import std::std;\nimport std::world::split_disk;\nimport std::world::output;\n\n";

    // 1. Leaked ReadFile on normal exit.
    at.write("leak_normal.hthr", &format!("{header}fn main(disk: &mut SplitDisk) → Result<Unit, Error> {{
    let _f := disk.open_read(b\"a\")?;
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "leak_normal.hthr"]);
    assert!(
        !ok && (said.contains("leaked") || said.contains("before being closed or consumed")),
        "expected leak refusal, got:\n{said}"
    );

    // 2. Leaked ReadFile on `?` early-error exit when second open fails without `defer`.
    at.write("leak_early.hthr", &format!("{header}fn main(disk: &mut SplitDisk) → Result<Unit, Error> {{
    let a := disk.open_read(b\"a\")?;
    let b := disk.open_read(b\"b\")?;
    disk.close_read(b);
    disk.close_read(a);
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "leak_early.hthr"]);
    assert!(
        !ok && (said.contains("leaked") || said.contains("before being closed or consumed")),
        "expected early-exit leak refusal, got:\n{said}"
    );

    // 3. Double close of ReadFile.
    at.write("double_close.hthr", &format!("{header}fn main(disk: &mut SplitDisk) → Result<Unit, Error> {{
    let a := disk.open_read(b\"a\")?;
    disk.close_read(a);
    disk.close_read(a);
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "double_close.hthr"]);
    assert!(!ok && said.contains("not live"), "expected double-close refusal, got:\n{said}");

    // 4. Use after close (`read_line` after `close_read`).
    at.write("use_after_close.hthr", &format!("{header}fn main(disk: &mut SplitDisk, out: &mut Output) → Result<Unit, Error> {{
    let mut a := disk.open_read(b\"a\")?;
    disk.close_read(a);
    let _ := a.read_line(&mut disk.page)?;
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "use_after_close.hthr"]);
    assert!(!ok && said.contains("not live"), "expected use-after-close refusal, got:\n{said}");

    // 5. Branch mismatch (closed in `if`, forgotten in `else`).
    at.write("branch_mismatch.hthr", &format!("{header}fn main(args: List<Text>, disk: &mut SplitDisk) → Result<Unit, Error> {{
    let a := disk.open_read(b\"a\")?;
    match args {{
        [] => disk.close_read(a),
        [_, .._] => {{}},
    }}
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "branch_mismatch.hthr"]);
    assert!(
        !ok && (said.contains("disagrees across control-flow branches") || said.contains("leaked")),
        "expected branch-mismatch refusal, got:\n{said}"
    );

    // The single-file API carries the same obligation through Input<File<_>>.
    at.write("leak_standard.hthr", r#"import std::std;
import std::world::disk;
fn main(disk: &mut StandardDisk) → Result<Unit, Error> {
    let file := disk.open(b"a")?;
    Ok(())
}
"#);
    let (ok, said) = at.heather(&["check", "leak_standard.hthr"]);
    assert!(!ok && said.contains("leaked"), "{said}");

    for method in ["open_buffered", "open_write"] {
        at.write("leak.hthr", &format!("{header}fn main(disk: &mut SplitDisk) → Result<Unit, Error> {{
    let file := disk.{method}(b\"a\")?;
    Ok(())
}}\n"));
        let (ok, said) = at.heather(&["check", "leak.hthr"]);
        assert!(!ok && said.contains("leaked"), "{method}\n{said}");
    }
    at.write("wrong_disk.hthr", &format!("{header}fn mix(a: &mut SplitDisk, b: &mut SplitDisk) → Result<Unit, Error> {{
    let file := a.open_read(b\"f\")?;
    b.close_read(file);
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["check", "wrong_disk.hthr"]);
    assert!(!ok && said.contains("wrong parent"), "{said}");

    // A deferred drain is valid before the first successful open. Once
    // the vector contains a file it must return to that file's disk.
    at.write("wrong_vector.hthr", r#"import std::std;
import std::world::read_files;
fn mix(a: &mut SplitDisk, b: &mut SplitDisk) → Result<Unit, Error> {
    let mut files := RoomVec::new<ReadFile>();
    defer b.close_reads(files);
    let file := a.open_read(b"f")?;
    files.push(file);
    Ok(())
}
"#);
    let (ok, said) = at.heather(&["check", "wrong_vector.hthr"]);
    assert!(!ok && said.contains("wrong parent") && !said.contains("no parent"), "{said}");

    // 6. Wrong parent (open from `d1`, merge into `d2`) in an object build.
    at.write("wrong_parent.hthr", r#"import std::word;

struct MockDisk {
    id: u64,
}

linear struct MockFd {
    fd: u64,
}

fn open_mock(d: &mut MockDisk) → split(d) MockFd {
    d.id := d.id + 1;
    MockFd { fd: d.id }
}

fn close_mock(d: &mut MockDisk, f: merge(d) MockFd) {
    d.id := d.id + f.fd;
}

register resource_primitive open_mock;
register resource_primitive close_mock;

fn bad_parent(d1: &mut MockDisk, d2: &mut MockDisk) {
    let f := open_mock(&mut d1);
    close_mock(&mut d2, f);
}
"#);
    let (ok, said) = at.heather(&["build", "wrong_parent.hthr", "--export", "bad_parent", "--obj", "wrong_parent.o"]);
    assert!(!ok && said.contains("wrong parent"), "expected wrong-parent refusal, got:\n{said}");

    // 7. Pin steadiness: non-steady mutation while pinned is refused; steady borrow + unpin + mutation passes and proves!
    let pin_defs = r#"import std::word;
import std::data::list::list;

linear struct PinGuard {
    token: u64,
}

fn pin_buf(buf: &mut List<u8>) → pin(buf) PinGuard {
    PinGuard { token: BitVec::of_nat(buf.len()) }
}

fn unpin_buf(g: unpin PinGuard) {
    let _ := g.token;
}

register resource_primitive pin_buf;
register resource_primitive unpin_buf;

fn read_steady(buf: &mut steady List<u8>) → u64 {
    BitVec::of_nat(buf.len())
}

fn mutate_buf(buf: &mut List<u8>) {
    if ok: 0 < buf.len() {
        buf[0] := 42;
    }
}
"#;
    at.write("pin_bad.hthr", &format!("{pin_defs}\nfn bad_pin(buf: &mut List<u8>) {{
    let g := pin_buf(&mut buf);
    mutate_buf(&mut buf);
    unpin_buf(g);
}}\n"));
    let (ok, said) = at.heather(&["build", "pin_bad.hthr", "--export", "bad_pin", "--obj", "pin_bad.o"]);
    assert!(!ok && said.contains("while pinned"), "expected still-pinned refusal, got:\n{said}");

    at.write("pin_good.hthr", &format!("{pin_defs}\nfn good_pin(buf: &mut List<u8>) {{
    let g := pin_buf(&mut buf);
    let _ := read_steady(&mut buf);
    unpin_buf(g);
    mutate_buf(&mut buf);
}}\n"));
    at.beside(&["build", "pin_good.hthr", "--export", "good_pin", "--obj", "pin_good.o", "--proof", "pin_proof.hthr", "--contract", "pin_good.contract", "--note"]);
    let pin_proof = at.read("pin_proof.hthr");
    assert!(
        pin_proof.contains("theorem resource_0: Native::Resource::Bridge::check_part("),
        "expected kernel-checked resource theorem in pin_proof.hthr"
    );
    assert!(
        pin_proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"),
        "expected whole-program ProgChecked theorem in pin_proof.hthr"
    );
    assert!(
        pin_proof.contains("theorem resource_sound_0: Native::Resource::Bridge::PartProgramSound("),
        "expected PartProgramSound theorem in pin_proof.hthr"
    );
    let pin_contract = at.read("pin_good.contract");
    assert!(pin_contract.contains("[checked] resources:"), "expected [checked] resources in contract:\n{pin_contract}");
    assert!(pin_contract.contains("[presumed] resource-primitive"), "expected [presumed] resource-primitive in contract:\n{pin_contract}");
    assert!(pin_contract.contains("pin_buf") && pin_contract.contains("unpin_buf"), "expected pin_buf/unpin_buf in contract:\n{pin_contract}");
    at.beside(&["check", "pin_proof.hthr"]);
    let inspected = at.beside(&["inspect", "pin_good.o", "--proof", "pin_proof.hthr", "--notes"]);
    assert!(inspected.contains("VERIFIED (object, 0 axioms"), "expected verified object:\n{inspected}");
    assert!(inspected.contains("resources"), "expected resources in inspect output:\n{inspected}");
    assert!(inspected.contains("resources_checked="), "expected resources_checked in note:\n{inspected}");
    assert!(inspected.contains("resource_primitives="), "expected resource_primitives in note:\n{inspected}");
}

#[test]
fn standalone_resource_contract_note_and_inspect() {
    let at = Place::new("res-contract-note");
    // No implicit stderr or stdout. The disk capability by itself
    // must account for the write syscall in the contract and note.
    at.write("writer.hthr", r#"import std::std;
import std::world::split_disk;

fn main(disk: &mut SplitDisk) → u8 {
    match disk.open_write(b"result.txt") {
        Err(_) => 1,
        Ok(f) => {
            let mut file := f;
            let sent := file.write(b"split disk\n");
            let closed := disk.close_write(file);
            match (sent, closed) {
                (Ok(_), Ok(_)) => 0,
                _ => 2,
            }
        },
    }
}
"#);
    at.beside(&["build", "writer.hthr", "--pie", "--proof", "proof.hthr", "--contract", "writer.contract", "--note"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"));
    assert!(proof.contains("theorem resource_sound_0: Native::Resource::Bridge::PartProgramSound("));
    let contract = at.read("writer.contract");
    assert!(contract.contains("[checked] resources:"), "{contract}");
    assert!(contract.contains("capabilities (disk); allowlist: exit_group(231), read(0), write(1), openat(257), close(3), fcntl(72)."), "{contract}");
    assert!(!contract.contains("[presumed] resource-primitive std::world::split_disk::WriteFile::"), "{contract}");
    at.beside(&["check", "proof.hthr"]);
    let inspected = at.beside(&["inspect", "writer", "--proof", "proof.hthr", "--notes"]);
    assert!(inspected.contains("syscalls=exit_group,read,write,openat,close,fcntl"), "{inspected}");
    // A closed standard descriptor must not be mistaken for a file.
    let status = Command::new("sh").current_dir(&at.0)
        .args(["-c", "umask 027; exec ./writer 0<&- 1>&- 2>&-"]).status().unwrap();
    assert_eq!(status.code(), Some(0));
    assert_eq!(at.read("result.txt"), "split disk\n");
    use std::os::unix::fs::PermissionsExt;
    let mode = std::fs::metadata(at.0.join("result.txt")).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o640);
    assert!(inspected.contains("VERIFIED (executable, 0 axioms"), "inspect:\n{inspected}");
    assert!(inspected.contains("resources"), "expected resources in checked list:\n{inspected}");
    assert!(inspected.contains("resources_checked="), "expected resources_checked in note:\n{inspected}");
    assert!(inspected.contains("resource_primitives="), "expected resource_primitives in note:\n{inspected}");
}

#[test]
fn generic_roomvec_read_file_with_hoisted_defer_and_pcm_ops() {
    let at = Place::new("roomvec-read-file");
    at.write("cat_rev_roomvec.hthr", include_str!("../../../examples/world/reverse_files.hthr"));
    at.beside(&[
        "build",
        "cat_rev_roomvec.hthr",
        "--proof",
        "proof.hthr",
        "--contract",
        "cat_rev_roomvec.contract",
        "--note",
    ]);
    let proof = at.read("proof.hthr");
    assert!(
        proof.contains("Native::Resource::Op::pack("),
        "expected Op::pack for RoomVec::new<ReadFile> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::absorb("),
        "expected Op::absorb for RoomVec::push<ReadFile> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::extract("),
        "expected Op::extract for RoomVec::pop/pop_back<ReadFile> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::unpack("),
        "expected Op::unpack for RoomVec::drop_empty<ReadFile> in proof.hthr"
    );
    assert!(
        proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"),
        "expected ProgChecked in proof.hthr"
    );
    assert!(
        proof.contains("theorem resource_sound_0: Native::Resource::Bridge::PartProgramSound("),
        "expected PartProgramSound in proof.hthr"
    );

    assert!(proof.contains("InFiles::keeps_with_files_on_linux("));
    let contract = at.read("cat_rev_roomvec.contract");
    assert!(contract.contains("[checked] resources:"), "contract:\n{contract}");
    assert!(
        contract.contains("[presumed] resource-primitive std::memory::vec::room::RoomVec::push"),
        "expected RoomVec container primitive disclosed in contract:\n{contract}"
    );
    at.beside(&["check", "proof.hthr"]);
    let inspected = at.beside(&["inspect", "cat_rev_roomvec", "--proof", "proof.hthr", "--notes"]);
    assert!(inspected.contains("VERIFIED (executable, 0 axioms"), "inspect:\n{inspected}");
    assert!(inspected.contains("resources"), "expected resources in inspect output:\n{inspected}");

    at.write("a.txt", "a1\na2\n");
    at.write("b.txt", "b1\nb2\nb3\n");
    at.write("c.txt", "c1\nc2\n");

    // Repeated optional pops return the files in reverse argument order.
    let out = Command::new(at.0.join("cat_rev_roomvec"))
        .args(["a.txt", "b.txt", "c.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "c1\nc2\nb1\nb2\nb3\na1\na2\n");

    // Force repeated growth. Destructive slot moves must keep the
    // channel with the descriptor, including for embedded NUL bytes.
    let names: Vec<_> = (0..37).map(|i| format!("f{i}")).collect();
    let bytes: Vec<_> = (0..37u8).map(|i| [i, 0, 255 - i]).collect();
    for (name, data) in names.iter().zip(&bytes) {
        std::fs::write(at.0.join(name), data).unwrap();
    }
    let many = Command::new(at.0.join("cat_rev_roomvec"))
        .args(&names).current_dir(&at.0).output().unwrap();
    assert_eq!(many.status.code(), Some(0), "{}", String::from_utf8_lossy(&many.stderr));
    assert_eq!(many.stdout, bytes.into_iter().rev().flatten().collect::<Vec<_>>());

    // A failure after the first pop still closes every waiting handle.
    let read_error = Command::new(at.0.join("cat_rev_roomvec"))
        .args(["b.txt", ".", "a.txt"]).current_dir(&at.0).output().unwrap();
    assert_eq!(read_error.status.code(), Some(1));
    assert_eq!(read_error.stdout, b"a1\na2\n");

    // With no paths the vector stays empty.
    let empty_out = Command::new(at.0.join("cat_rev_roomvec"))
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(empty_out.status.code(), Some(0));
    assert!(empty_out.stdout.is_empty());

    // The first open may fail before the vector has a parent.
    let first = Command::new(at.0.join("cat_rev_roomvec"))
        .arg("missing.txt").current_dir(&at.0).output().unwrap();
    assert_eq!(first.status.code(), Some(1));
    assert!(first.stdout.is_empty());
    assert!(String::from_utf8_lossy(&first.stderr).contains("no such file"));

    // An error on the third open drains the first two without printing.
    let fail_out = Command::new(at.0.join("cat_rev_roomvec"))
        .args(["a.txt", "b.txt", "missing.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(1));
    assert!(fail_out.stdout.is_empty());
}
