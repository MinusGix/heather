//! Compiled Linux executables and object files using linear types, Option B
//! resource signatures, `defer` / `defer for`, `StandardDisk::open_fd`,
//! `OpenFdList`, and kernel-checked `Native::Resource::Bridge` proofs.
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
}

const COPY_TWO: &str = r#"import std::std;
import std::world::disk;
import std::world::open_fd;
import std::world::output;

fn interleave(disk: &mut StandardDisk, p1, p2: Text, out: &mut Output) → Result<Unit, Error> {
    let mut a := disk.open_fd(p1)?;
    defer disk.close_fd(a);
    let mut b := disk.open_fd(p2)?;
    defer disk.close_fd(b);
    for _ in (65536: u64) {
        let got_a := disk.read_fd_line(&mut a, &mut out)?;
        if got_a { out.write(b"\n")?; }
        let got_b := disk.read_fd_line(&mut b, &mut out)?;
        if got_b { out.write(b"\n")?; }
        if ! got_a && ! got_b { break; }
    }
    Ok(())
}

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    match args {
        [p1, p2] => interleave(&mut disk, p1, p2, &mut out),
        _ => Err(Error::no_sense),
    }
}
"#;

const NON_LIFO: &str = r#"import std::std;
import std::world::disk;
import std::world::open_fd;
import std::world::output;

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    match args {
        [p1, p2] => {
            let mut a := disk.open_fd(p1)?;
            let mut b := match disk.open_fd(p2) {
                Ok(f) => f,
                Err(e) => {
                    disk.close_fd(a);
                    return Err(e);
                },
            };
            let _ := match disk.read_fd_line(&mut a, &mut out) {
                Ok(v) => v,
                Err(e) => {
                    disk.close_fd(a);
                    disk.close_fd(b);
                    return Err(e);
                },
            };
            let _ := match out.write(b"|") {
                Ok(_) => (),
                Err(e) => {
                    disk.close_fd(a);
                    disk.close_fd(b);
                    return Err(e);
                },
            };
            let _ := match disk.read_fd_line(&mut b, &mut out) {
                Ok(v) => v,
                Err(e) => {
                    disk.close_fd(a);
                    disk.close_fd(b);
                    return Err(e);
                },
            };
            // Explicitly close `a` BEFORE `b` (non-LIFO order).
            disk.close_fd(a);
            disk.close_fd(b);
            out.write(b"\n")
        },
        _ => Err(Error::no_sense),
    }
}
"#;

#[test]
fn copy_two_simultaneous_open_files_with_defer_and_non_lifo() {
    // Part A: `copy_two` opening 2 files simultaneously with `defer disk.close_fd(...)`
    let at = Place::new("copy-two");
    at.write("copy_two.hthr", COPY_TWO);
    at.beside(&["build", "copy_two.hthr", "--proof", "proof.hthr"]);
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

const PASTE: &str = r#"import std::std;
import std::world::disk;
import std::world::open_fd_list;
import std::world::output;

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut files := OpenFdList::new(&mut disk);
    defer files.close_all(&mut disk);
    for path in args {
        let f := disk.open_fd(path)?;
        files.push(&mut disk, f);
    }
    for _ in (65536: u64) {
        let more := files.paste_round(&mut disk, &mut out)?;
        if ! more { break; }
    }
    Ok(())
}
"#;

const PASTE_DRAIN: &str = r#"import std::std;
import std::world::disk;
import std::world::open_fd_list;
import std::world::output;

fn drain_and_close(disk: &mut StandardDisk, mut files: merge(disk) OpenFdList) {
    for _ in (65536: u64) {
        match files.pop(&mut disk) {
            Some(f) => disk.close_fd(f),
            None => break,
        }
    }
    files.close_all(&mut disk);
}

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut files := OpenFdList::new(&mut disk);
    defer drain_and_close(&mut disk, files);
    for path in args {
        let f := disk.open_fd(path)?;
        files.push(&mut disk, f);
    }
    for _ in (65536: u64) {
        let more := files.paste_round(&mut disk, &mut out)?;
        if ! more { break; }
    }
    Ok(())
}
"#;

#[test]
fn paste_dynamic_open_fd_list_with_defer_and_drain() {
    let at = Place::new("paste-open-fd");
    at.write("paste.hthr", PASTE);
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

    // Mid-loop `?` error on 3rd file triggers `defer files.close_all(&mut disk);` for files 1 & 2.
    let fail_out = Command::new(at.0.join("paste"))
        .args(["a.txt", "b.txt", "missing.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(1));
    assert!(fail_out.stdout.is_empty());

    // Draining `defer` loop popping each `OpenFd` and closing with `disk.close_fd(f)`.
    at.write("paste_drain.hthr", PASTE_DRAIN);
    at.beside(&["build", "paste_drain.hthr", "--proof", "drain_proof.hthr"]);
    at.beside(&["check", "drain_proof.hthr"]);
    let drain_out = Command::new(at.0.join("paste_drain"))
        .args(["a.txt", "c.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(drain_out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&drain_out.stdout), "a1\tc1\na2\t\n");

    // Inline hoisted `defer { for ...; files.close_all(&mut disk); }` across multiple `?` exits (no drain helper fn!).
    at.write(
        "paste_inline_defer.hthr",
        r#"import std::std;
import std::world::disk;
import std::world::open_fd_list;
import std::world::output;

fn run_paste(files: &mut OpenFdList, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    for _ in (65536: u64) {
        let more := files.paste_round(&mut disk, &mut out)?;
        if ! more { break; }
    }
    Ok(())
}

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut files := OpenFdList::new(&mut disk);
    defer {
        for _ in (65536: u64) {
            match files.pop(&mut disk) {
                Some(f) => disk.close_fd(f),
                None => break,
            }
        }
        files.close_all(&mut disk);
    };
    for path in args {
        let f := disk.open_fd(path)?;
        files.push(&mut disk, f);
    }
    run_paste(&mut files, &mut disk, &mut out)?;
    Ok(())
}
"#,
    );
    at.beside(&["build", "paste_inline_defer.hthr", "--proof", "inline_proof.hthr"]);
    let inline_proof = at.read("inline_proof.hthr");
    assert!(inline_proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"));
    at.beside(&["check", "inline_proof.hthr"]);
    let inline_out = Command::new(at.0.join("paste_inline_defer"))
        .args(["a.txt", "b.txt", "c.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(inline_out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&inline_out.stdout), "a1\tb1\tc1\na2\tb2\t\n\tb3\t\n");
    let inline_fail = Command::new(at.0.join("paste_inline_defer"))
        .args(["a.txt", "missing.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(inline_fail.status.code(), Some(1));
    assert!(inline_fail.stdout.is_empty());
}

#[test]
fn resource_refusal_diagnostics_and_pin_steadiness() {
    let at = Place::new("resource-refusals");
    let header = "import std::std;\nimport std::world::disk;\nimport std::world::open_fd;\nimport std::world::output;\n\n";

    // 1. Leaked OpenFd on normal exit.
    at.write("leak_normal.hthr", &format!("{header}fn main(disk: &mut StandardDisk) → Result<Unit, Error> {{
    let _f := disk.open_fd(b\"a\")?;
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "leak_normal.hthr"]);
    assert!(
        !ok && (said.contains("leaked") || said.contains("before being closed or consumed")),
        "expected leak refusal, got:\n{said}"
    );

    // 2. Leaked OpenFd on `?` early-error exit when second open fails without `defer`.
    at.write("leak_early.hthr", &format!("{header}fn main(disk: &mut StandardDisk) → Result<Unit, Error> {{
    let a := disk.open_fd(b\"a\")?;
    let b := disk.open_fd(b\"b\")?;
    disk.close_fd(b);
    disk.close_fd(a);
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "leak_early.hthr"]);
    assert!(
        !ok && (said.contains("leaked") || said.contains("before being closed or consumed")),
        "expected early-exit leak refusal, got:\n{said}"
    );

    // 3. Double close of OpenFd.
    at.write("double_close.hthr", &format!("{header}fn main(disk: &mut StandardDisk) → Result<Unit, Error> {{
    let a := disk.open_fd(b\"a\")?;
    disk.close_fd(a);
    disk.close_fd(a);
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "double_close.hthr"]);
    assert!(!ok && said.contains("not live"), "expected double-close refusal, got:\n{said}");

    // 4. Use after close (`read_fd_line` after `close_fd`).
    at.write("use_after_close.hthr", &format!("{header}fn main(disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {{
    let mut a := disk.open_fd(b\"a\")?;
    disk.close_fd(a);
    let _ := disk.read_fd_line(&mut a, &mut out)?;
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "use_after_close.hthr"]);
    assert!(!ok && said.contains("not live"), "expected use-after-close refusal, got:\n{said}");

    // 5. Branch mismatch (closed in `if`, forgotten in `else`).
    at.write("branch_mismatch.hthr", &format!("{header}fn main(args: List<Text>, disk: &mut StandardDisk) → Result<Unit, Error> {{
    let a := disk.open_fd(b\"a\")?;
    match args {{
        [] => disk.close_fd(a),
        [_, .._] => {{}},
    }}
    Ok(())
}}\n"));
    let (ok, said) = at.heather(&["build", "branch_mismatch.hthr"]);
    assert!(
        !ok && (said.contains("disagrees across control-flow branches") || said.contains("leaked")),
        "expected branch-mismatch refusal, got:\n{said}"
    );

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
    at.write("copy_two.hthr", COPY_TWO);
    at.beside(&["build", "copy_two.hthr", "--proof", "proof.hthr", "--contract", "copy_two.contract", "--note"]);
    let proof = at.read("proof.hthr");
    assert!(proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"));
    assert!(proof.contains("theorem resource_sound_0: Native::Resource::Bridge::PartProgramSound("));
    let contract = at.read("copy_two.contract");
    assert!(contract.contains("[checked] resources:"), "contract:\n{contract}");
    assert!(
        contract.contains("[presumed] resource-primitive std::world::open_fd::StandardDisk::open_fd"),
        "expected open_fd primitive in contract:\n{contract}"
    );
    assert!(
        contract.contains("[presumed] resource-primitive std::world::open_fd::StandardDisk::close_fd"),
        "expected close_fd primitive in contract:\n{contract}"
    );
    assert!(
        contract.contains("[presumed] resource-primitive std::world::open_fd::StandardDisk::read_fd_line"),
        "expected read_fd_line primitive in contract:\n{contract}"
    );
    at.beside(&["check", "proof.hthr"]);
    let inspected = at.beside(&["inspect", "copy_two", "--proof", "proof.hthr", "--notes"]);
    assert!(inspected.contains("VERIFIED (executable, 0 axioms"), "inspect:\n{inspected}");
    assert!(inspected.contains("resources"), "expected resources in checked list:\n{inspected}");
    assert!(inspected.contains("resources_checked="), "expected resources_checked in note:\n{inspected}");
    assert!(inspected.contains("resource_primitives="), "expected resource_primitives in note:\n{inspected}");
}

#[test]
fn generic_roomvec_open_fd_with_hoisted_defer_and_pcm_ops() {
    let at = Place::new("roomvec-open-fd");
    at.write(
        "cat_rev_roomvec.hthr",
        r#"import std::std;
import std::memory::vec::room;
import std::world::disk;
import std::world::open_fd;
import std::world::output;

fn cat_and_close(f: merge(disk) OpenFd, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut f := f;
    defer disk.close_fd(f);
    for _ in (65536: u64) {
        let more := disk.read_fd_line(&mut f, &mut out)?;
        if ! more { break; }
        out.write(b"\n")?;
    }
    Ok(())
}

fn main(args: List<Text>, disk: &mut StandardDisk, out: &mut Output) → Result<Unit, Error> {
    let mut files := RoomVec::new<OpenFd>();
    defer {
        while 0 < files.len decreasing files.len.to_nat() {
            have h: 0 < files.len := by omega;
            have shrunk := pop_back_len(files, h);
            let f := files.pop_back(h);
            disk.close_fd(f);
        }
        files.drop_empty(by omega);
    };
    for path in args {
        let f := disk.open_fd(path)?;
        files.push(f);
    }
    match files.pop() {
        Some(f) => cat_and_close(f, &mut disk, &mut out)?,
        None => {},
    }
    Ok(())
}
"#,
    );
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
        "expected Op::pack for RoomVec::new<OpenFd> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::absorb("),
        "expected Op::absorb for RoomVec::push<OpenFd> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::extract("),
        "expected Op::extract for RoomVec::pop/pop_back<OpenFd> in proof.hthr"
    );
    assert!(
        proof.contains("Native::Resource::Op::unpack("),
        "expected Op::unpack for RoomVec::drop_empty<OpenFd> in proof.hthr"
    );
    assert!(
        proof.contains("theorem resource_prog_checked: Native::Resource::Compose::ProgChecked(resource_prog)"),
        "expected ProgChecked in proof.hthr"
    );
    assert!(
        proof.contains("theorem resource_sound_0: Native::Resource::Bridge::PartProgramSound("),
        "expected PartProgramSound in proof.hthr"
    );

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

    // 3 simultaneously open files: pops & prints last (`c.txt`) via `RoomVec::pop` + `cat_and_close`,
    // then hoisted `defer while` pops & closes remaining `b.txt`, `a.txt` via `RoomVec::pop_back` + `drop_empty`.
    let out = Command::new(at.0.join("cat_rev_roomvec"))
        .args(["a.txt", "b.txt", "c.txt"])
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "c1\nc2\n");

    // 0 files -> `files.pop()` takes `None` arm, empty stdout, exit 0.
    let empty_out = Command::new(at.0.join("cat_rev_roomvec"))
        .current_dir(&at.0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(empty_out.status.code(), Some(0));
    assert!(empty_out.stdout.is_empty());

    // Mid-loop `?` error on 3rd file triggers hoisted `defer { while 0 < files.len ... files.drop_empty(...); }`.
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

