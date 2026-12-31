use heather_elab_v2_arena::{ResourceParamMode, ResourceReturnMode};
use heather_k1_modules::{build, build_file, open};
use std::{fs, path::{Path, PathBuf}, sync::atomic::{AtomicUsize, Ordering}};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "heather-defer-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn write(&self, rel: &str, text: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&p, text).unwrap();
        p
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_with_std(name: &str, src: &str) {
    let dir = TempDir::new(name);
    let entry = dir.write("main.hthr", src);
    let lib = Path::new(ROOT).join("lib");
    let cache = Path::new(ROOT).join("target/k1-cache");
    build_file(&cache, &entry, Some(&lib)).unwrap_or_else(|e| panic!("{name}: {e}"));
}

#[test]
fn defer_runs_on_try_return_break_continue_and_defer_for() {
    check_with_std(
        "defer_control_flow",
        r#"
import std::std;

fn record(log: &mut List<Nat>, v: Nat) -> Unit {
    log = [v, ..log];
}

fn maybe_open(log: &mut List<Nat>, id: Nat, fail: Bool) -> Result<Nat, Nat> {
    if fail {
        Err(id)
    } else {
        record(&mut log, 100 + id);
        Ok(id)
    }
}

fn close(log: &mut List<Nat>, id: Nat) -> Unit {
    record(&mut log, 200 + id);
}

// `?` runs outer defers in LIFO order on BOTH Err and Ok exits.
fn two_files(log: &mut List<Nat>, fail_second: Bool) -> Result<Nat, Nat> {
    let a := maybe_open(&mut log, 1, false)?;
    defer close(&mut log, a);
    let b := maybe_open(&mut log, 2, fail_second)?;
    defer close(&mut log, b);
    Ok(a + b)
}

theorem two_files_ok_ans: (two_files([], false)).fst == Ok(3) { Refl() }
theorem two_files_ok_log:
    (two_files([], false)).snd == [201, 202, 102, 101]
{ Refl() }
theorem two_files_err_ans: (two_files([], true)).fst == Err(2) { Refl() }
theorem two_files_err_log:
    (two_files([], true)).snd == [201, 101]
{ Refl() }

// Loop-body defer runs on `continue`, `break`, and normal iteration end without
// running outer defer; `return` inside the loop runs BOTH in LIFO order.
fn loop_defers(log: &mut List<Nat>, mode: Nat) -> Nat {
    defer record(&mut log, 900);
    for i in (3: Nat) {
        defer record(&mut log, 50 + i);
        record(&mut log, 10 + i);
        if mode == 1 && i == 1 {
            continue;
        };
        if mode == 2 && i == 1 {
            break;
        };
        if mode == 3 && i == 1 {
            return 77;
        };
        record(&mut log, 30 + i);
    }
    42
}

// mode 1: i=0 -> 10,30,50; i=1 -> 11,51 (continue skips 31); i=2 -> 12,32,52; exit -> 900.
theorem loop_continue_log:
    (loop_defers([], 1)).snd == [900, 52, 32, 12, 51, 11, 50, 30, 10]
{ Refl() }

// mode 2: i=0 -> 10,30,50; i=1 -> 11,51 (break); exit -> 900.
theorem loop_break_ans: (loop_defers([], 2)).fst == 42 { Refl() }
theorem loop_break_log:
    (loop_defers([], 2)).snd == [900, 51, 11, 50, 30, 10]
{ Refl() }

// mode 3: i=0 -> 10,30,50; i=1 -> 11, then return 77 runs 51 then 900!
theorem loop_return_ans: (loop_defers([], 3)).fst == 77 { Refl() }
theorem loop_return_log:
    (loop_defers([], 3)).snd == [900, 51, 11, 50, 30, 10]
{ Refl() }

// Dynamic `defer for`: opens handles into a growing `List`, closing ALL previously
// opened handles on both `?` failure mid-loop and normal exit!
fn paste_like(log: &mut List<Nat>, fail_at: Nat) -> Result<Nat, Nat> {
    let mut files: List<Nat> := [];
    defer for f in files {
        close(&mut log, f);
    }
    for i in (3: Nat) {
        let f := maybe_open(&mut log, i, i == fail_at)?;
        files = [f, ..files];
    }
    Ok(files.len())
}

// Fails at i=2: opened 0 and 1 (files = [1, 0]), `?` runs `defer for` closing 1 then 0!
theorem paste_err_ans: (paste_like([], 2)).fst == Err(2) { Refl() }
theorem paste_err_log:
    (paste_like([], 2)).snd == [200, 201, 101, 100]
{ Refl() }

// Succeeds (fail_at = 9): opened 0, 1, 2 (files = [2, 1, 0]), normal exit closes 2, 1, 0!
theorem paste_ok_ans: (paste_like([], 9)).fst == Ok(3) { Refl() }
theorem paste_ok_log:
    (paste_like([], 9)).snd == [200, 201, 202, 102, 101, 100]
{ Refl() }

// `defer for` with its own `continue` inside the deferred loop is allowed.
fn defer_for_with_continue(log: &mut List<Nat>) -> Unit {
    let xs: List<Nat> := [1, 2, 3];
    defer for x in xs {
        if x == 2 {
            continue;
        };
        record(&mut log, x);
    }
}

theorem defer_for_continue_log:
    defer_for_with_continue([]) == [3, 1]
{ Refl() }
"#,
    );
}

#[test]
fn linear_and_resource_sigs_hydrate_and_invalidate_module_cache() {
    let cache = TempDir::new("res-cache");
    let pair_mod = r#"
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
    "#;
    let lib_v1 = r#"
        import std::core::pair;
        struct Disk { id: Nat }
        linear struct File { fd: Nat }
        fn open(d: &mut steady Disk) -> split(d) File { File::mk(d.id) }
        fn close(d: &mut Disk, f: merge(d) File) -> Unit { d = Disk::mk(f.fd); }
    "#;
    let app = r#"
        import reslib;
        fn bounce(d: &mut Disk) -> Unit {
            let f := open(&mut d);
            defer close(&mut d, f);
        }
    "#;

    // Cold build.
    let cold = build(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v1), ("app", app)]).unwrap();
    assert_eq!(cold.checked.len(), 3);

    // Warm build hydrates `linear` and `ResourceSig` from cache without rechecking.
    let warm = open(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v1), ("app", app)]).unwrap();
    assert!(warm.checked.is_empty(), "expected cache hit, rechecked: {:?}", warm.checked);
    warm.with_client("app", |client| {
        let elab = client.elaborate("import reslib; fn probe(d: &mut Disk) -> Unit { let f := open(&mut d); close(&mut d, f); }")?;
        let m = elab.module();
        let file_id = m.decl_id("File").unwrap();
        assert!(m.is_linear_family(file_id));
        let open_id = m.decl_id("open").unwrap();
        let open_sig = m.resource_sig(open_id).unwrap();
        assert_eq!(open_sig.params, vec![Some(ResourceParamMode::Steady)]);
        assert_eq!(open_sig.ret, Some(ResourceReturnMode::Split("d".into())));
        let close_id = m.decl_id("close").unwrap();
        let close_sig = m.resource_sig(close_id).unwrap();
        assert_eq!(close_sig.params, vec![None, Some(ResourceParamMode::Merge("d".into()))]);
        Ok(())
    }).unwrap();

    // Changing Option B annotation invalidates the module interface hash and rechecks `app`.
    let lib_v2 = r#"
        import std::core::pair;
        struct Disk { id: Nat }
        linear struct File { fd: Nat }
        fn open(d: &mut Disk) -> split(d) File { File::mk(d.id) }
        fn close(d: &mut Disk, f: merge(d) File) -> Unit { d = Disk::mk(f.fd); }
    "#;
    let rechecked = open(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v2), ("app", app)]).unwrap();
    assert!(rechecked.checked.contains(&"reslib".to_string()));
    assert!(rechecked.checked.contains(&"app".to_string()));
    rechecked.with_client("app", |client| {
        let elab = client.elaborate("import reslib; fn probe(d: &mut Disk) -> Unit { let f := open(&mut d); close(&mut d, f); }")?;
        let m = elab.module();
        let open_sig2 = m.resource_sig(m.decl_id("open").unwrap()).unwrap();
        assert_eq!(open_sig2.params, vec![None]);
        assert_eq!(open_sig2.ret, Some(ResourceReturnMode::Split("d".into())));
        Ok(())
    }).unwrap();

    // Dropping `linear` from `File` invalidates and causes `open` (`split(d) File`) to be rejected!
    let lib_v3 = r#"
        import std::core::pair;
        struct Disk { id: Nat }
        struct File { fd: Nat }
        fn open(d: &mut Disk) -> split(d) File { File::mk(d.id) }
        fn close(d: &mut Disk, f: merge(d) File) -> Unit { d = Disk::mk(f.fd); }
    "#;
    let err = build(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v3), ("app", app)]).err().expect("non-linear split(d) File must fail");
    assert!(err.to_string().contains("expects a linear return type"), "{err}");
}
