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

// Multi-exit hoisted `defer for` with 3 `?` exits + an outer `defer` (verifies
// single elaboration of the loop AND exact LIFO ordering with outer defer!).
fn hoisted_three_exits(log: &mut List<Nat>, fail_at: Nat) -> Result<Nat, Nat> {
    defer record(&mut log, 999);
    let mut files: List<Nat> := [];
    defer for f in files {
        close(&mut log, f);
    }
    let f0 := maybe_open(&mut log, 0, fail_at == 0)?;
    files = [f0, ..files];
    let f1 := maybe_open(&mut log, 1, fail_at == 1)?;
    files = [f1, ..files];
    let f2 := maybe_open(&mut log, 2, fail_at == 2)?;
    files = [f2, ..files];
    Ok(files.len())
}

theorem hoisted_fail_0: (hoisted_three_exits([], 0)).snd == [999] { Refl() }
theorem hoisted_fail_1: (hoisted_three_exits([], 1)).snd == [999, 200, 100] { Refl() }
theorem hoisted_fail_2: (hoisted_three_exits([], 2)).snd == [999, 200, 201, 101, 100] { Refl() }
theorem hoisted_ok: (hoisted_three_exits([], 9)).snd == [999, 200, 201, 202, 102, 101, 100] { Refl() }

// Mode B: hoisted `defer for` inside a nested sub-block that exits both normally and via `?`.
fn hoisted_nested_block(log: &mut List<Nat>, fail_second: Bool) -> Result<Nat, Nat> {
    defer record(&mut log, 888);
    {
        let mut xs: List<Nat> := [];
        defer for x in xs {
            close(&mut log, x);
        }
        let a := maybe_open(&mut log, 1, false)?;
        xs = [a, ..xs];
        let b := maybe_open(&mut log, 2, fail_second)?;
        xs = [b, ..xs];
    };
    record(&mut log, 777);
    Ok(1)
}

theorem hoisted_nested_ok:
    (hoisted_nested_block([], false)).snd == [888, 777, 201, 202, 102, 101]
{ Refl() }
theorem hoisted_nested_err:
    (hoisted_nested_block([], true)).snd == [888, 201, 101]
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
        register resource_primitive open;
        register resource_primitive close;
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
        assert!(m.is_resource_primitive(open_id));
        let open_sig = m.resource_sig(open_id).unwrap();
        assert_eq!(open_sig.params, vec![Some(ResourceParamMode::Steady)]);
        assert_eq!(open_sig.ret, Some(ResourceReturnMode::Split("d".into())));
        let close_id = m.decl_id("close").unwrap();
        assert!(m.is_resource_primitive(close_id));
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
        register resource_primitive open;
        register resource_primitive close;
    "#;
    let rechecked = open(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v2), ("app", app)]).unwrap();
    assert!(rechecked.checked.contains("reslib"));
    assert!(rechecked.checked.contains("app"));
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
        register resource_primitive open;
        register resource_primitive close;
    "#;
    let err = build(&cache.0, &[("std::core::pair", pair_mod), ("reslib", lib_v3), ("app", app)]).expect_err("non-linear split(d) File must fail");
    assert!(err.to_string().contains("expects a linear return type"), "{err}");
}

#[test]
fn check_time_resource_checker_catches_leaks_double_close_branches_parent_pins_and_unregistered_primitives() {
    let base = r#"
import std::std;
import std::memory::vec::room;

struct Disk { id: Nat }
linear struct Handle { fd: Nat }
linear struct Guard { tok: Nat }
linear struct PairHandles { a: Handle, b: Handle }

fn open_h(d: &mut Disk) -> split(d) Result<Handle, Nat> {
    Ok(Handle { fd: d.id })
}
fn close_h(d: &mut Disk, h: merge(d) Handle) -> Unit {
    d = Disk { id: h.fd };
}
fn read_h(d: &mut Disk, h: &mut Handle) -> Nat {
    h.fd + d.id
}
fn pin_d(d: &mut Disk) -> pin(d) Guard {
    Guard { tok: d.id }
}
fn unpin_d(g: unpin Guard) -> Unit {
    let _ := g.tok;
}
fn peek_steady(d: &mut steady Disk) -> Nat {
    d.id
}
fn touch_d(d: &mut Disk) -> Unit {
    d = Disk { id: d.id + 1 };
}
register resource_primitive open_h;
register resource_primitive close_h;
register resource_primitive pin_d;
register resource_primitive unpin_d;
"#;

    let check_case = |tag: &str, extra: &str| -> Result<(), String> {
        let dir = TempDir::new(tag);
        let entry = dir.write("main.hthr", &format!("{base}\n{extra}\n"));
        let lib = Path::new(ROOT).join("lib");
        let cache = Path::new(ROOT).join("target/k1-cache");
        build_file(&cache, &entry, Some(&lib)).map(|_| ()).map_err(|e| e.to_string())
    };

    // Positive: valid defer, `?`, composite linear struct, steady pin + unpin, and `List<Handle>` with `defer for`!
    check_case(
        "res_ok",
        r#"
fn good_all(d: &mut Disk, flag: Bool) -> Result<Nat, Nat> {
    let mut h1 := open_h(&mut d)?;
    defer close_h(&mut d, h1);
    let _ := read_h(&mut d, &mut h1);
    let h2 := open_h(&mut d)?;
    let h3 := match open_h(&mut d) {
        Ok(x) => x,
        Err(e) => {
            close_h(&mut d, h2);
            return Err(e);
        },
    };
    let pair := PairHandles { a: h2, b: h3 };
    match pair {
        PairHandles { a, b } => {
            close_h(&mut d, a);
            close_h(&mut d, b);
        },
    }
    let g := pin_d(&mut d);
    let n := peek_steady(&mut d);
    unpin_d(g);
    touch_d(&mut d);
    let mut bag: List<Handle> := [];
    defer for item in bag {
        close_h(&mut d, item);
    }
    if flag {
        let x := open_h(&mut d)?;
        bag = [x, ..bag];
    }
    Ok(n)
}
"#,
    ).unwrap_or_else(|e| panic!("expected valid resource program to check cleanly:\n{e}"));

    // 1. Direct leak on normal exit (with multi-span `note:` showing acquisition site!).
    let e = check_case(
        "res_leak",
        r#"
fn leak(d: &mut Disk) -> Result<Unit, Nat> {
    let h := open_h(&mut d)?;
    Ok(())
}
"#,
    ).expect_err("leak must be caught at check time");
    assert!(e.contains("leaked") && e.contains("`h`") && e.contains("note:") && e.contains("was acquired here"), "{e}");

    // 2. Leak on early `?` exit before `defer`.
    let e = check_case(
        "res_leak_try",
        r#"
fn leak_try(d: &mut Disk) -> Result<Unit, Nat> {
    let a := open_h(&mut d)?;
    let b := open_h(&mut d)?;
    close_h(&mut d, b);
    close_h(&mut d, a);
    Ok(())
}
"#,
    ).expect_err("leak across `?` must be caught at check time");
    assert!(e.contains("leaked") && e.contains("`a`") && e.contains("returning early via `?`") && e.contains("note:"), "{e}");

    // 3. Double close (with secondary `note:` pointing to first close!).
    let e = check_case(
        "res_double_close",
        r#"
fn dbl(d: &mut Disk) -> Result<Unit, Nat> {
    let h := open_h(&mut d)?;
    close_h(&mut d, h);
    close_h(&mut d, h);
    Ok(())
}
"#,
    ).expect_err("double close must be caught at check time");
    assert!(e.contains("not live") && e.contains("`h`") && e.contains("already consumed here"), "{e}");

    // 4. Use after close (`read_h` after `close_h`).
    let e = check_case(
        "res_uac",
        r#"
fn uac(d: &mut Disk) -> Result<Nat, Nat> {
    let mut h := open_h(&mut d)?;
    close_h(&mut d, h);
    Ok(read_h(&mut d, &mut h))
}
"#,
    ).expect_err("use after close must be caught at check time");
    assert!(e.contains("not live") && e.contains("`h`") && e.contains("already consumed here"), "{e}");

    // 5. Branch mismatch (closed in `if`, left live in `else`).
    let e = check_case(
        "res_branch",
        r#"
fn branch(d: &mut Disk, c: Bool) -> Result<Unit, Nat> {
    let h := open_h(&mut d)?;
    if c {
        close_h(&mut d, h);
    }
    Ok(())
}
"#,
    ).expect_err("branch mismatch must be caught at check time");
    assert!(e.contains("disagrees across control-flow branches") && e.contains("`h`") && e.contains("note:"), "{e}");

    // 6. Wrong parent (`d1` vs `d2`).
    let e = check_case(
        "res_parent",
        r#"
fn wrong_parent(d1: &mut Disk, d2: &mut Disk) -> Result<Unit, Nat> {
    let h := open_h(&mut d1)?;
    close_h(&mut d2, h);
    Ok(())
}
"#,
    ).expect_err("wrong parent must be caught at check time");
    assert!(e.contains("wrong parent") && e.contains("`d2`") && e.contains("`d1`") && e.contains("was split from `d1`"), "{e}");

    // 7. Non-steady mutation while pinned.
    let e = check_case(
        "res_pin",
        r#"
fn bad_pin(d: &mut Disk) -> Unit {
    let g := pin_d(&mut d);
    touch_d(&mut d);
    unpin_d(g);
}
"#,
    ).expect_err("mutation while pinned must be caught at check time");
    assert!(e.contains("while pinned") && e.contains("`g`") && e.contains("was pinned by `g`"), "{e}");

    // 8. Discarded linear result (`let _ := ...` and bare statement).
    let e = check_case(
        "res_discard",
        r#"
fn discard(d: &mut Disk) -> Result<Unit, Nat> {
    let _ := open_h(&mut d)?;
    Ok(())
}
"#,
    ).expect_err("discarding linear result must be caught at check time");
    assert!(e.contains("cannot be discarded"), "{e}");

    // 9. Unregistered non-primitive buggy `close` that forgets to close its handle!
    let e = check_case(
        "res_buggy_close",
        r#"
fn buggy_close(d: &mut Disk, h: merge(d) Handle) -> Unit {
    d = Disk { id: h.fd };
}
"#,
    ).expect_err("buggy non-primitive close must be caught at check time");
    assert!(e.contains("leaked") && e.contains("`h`"), "{e}");

    // 10. Unregistered non-primitive attempting to forge `split(d)` out of thin air!
    let e = check_case(
        "res_forge_split",
        r#"
fn forge(d: &mut Disk) -> split(d) Handle {
    Handle { fd: d.id }
}
"#,
    ).expect_err("forging split(d) without register resource_primitive must be caught");
    assert!(e.contains("register resource_primitive") || e.contains("does not carry the declared `split(d)`"), "{e}");

    // 11. Generic `RoomVec<Handle>` positive: `new`, `push`, `pop`, `pop_back`, `drop_empty` with hoisted `defer while`!
    check_case(
        "res_roomvec_ok",
        r#"
fn good_roomvec(d: &mut Disk, n: u64) -> Result<Unit, Nat> {
    let mut bag := RoomVec::new<Handle>();
    defer {
        while 0 < bag.len decreasing bag.len.to_nat() {
            have h: 0 < bag.len := by omega;
            have shrunk := pop_back_len(bag, h);
            let x := bag.pop_back(h);
            close_h(&mut d, x);
        }
        bag.drop_empty(by omega);
    };
    for _ in n {
        let x := open_h(&mut d)?;
        bag.push(x);
    }
    match bag.pop() {
        Some(x) => close_h(&mut d, x),
        None => {},
    }
    Ok(())
}
"#,
    ).unwrap_or_else(|e| panic!("expected valid RoomVec<Handle> program to check cleanly:\n{e}"));

    // 12. Leaking `RoomVec<Handle>` without `drop_empty` must be caught at check time!
    let e = check_case(
        "res_roomvec_leak",
        r#"
fn leak_roomvec(d: &mut Disk) -> Result<Unit, Nat> {
    let mut bag := RoomVec::new<Handle>();
    let x := open_h(&mut d)?;
    bag.push(x);
    Ok(())
}
"#,
    ).expect_err("leaking RoomVec<Handle> must be caught at check time");
    assert!(e.contains("leaked") && e.contains("`bag`"), "{e}");

    // 13. Mixing handles from two different parents (`d1` vs `d2`) in `RoomVec<Handle>` must be caught!
    let e = check_case(
        "res_roomvec_mix",
        r#"
fn mix_roomvec(d1: &mut Disk, d2: &mut Disk) -> Result<Unit, Nat> {
    let mut bag := RoomVec::new<Handle>();
    defer {
        while 0 < bag.len decreasing bag.len.to_nat() {
            have h: 0 < bag.len := by omega;
            have shrunk := pop_back_len(bag, h);
            let x := bag.pop_back(h);
            close_h(&mut d1, x);
        }
        bag.drop_empty(by omega);
    };
    let a := open_h(&mut d1)?;
    bag.push(a);
    let b := open_h(&mut d2)?;
    bag.push(b);
    Ok(())
}
"#,
    ).expect_err("mixing parents in RoomVec<Handle> must be caught at check time");
    assert!(e.contains("cannot mix linear resources with different parents or pins"), "{e}");

    // 14. Double `drop_empty` on `RoomVec<Handle>` must be caught!
    let e = check_case(
        "res_roomvec_double_drop",
        r#"
fn double_drop_roomvec() -> Unit {
    let bag := RoomVec::new<Handle>();
    bag.drop_empty(Refl());
    bag.drop_empty(Refl());
}
"#,
    ).expect_err("double drop_empty on RoomVec<Handle> must be caught at check time");
    assert!(e.contains("not live") && e.contains("`bag`"), "{e}");
}

