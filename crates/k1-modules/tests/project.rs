use heather_k1::{Decl, Env};
use heather_k1_modules::{Build, build};
use std::{fs, path::PathBuf, sync::atomic::{AtomicUsize, Ordering}};

struct Cache(PathBuf);
impl Cache {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!("k1-{}-{}", std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn diamond(&self, core: &str) -> Build {
        build(&self.0, &[
            ("app", "import list; import arith;
                fn both(x: Nat) -> Nat { left(twice(x)) }
                theorem useProof(): 1 == 1 = witness;"),
            ("list", "import core; fn left(x: Nat) -> Nat { step(x) }"),
            ("arith", "import core; fn right(y: Nat) -> Nat { step(y) } fn twice(x: Nat) -> Nat { right(right(x)) }"),
            ("core", core),
        ]).unwrap()
    }
}
impl Drop for Cache {
    fn drop(&mut self) { fs::remove_dir_all(&self.0).unwrap() }
}

const CORE: &str = "
    fn step(x: Nat) -> Nat { x }
    theorem witness(): 1 == 1 = Refl(1);
";

fn checked(b: &Build, expected: &[&str]) {
    assert_eq!(b.checked, expected.iter().map(|s| s.to_string()).collect());
}

#[test]
fn diamond_and_lazy_replay() {
    let c = Cache::new();
    let b = c.diamond(CORE);
    checked(&b, &["core","list","arith","app"]);
    assert_eq!(b.batches, [vec!["core"],vec!["arith","list"],vec!["app"]]);
    let warm = c.diamond(CORE);
    warm.verify_segment_arena("app", 10_000_000).unwrap();
    assert!(warm.verify_segment_arena("app", 0).is_err());
    checked(&warm, &[]);
    let m = &warm.modules;
    let app = &m["app"];
    assert_eq!(app.imports(), ["list","arith"]);
    assert_eq!(m["arith"].id("arith","right"), Some(2));
    assert_eq!(app.id("arith","right"), Some(3));
    assert_eq!(app.symbol(2).unwrap().name, "left");
    assert!(m["core"].declarations()[1].is_theorem());
    assert!(m.values().all(|s| s.decoded_bodies() == 0));
    let mut env = Env::default();
    for module in ["core","list","arith","app"] {
        let seg = &m[module];
        for row in seg.declarations() {
            let id = seg.id(module, &row.name).unwrap();
            let mut d = seg.body(id).unwrap().unwrap().clone();
            let Decl::Def { ty, body, .. } = &mut d else { unreachable!() };
            *ty = app.relocate(seg, ty).unwrap();
            let linked = app.relocate(seg, body).unwrap();
            if row.name == "twice" { assert_ne!(linked, *body) }
            *body = linked;
            assert_eq!(env.add(&d, 10_000_000).unwrap().start, app.id(module, &row.name).unwrap());
        }
    }
    assert_eq!(m["core"].decoded_bodies(), 2);
    assert!(matches!(m["core"].body(1).unwrap(), Some(Decl::Def { reducible: false, .. })));
}

#[test]
fn opaque_cutoff_and_trivia() {
    let c = Cache::new();
    let a = c.diamond(CORE);
    checked(&c.diamond(&CORE.replace("x:", " x // comment\n : ")), &[]);
    let b = c.diamond(&CORE.replace("Refl(1)", "Refl(step(1))"));
    checked(&b, &["core"]);
    let (old, new) = (&a.modules["core"], &b.modules["core"]);
    assert_eq!(old.interface(), new.interface());
    assert_ne!(old.declarations()[1].proof, new.declarations()[1].proof);
    assert_ne!(old.path(), new.path());
    b.verify_segment_arena("app", 10_000_000).unwrap();
    b.verify_segment_arena("core", 10_000_000).unwrap();
    for name in ["list","arith","app"] { assert_eq!(a.modules[name].path(), b.modules[name].path()) }
    checked(&c.diamond(CORE), &[]);
}

#[test]
fn transparent_and_signature_edits() {
    let c = Cache::new();
    let a = c.diamond(CORE);
    let b = c.diamond(&CORE.replace("{ x }", "{ Succ(x) }"));
    checked(&b, &["core","list","arith","app"]);
    let (old, new) = (&a.modules["core"].declarations()[0], &b.modules["core"].declarations()[0]);
    assert_eq!(old.interface, new.interface);
    assert_ne!(old.unfolding, new.unfolding);
    let changed = CORE.replace("step(x: Nat) -> Nat", "step(implicit A: Sort, x: A) -> A");
    let d = c.diamond(&changed);
    checked(&d, &["core","list","arith","app"]);
    assert_ne!(old.interface, d.modules["core"].declarations()[0].interface);
}

#[test]
fn cycles_missing_imports_and_failed_checks() {
    let c = Cache::new();
    for (sources, msg) in [
        (vec![("a","import b::c;"),("b::c","import a;")], "cycle"),
        (vec![("a","import absent;")], "absent"),
        (vec![("bad","theorem bad(): 0 == 1 = Refl();")], "bad"),
        (vec![("bad","fn broken(")], "expected"),
    ] {
        assert!(build(&c.0, &sources).unwrap_err().to_string().contains(msg));
    }
    let b = build(&c.0, &[("a","import b::c;"),("b::c","axiom A: Sort;")]).unwrap();
    assert_eq!(b.modules["a"].id("b::c","A"), Some(0));
    assert!(b.modules["b::c"].body(0).unwrap().is_none());
}

#[test]
fn corrupt_cache_recovers() {
    let c = Cache::new();
    let b = c.diamond(CORE);
    let seg = &b.modules["core"];
    let original = fs::read(seg.path()).unwrap();
    for index in [original.len()-1, 0, 36, 90] {
        let mut damaged = original.clone();
        damaged[index] ^= 0xff;
        fs::write(seg.path(), damaged).unwrap();
        if index == original.len()-1 {
            assert!(seg.body(1).is_err());
            assert!(b.verify_segment_arena("core", 10_000_000).is_err());
            b.verify_segment_arena("app", 10_000_000).unwrap();
        }
        checked(&c.diamond(CORE), &["core"]);
        assert_eq!(fs::read(seg.path()).unwrap(), original);
    }
    fs::write(seg.path(), b"K1S1").unwrap();
    checked(&c.diamond(CORE), &["core"]);
    checked(&c.diamond(CORE), &[]);
}

#[test]
fn opacity_and_failed_proof_edits() {
    let c = Cache::new();
    let core = "theorem sealed(): Nat = 1;";
    let app = "import core; fn useIt() -> Nat { sealed }";
    build(&c.0, &[("core", core), ("app", app)]).unwrap();
    let bad = build(&c.0, &[("core", "theorem sealed(): Nat = Nat;"), ("app", app)]);
    assert!(bad.unwrap_err().to_string().contains("core"));
    let leak = "import core; theorem leak(): sealed == 1 = Refl();";
    let err = build(&c.0, &[("core", core), ("app", leak)]).unwrap_err();
    assert!(err.to_string().contains("app"));
    checked(&build(&c.0, &[("core", core), ("app", app)]).unwrap(), &[]);
}

#[test]
fn k1db_rows_and_wrong_source_recovery() {
    let c = Cache::new();
    let source = "axiom a: Nat; theorem t: Nat = 1;";
    let load = |src| build(&c.0, &[("m", src)]).unwrap();
    let original = load(source);
    let path = original.modules["m"].path();
    let bytes = fs::read(path).unwrap();
    let db = heather_k1_store::Segment::open(&bytes).unwrap();
    assert_eq!(db.len(), 3);
    assert_eq!(db.get(0).unwrap().interface().unwrap().len(), 32);
    assert!(db.get(1).unwrap().body().unwrap().is_empty());
    assert!(!db.get(2).unwrap().body().unwrap().is_empty());

    let edited = load("axiom a: Nat; theorem t: Nat = 2;");
    fs::copy(edited.modules["m"].path(), path).unwrap();
    checked(&load(source), &["m"]);
    assert_eq!(fs::read(path).unwrap(), bytes);
    fs::write(path, &bytes[..bytes.len() - 1]).unwrap();
    checked(&load(source), &["m"]);
    checked(&load(source), &[]);
}
