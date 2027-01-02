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
                theorem useProof(): 1 == 1 { witness }"),
            ("list", "import core; fn left(x: Nat) -> Nat { step(x) }"),
            ("arith", "import core; fn right(y: Nat) -> Nat { step(y) } fn twice(x: Nat) -> Nat { right(right(x)) }"),
            ("core", core),
        ]).unwrap()
    }
}
impl Drop for Cache {
    fn drop(&mut self) { fs::remove_dir_all(&self.0).unwrap() }
}

#[test]
fn an_import_starts_in_the_folder_of_its_author() {
    use heather_k1_modules::files::Roots;
    let home = Cache::new();
    let dir = home.0.canonicalize().unwrap();
    let (project, lib) = (dir.join("src"), dir.join("lib"));
    for root in [&project, &lib] {
        fs::create_dir_all(root.join("std")).unwrap();
        fs::write(root.join("std/value.hthr"), "").unwrap();
    }
    let roots = Roots::new(&project, &Ok(lib.clone())).unwrap();
    let resolve = |from, names: &[&str]| roots.resolve_import_path(from, names).unwrap();
    let main = project.join("main.hthr");
    let caller = lib.join("std/uses.hthr");
    assert_eq!(resolve(&main, &["std", "value"]), project.join("std/value.hthr"));
    assert_eq!(resolve(&caller, &["std", "value"]), lib.join("std/value.hthr"));
    assert_eq!(resolve(&caller, &["self", "value"]), lib.join("std/value.hthr"));
    // A library module is visible to the project until it has its own.
    fs::write(lib.join("extra.hthr"), "").unwrap();
    assert_eq!(resolve(&main, &["extra"]), lib.join("extra.hthr"));
    fs::write(project.join("extra.hthr"), "").unwrap();
    assert_eq!(resolve(&main, &["extra"]), project.join("extra.hthr"));
    let missing = Roots::new(&project, &Err("no library".into())).unwrap();
    assert_eq!(missing.resolve_import_path(&main, &["std", "value"]).unwrap(), project.join("std/value.hthr"));
    assert_eq!(missing.resolve_import_path(&main, &["std", "missing"]).unwrap_err(), "cannot import std::missing: no library");
}

#[test]
fn adding_an_entry_keeps_the_imports_already_read() {
    use heather_k1_modules::files::{Search, Source, discover_all};
    let home = Cache::new();
    let dir = &home.0;
    let (first, extra, both) = (dir.join("first.hthr"), dir.join("extra.hthr"), dir.join("both.hthr"));
    fs::write(&both, "fn value() -> Nat { 1 }").unwrap();
    fs::write(&first, "import both;").unwrap();
    fs::write(&extra, "import both; import first;").unwrap();
    let expected = discover_all(&[&first, &extra, &both], dir).unwrap();
    let start = Search::start(&[&first], dir).unwrap();
    assert_eq!(start.files().len(), 2);
    assert!(!start.files()[0].entry);
    fs::write(&both, "fn value() -> Nat { 2 }").unwrap();
    let files = start.with_entry(&extra).unwrap().with_entry(&both).unwrap().into_files();
    let view = |f: Source| (f.path, f.name, f.text, f.imports, f.entry, f.library);
    assert!(files.into_iter().map(view).eq(expected.into_iter().map(view)));
    let fresh = Search::start(&[&first], dir).unwrap();
    assert!(fresh.files()[0].text.contains("2"));
    fs::write(&extra, "import extra;").unwrap();
    assert!(fresh.with_entry(&extra).err().unwrap().contains("import cycle"));
}

const CORE: &str = "
    fn step(x: Nat) -> Nat { x }
    theorem witness(): 1 == 1 { Refl(1) }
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
    assert_eq!(m["arith"].id("arith","right"), Some(1));
    // It didn't look at the theorem, and only what it loaded has a number in it.
    assert_eq!(m["arith"].id("core","witness"), None);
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
    assert_ne!(old.key(), new.key());
    b.verify_segment_arena("app", 10_000_000).unwrap();
    b.verify_segment_arena("core", 10_000_000).unwrap();
    for name in ["list","arith","app"] { assert_eq!(a.modules[name].key(), b.modules[name].key()) }
    checked(&c.diamond(CORE), &[]);
}

#[test]
fn transparent_and_signature_edits() {
    let c = Cache::new();
    let a = c.diamond(CORE);
    let b = c.diamond(&CORE.replace("{ x }", "{ Succ(x) }"));
    checked(&b, &["core","list","arith","app"]);
    let (old, new) = (&a.modules["core"].declarations()[0], &b.modules["core"].declarations()[0]);
    assert_eq!(a.modules["core"].row_ty(0).unwrap(), b.modules["core"].row_ty(0).unwrap());
    assert_ne!(old.unfolding, new.unfolding);
    assert_ne!(old.interface, new.interface);
    // Back and forth between two versions takes no check at all.
    for core in [CORE, &CORE.replace("{ x }", "{ Succ(x) }"), CORE] { checked(&c.diamond(core), &[]) }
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
        (vec![("bad","theorem bad(): 0 == 1 { Refl() }")], "bad"),
        (vec![("bad","fn broken(")], "expected"),
    ] {
        assert!(build(&c.0, &sources).unwrap_err().to_string().contains(msg));
    }
    let b = build(&c.0, &[("a","import b::c; fn f(x: A) -> A { x }"),("b::c","axiom A: Sort;")]).unwrap();
    assert_eq!(b.modules["a"].id("b::c","A"), Some(0));
    assert!(b.modules["b::c"].body(0).unwrap().is_none());
}

#[test]
fn corrupt_cache_recovers() {
    let c = Cache::new();
    let b = c.diamond(CORE);
    let seg = &b.modules["core"];
    let original = seg.read_k1db().unwrap();
    // Corrupting the cold opaque proof pack fails proof reads & local replay, not importers.
    let (cold_path, cold_off, cold_len) = seg.cold_slice().unwrap();
    let mut cold_bytes = fs::read(&cold_path).unwrap();
    cold_bytes[cold_off as usize + cold_len as usize - 1] ^= 0xff;
    fs::write(&cold_path, &cold_bytes).unwrap();
    assert!(seg.body(1).is_err());
    assert!(b.verify_segment_arena("core", 10_000_000).is_err());
    b.verify_segment_arena("app", 10_000_000).unwrap();
    // Truncating the shared cold pack is detected on open() and rebuilds affected modules cleanly.
    fs::write(&cold_path, b"").unwrap();
    let rebuilt = c.diamond(CORE);
    assert!(rebuilt.checked.contains("core"));
    assert_eq!(rebuilt.modules["core"].read_k1db().unwrap(), original);
    // Corrupting any byte inside core's hot slice only invalidates core, leaving siblings in the same pack cached.
    let mut cur = rebuilt;
    for index in [0usize, 36, 90, cur.modules["core"].hot_slice().2 as usize - 1] {
        let (hot_path, hot_off, _) = cur.modules["core"].hot_slice();
        let mut damaged = fs::read(hot_path).unwrap();
        damaged[hot_off as usize + index] ^= 0xff;
        fs::write(hot_path, damaged).unwrap();
        cur = c.diamond(CORE);
        checked(&cur, &["core"]);
        assert_eq!(cur.modules["core"].read_k1db().unwrap(), original);
    }
    cur.modules["core"].overwrite_k1db(b"K1S1").unwrap();
    checked(&c.diamond(CORE), &["core"]);
    checked(&c.diamond(CORE), &[]);
}

#[test]
fn opacity_and_failed_proof_edits() {
    let c = Cache::new();
    let core = "theorem sealed(): Nat { 1 }";
    let app = "import core; fn useIt() -> Nat { sealed }";
    build(&c.0, &[("core", core), ("app", app)]).unwrap();
    let bad = build(&c.0, &[("core", "theorem sealed(): Nat { Nat }"), ("app", app)]);
    assert!(bad.unwrap_err().to_string().contains("core"));
    let leak = "import core; theorem leak(): sealed == 1 { Refl() }";
    let err = build(&c.0, &[("core", core), ("app", leak)]).unwrap_err();
    assert!(err.to_string().contains("app"));
    checked(&build(&c.0, &[("core", core), ("app", app)]).unwrap(), &[]);
}

#[test]
fn k1db_rows_and_wrong_source_recovery() {
    let c = Cache::new();
    let source = "axiom a: Nat; theorem t: Nat { 1 }";
    let load = |src| build(&c.0, &[("m", src)]).unwrap();
    let original = load(source);
    assert!(original.modules["m"].cold_slice().is_some());
    let bytes = original.modules["m"].read_k1db().unwrap();
    let db = heather_k1_store::Segment::open(&bytes).unwrap();
    assert_eq!(db.len(), 3);
    // The key, the registry hash, that it loaded nothing, that it asked whether
    // an import has another `Nat`, that it read no registrations, that nobody learned anything, and no warnings.
    let header = db.get(0).unwrap().interface().unwrap().to_vec();
    assert_eq!(header.len(), 32 + 32 + (4 + 32) + (4 + 8 + 3 + 4) + (4 + 4 + 1 + 4 + 32) + 4 + 4);
    assert_eq!(header[32 + 32 + 36..][..4 + 8 + 3], *b"\x01\0\0\0\x03\0\0\0\0\0\0\0Nat");
    assert!(db.get(1).unwrap().body().unwrap().is_empty());
    assert!(!db.get(2).unwrap().body().unwrap().is_empty());

    let edited = load("axiom a: Nat; theorem t: Nat { 2 }");
    original.modules["m"].overwrite_k1db(&edited.modules["m"].read_k1db().unwrap()).unwrap();
    let repaired = load(source);
    checked(&repaired, &["m"]);
    assert_eq!(repaired.modules["m"].read_k1db().unwrap(), bytes);
    repaired.modules["m"].overwrite_k1db(&bytes[..bytes.len() - 1]).unwrap();
    checked(&load(source), &["m"]);
    checked(&load(source), &[]);
}

const FUEL: u64 = 10_000_000;

#[test]
fn project_replay_links_diamond_once_and_preserves_cutoff() {
    let c = Cache::new();
    let cold = c.diamond(CORE);
    let warm = c.diamond(CORE);
    let edited = c.diamond(&CORE.replace("Refl(1)", "Refl(step(1))"));
    checked(&cold, &["core", "arith", "list", "app"]);
    checked(&warm, &[]);
    checked(&edited, &["core"]);
    for build in [&cold, &warm, &edited] {
        // The batch order puts arith before list, unlike app's import order.
        build.verify_project_arena(FUEL).unwrap();
        build.verify_project_k1(FUEL).unwrap();
        assert!(build.modules.values().all(|s| s.decoded_bodies() == 0));
    }
    assert_eq!(cold.modules["core"].interface(), edited.modules["core"].interface());
    for name in ["list", "arith", "app"] {
        assert_eq!(cold.modules[name].key(), edited.modules[name].key());
    }
}

#[test]
fn project_replay_checks_pinned_proof_after_atomic_repair() {
    let c = Cache::new();
    let old = c.diamond(CORE);
    let seg = &old.modules["core"];
    let original = seg.read_k1db().unwrap();
    let (cold_path, cold_off, cold_len) = seg.cold_slice().unwrap();
    let mut damaged_cold = fs::read(&cold_path).unwrap();
    damaged_cold[cold_off as usize + cold_len as usize - 1] ^= 1;
    fs::write(&cold_path, damaged_cold).unwrap();
    // Also flip the hot K1DB magic byte so open() detects corruption and repairs into a new pack.
    let (hot_path, hot_off, _) = seg.hot_slice();
    let mut damaged_hot = fs::read(hot_path).unwrap();
    damaged_hot[hot_off as usize] ^= 1;
    fs::write(hot_path, damaged_hot).unwrap();
    old.verify_segment_arena("app", FUEL).unwrap();
    let fails = || {
        let err = old.verify_project_arena(FUEL).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert_eq!(old.modules["core"].decoded_bodies(), 0);
    };
    fails();
    let repaired = c.diamond(CORE);
    checked(&repaired, &["core"]);
    assert_eq!(repaired.modules["core"].read_k1db().unwrap(), original);
    repaired.verify_project_arena(FUEL).unwrap();
    fails(); // The original handle still points at the damaged cold pack slice.
    checked(&c.diamond(CORE), &[]);
}

#[test]
fn project_kernels_agree_on_checked_and_ill_typed_wire() {
    use heather_k1::{Node, wire};
    use heather_k1_store as store;

    let c = Cache::new();
    let load = || build(&c.0, &[
        ("a", "axiom x: Nat; theorem t: Nat { x }"),
        ("b", "axiom x: Nat; fn useX -> Nat { x }"),
    ]).unwrap();
    let valid = load();
    valid.verify_project_k1(FUEL).unwrap();
    valid.verify_project_arena(FUEL).unwrap();
    assert!(valid.verify_project_k1(0).is_err());
    assert!(valid.verify_project_arena(0).is_err());

    // Repack a well-formed declaration with the original type and valid
    // K1DB checksums so both kernels must reject Nat as a proof of Nat.
    let bytes = valid.modules["a"].read_k1db().unwrap();
    let db = store::Segment::open(&bytes).unwrap();
    let mut rows: Vec<_> = (0..db.len()).map(|i| {
        let row = db.get(i).unwrap();
        store::Decl { kind: row.kind, flags: row.flags,
            interface: row.interface().unwrap(), body: row.body().unwrap() }
    }).collect();
    let mut decls = wire::decode(rows[2].body).unwrap();
    let Decl::Def { body, .. } = &mut decls[0] else { unreachable!() };
    *body = Node::Nat.expr();
    let wrong = wire::encode(&decls).unwrap();
    rows[2].body = &wrong;
    valid.modules["a"].overwrite_k1db(&store::encode(&rows).unwrap()).unwrap();
    let invalid = load();
    checked(&invalid, &[]);
    for result in [invalid.verify_project_k1(FUEL), invalid.verify_project_arena(FUEL)] {
        assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::InvalidData);
    }
}

#[test]
fn filesystem_diamond_reuses_opaque_interfaces() {
    let c = Cache::new();
    let entry = c.0.join("app.hthr");
    fs::create_dir(c.0.join("lib")).unwrap();
    fs::write(&entry, "import lib::left; import lib::right;
        fn both(x: Nat) -> Nat { left(right(x)) }").unwrap();
    for side in ["left", "right"] {
        fs::write(c.0.join(format!("lib/{side}.hthr")), format!(
            "import self::base; fn {side}(x: Nat) -> Nat {{ step(x) }}")).unwrap();
    }
    let base = c.0.join("lib/base.hthr");
    fs::write(&base, CORE).unwrap();
    let check = || heather_k1_modules::build_file(&c.0, &entry, None).unwrap();
    let cold = check();
    checked(&cold, &["lib::base", "lib::left", "lib::right", "app"]);
    cold.verify_project_k1(10_000_000).unwrap();
    checked(&check(), &[]);
    fs::write(base, CORE.replace("Refl(1)", "Refl(step(1))")).unwrap();
    let edit = check();
    checked(&edit, &["lib::base"]);
    edit.verify_project_k1(10_000_000).unwrap();
}

#[test]
fn default_edit_rebuilds_caller_like_cold_build() {
    use heather_k1::Node::{Const, NatLit};

    let cache = Cache::new();
    let cold = Cache::new();
    let project = |dir: &Cache, pick: &str| build(&dir.0, &[
        ("a", pick),
        ("b", "import a; fn answer -> Nat { pick() }"),
    ]).unwrap();
    let answer = |build: &Build| {
        let mut env = Env::default();
        for (module, name) in [("a", "pick"), ("b", "answer")] {
            let seg = &build.modules[module];
            let id = seg.id(module, name).unwrap();
            env.add(seg.body(id).unwrap().unwrap(), 10_000).unwrap();
        }
        let id = build.modules["b"].id("b", "answer").unwrap();
        env.whnf(0, &Const(id, vec![]).expr(), 10_000).unwrap()
    };

    let first = project(&cache, "fn pick(x: Nat := 1) -> Nat { x }");
    assert_eq!(answer(&first), NatLit(1).expr());
    checked(&project(&cache, "fn pick(x: Nat := // default\n 1) -> Nat { x }"), &[]);

    let edited = "fn pick(x: Nat := 2) -> Nat { x }";
    let warm = project(&cache, edited);
    checked(&warm, &["a", "b"]);
    let fresh = project(&cold, edited);
    assert_eq!(answer(&warm), NatLit(2).expr());
    assert_eq!(answer(&warm), answer(&fresh));
    assert_eq!(warm.modules["b"].interface(), fresh.modules["b"].interface());
    checked(&project(&cache, edited), &[]);
}

#[test]
fn universe_reorder_rebuilds_default_caller_like_cold_build() {
    let cache = Cache::new();
    let project = |dir: &Cache, binders: &str| build(&dir.0, &[
        ("a", &format!("axiom seed.[u]: Nat;
            fn pick.[{binders}](x: Nat := seed.[u]) -> Nat {{ x }}")),
        ("b", "import a; fn answer -> Nat { pick.[0,1]() }"),
    ]).unwrap();
    let first = project(&cache, "u,v");
    checked(&project(&cache, "u,v"), &[]);
    let warm = project(&cache, "v,u");
    checked(&warm, &["a", "b"]);
    let cold = project(&Cache::new(), "v,u");
    let answer = |b: &Build| b.modules["b"].declarations()[0].unfolding.unwrap();
    assert_ne!(answer(&first), answer(&warm));
    assert_eq!(answer(&warm), answer(&cold));
    assert_eq!(warm.modules["b"].interface(), cold.modules["b"].interface());
}

#[test]
fn bind_arrow_spacing_invalidates_warm_cache() {
    let cache = Cache::new();
    let src = "inductive Bind { seq(x: Nat, f: (0 == 0) -> Nat) }
        fn f -> Bind { let h: 0 = 0 <- 0; 0 }";
    let project = |dir: &Cache, src: &str| build(&dir.0, &[("a", src)]);
    project(&cache, src).unwrap();
    checked(&project(&cache, src).unwrap(), &[]);
    let spaced = src.replace("<-", "< -");
    let cold = project(&Cache::new(), &spaced).unwrap_err();
    let warm = project(&cache, &spaced).unwrap_err();
    assert_eq!(warm.to_string(), cold.to_string());
}

#[test]
fn generic_spacing_rejects_stale_cache_like_cold_build() {
    for body in ["fn answer -> Nat { id<Nat>(0) }",
                 "fn pick(x: Nat := id<Nat>(0)) -> Nat { x }"] {
        let cache = Cache::new();
        let project = |dir: &Cache, src: &str| build(&dir.0, &[
            ("a", &format!("fn id<A>(x: A) -> A {{ x }} {src}")),
        ]);
        project(&cache, body).unwrap();
        let spaced = body.replace("id<", "id <");
        let cold = project(&Cache::new(), &spaced).unwrap_err();
        let warm = project(&cache, &spaced).unwrap_err();
        assert_eq!(warm.to_string(), cold.to_string());
    }
}

const NOMINAL: &str = "
    inductive Color.[u,v]() { Red, Blue }
    coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
    theorem witness: 1 == 1 { Refl(1) }
";

fn verify_nominals(b: &Build) {
    b.verify_project_k1(FUEL).unwrap();
    b.verify_project_arena(FUEL).unwrap();
    for name in b.modules.keys() {
        b.verify_segment(name, FUEL).unwrap();
        b.verify_segment_arena(name, FUEL).unwrap();
    }
    assert!(b.modules.values().all(|s| s.decoded_bodies() == 0));
}

#[test]
fn universe_arities_follow_slots_across_imports_and_blocks() {
    let cache = Cache::new();
    let sources = [
        ("base", NOMINAL),
        ("mid", "import base; axiom a.[u](): Nat;
            inductive Flag { On }
            axiom b.[u,v](): Nat; axiom c(): Nat;"),
        ("app", "import mid; fn answer -> Nat { b.[0,1] }"),
    ];
    for expected in [&["base", "mid", "app"][..], &[]] {
        let b = build(&cache.0, &sources).unwrap();
        checked(&b, expected);
        let arities = |name: &str| b.modules[name].declarations().iter()
            .map(|sig| sig.univ_params).collect::<Vec<_>>();
        assert_eq!(arities("base"), [2, 2, 2, 3, 0, 0, 0, 1, 0]);
        assert_eq!(arities("mid"), [1, 0, 0, 1, 2, 0]);
        verify_nominals(&b);
    }
}

#[test]
fn nominal_file_diamond_cutoff_and_interface_edits() {
    use heather_k1_modules::build_file;
    let c = Cache::new();
    let write = |name: &str, src: &str| fs::write(c.0.join(format!("{name}.hthr")), src).unwrap();
    write("left", "import base;
        fn from(n: Nat) -> Stream(Nat) {
            corec Stream n { tail => λ (k: Nat) => Succ(k), head => λ (k: Nat) => k }
        }");
    // Right follows left in project replay but has no left slots of its own.
    write("right", "import base;
        inductive Shade { Dark }
        inductive Paint { Coat(s: Shade) }
        coinductive Layer { color: Shade }
        fn paint -> Paint { Coat(Dark) }");
    write("app", "import right; import left;
        fn sample -> Nat { from(0).tail.head }
        fn copy -> Paint { paint }
        theorem ok: sample == 1 { witness }");
    let load = |base: &str| {
        write("base", base);
        let b = build_file(&c.0.join("cache"), &c.0.join("app.hthr"), None).unwrap();
        verify_nominals(&b);
        b
    };
    let all = &["base", "left", "right", "app"];
    let cold = load(NOMINAL);
    checked(&cold, all);
    let base = &cold.modules["base"];
    assert_eq!(base.id("base", "Color::rec"), Some(3));
    assert_eq!(base.id("base", "Stream::head"), Some(5));
    assert_eq!(base.id("base", "Stream::corec"), Some(7));
    assert!(matches!(base.body(0).unwrap(), Some(Decl::IndBlock(_))));
    assert!(matches!(base.body(4).unwrap(), Some(Decl::CoInd(_))));
    checked(&load(NOMINAL), &[]);
    let (cold_path, cold_off, cold_len) = base.cold_slice().unwrap();
    let mut damaged_cold = fs::read(&cold_path).unwrap();
    damaged_cold[cold_off as usize + cold_len as usize - 1] ^= 1;
    fs::write(&cold_path, damaged_cold).unwrap();
    let (hot_path, hot_off, _) = base.hot_slice();
    let mut damaged_hot = fs::read(hot_path).unwrap();
    damaged_hot[hot_off as usize] ^= 1;
    fs::write(hot_path, damaged_hot).unwrap();
    cold.verify_segment("app", FUEL).unwrap();
    cold.verify_segment_arena("app", FUEL).unwrap();
    assert!(cold.verify_segment("base", FUEL).is_err());
    assert!(cold.verify_segment_arena("base", FUEL).is_err());
    checked(&load(NOMINAL), &["base"]);
    checked(&load(&NOMINAL.replace("Red,", "Red, // trivia
")), &[]);
    let edit = load(&NOMINAL.replace("Refl(1)", "Refl()"));
    checked(&edit, &["base"]);
    assert_eq!(base.interface(), edit.modules["base"].interface());
    // Only `left` and `app` look at streams, and nobody else looks at colors.
    for (before, after, misses) in [
        ("Blue", "Green", &["base"][..]), ("Blue", "Blue, Green", &["base"]), ("Red, Blue", "Blue, Red", &["base"]),
        ("head: A, tail: Stream(A)", "tail: Stream(A), head: A", &["base", "left", "app"]),
        ("u,v", "v,u", &["base"]),
    ] {
        load(NOMINAL);
        let edited = load(&NOMINAL.replace(before, after));
        checked(&edited, misses);
        assert_ne!(base.interface(), edited.modules["base"].interface());
    }
}

#[test]
fn cached_mutual_and_indexed_eliminators() {
    let c = Cache::new();
    let sources = [
        ("types", "mutual {
            inductive Expr() { Lit, Seq(s: Stmt) }
            inductive Stmt() { Print(e: Expr) }
        }
        inductive Vec(A: Sort): Nat -> Sort {
            VNil: Vec(A, 0), VCons(n: Nat, x: A, tail: Vec(A, n)): Vec(A, Succ(n))
        }
        coinductive Tick(A: Sort): Nat -> Sort { value: A, next: Tick(A, 1) }"),
        ("use", "import types;
        fn depth(e: Expr) -> Nat {
            match e { Lit => 0, Seq(_, ih) => Succ(ih), Print(_, ih) => Succ(ih) }
        }
        fn size(n: Nat, v: Vec(Nat,n)) -> Nat {
            match v { VNil => 0, VCons(_, _, _, ih) => Succ(ih) }
        }
        fn ticks(A: Sort, x: A) -> Tick(A, 0) {
            corec Tick x { value => λ (i: Nat, s: A) => s, next => λ (i: Nat, s: A) => s }
        }
        theorem observe: ticks(Nat, 7).next.value == 7 { Refl() }"),
    ];
    verify_nominals(&build(&c.0, &sources).unwrap());
    let warm = build(&c.0, &sources).unwrap();
    checked(&warm, &[]);
    verify_nominals(&warm);
    assert_eq!(warm.modules["types"].id("types", "Stmt::rec"), Some(6));
    assert!(warm.verify_segment("types", 0).is_err());
    assert!(warm.verify_segment_arena("types", 0).is_err());
}

#[test]
fn nominal_cache_rejects_stale_keys_wrong_kinds_and_inconsistent_blocks() {
    use heather_k1_store as store;
    let c = Cache::new();
    let src = NOMINAL.replace("Red,", "Red(x: Nat),").replace("head: A", "head: Nat");
    let load = || build(&c.0, &[("types", src.as_str()), ("user", "import types;")]).unwrap();
    let valid = load();
    let bytes = valid.modules["types"].read_k1db().unwrap();
    let db = store::Segment::open(&bytes).unwrap();
    for case in 0..7 {
        let mut rows: Vec<_> = (0..db.len()).map(|i| {
            let r = db.get(i).unwrap();
            store::Decl { kind: r.kind, flags: r.flags,
                interface: r.interface().unwrap(), body: r.body().unwrap() }
        }).collect();
        let mut interface;
        match case {
            0 => rows[0].interface = &[0; 32],
            1 => rows[1].kind = rows[5].kind,
            _ => {
                // Cases 2/3 are ill-typed. Cases 4–6 are valid blocks with
                // stale generated signatures. Recompute all store checksums.
                let row = &mut rows[if case % 2 == 0 { 1 } else { 5 }];
                interface = row.interface[..64].to_vec();
                let mut ds = heather_k1::wire::decode(&row.interface[64..]).unwrap();
                let bad = heather_k1::Node::NatLit(0).expr();
                let unit = heather_k1::FieldDecl::Plain(
                    heather_k1::Node::Unit(heather_k1::LevelExpr::zero()).expr());
                match &mut ds[1] {
                    Decl::IndBlock(b) if case == 6 => b.univ_params += 1,
                    Decl::IndBlock(b) if case == 4 => b.members[0].ctors[0].fields[0] = unit,
                    Decl::CoInd(b) if case == 5 => b.fields[0] = unit,
                    Decl::IndBlock(b) => b.params.push(bad),
                    Decl::CoInd(b) => b.params[0] = bad,
                    _ => unreachable!(),
                }
                interface.extend(heather_k1::wire::encode(&ds).unwrap());
                row.interface = &interface;
            }
        }
        valid.modules["types"].overwrite_k1db(&store::encode(&rows).unwrap()).unwrap();
        if case >= 2 {
            let corrupt = build(&c.0, &[("types", src.as_str())]).unwrap();
            checked(&corrupt, &[]);
            for result in [
                corrupt.verify_segment("types", FUEL),
                corrupt.verify_segment_arena("types", FUEL),
                corrupt.verify_project_k1(FUEL),
                corrupt.verify_project_arena(FUEL),
            ] {
                let err = result.unwrap_err();
                if case >= 4 {
                    assert!(err.to_string().contains("generated signature"), "{err}");
                }
            }
            valid.modules["types"].overwrite_k1db(&bytes).unwrap();
            continue
        }
        let repaired = load();
        checked(&repaired, &["types"]);
        assert_eq!(repaired.modules["types"].read_k1db().unwrap(), bytes);
        checked(&load(), &[]);
    }
}

#[test]
fn telescope_changes_invalidate_consumers_with_unchanged_slot_names() {
    let c = Cache::new();
    let load = |src: &str| {
        let b = build(&c.0, &[("base", src), ("consumer", "import base; theorem i: I == I { Refl() } theorem c: C == C { Refl() }"),
            ("idle", "import base; fn one -> Nat { 1 }")]).unwrap();
        verify_nominals(&b);
        b
    };
    let src = "inductive I(p: Nat): Nat -> Sort { At(i: Nat): I(p, i) }
        coinductive C(p: Nat): Nat -> Sort { value: Nat }";
    let original = load(src);
    for changed in [
        src.replace("I(p: Nat)", "I(p: Unit)"),
        src.replace("I(p, i)", "I(p, Succ(i))"),
        src.replace("C(p: Nat)", "C(p: Unit)"),
        src.replace("Nat -> Sort { value", "Unit -> Sort { value"),
        src.replace("value: Nat", "value: Unit"),
    ] {
        let b = load(&changed);
        checked(&b, &["base", "consumer"]);
        assert_ne!(b.modules["base"].interface(), original.modules["base"].interface());
        checked(&load(&changed), &[]);
    }
}

#[test]
fn wave6_entry() {
    let c = Cache::new();
    let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../k1-corpus/wave6/entry.hthr");
    for misses in [20, 0] {
        let b = heather_k1_modules::build_file(&c.0, &entry, None).unwrap();
        assert_eq!(b.modules.len(), 20);
        assert_eq!(b.checked.len(), misses);
        b.verify_project_arena(FUEL).unwrap();
        b.verify_project_k1(FUEL).unwrap();
        b.verify_segment_arena("entry", FUEL).unwrap();
        b.verify_segment("entry", FUEL).unwrap();
    }
}

const TACTIC_A: &str = "
    fn keep(x: Nat) -> Nat { x }
    theorem start(x: Nat): x == x { by omega }
    theorem chain(x: Nat): x == x { have low: x <= x := by linarith; Refl() }
    theorem witness(): 1 == 1 { Refl(1) }
";
const TACTIC_B: &str = "
    import a;
    theorem again(x: Nat): x + 0 == x { by omega }
    theorem order(x: Nat): x == x { have low: x <= x := by linarith; Refl() }
    theorem use_a(): 1 == 1 { witness }
";

#[test]
fn shared_tactics_and_opaque_edits() {
    let c = Cache::new();
    let load = |a: &str, b: &str, misses: &[&str]| {
        let build = build(&c.0, &[("a", a), ("b", b), ("app", "import b; theorem app(): 1 == 1 { use_a }")]).unwrap();
        checked(&build, misses);
        build.verify_project_arena(FUEL).unwrap();
        build.verify_project_k1(FUEL).unwrap();
        build.verify_segment_arena("b", FUEL).unwrap();
        build.verify_segment("b", FUEL).unwrap();
        assert!(build.modules.values().all(|m| m.decoded_bodies() == 0));
        assert_eq!(build.modules["app"].id("b", "use_a"), Some(0));
        build
    };
    let cold = load(TACTIC_A, TACTIC_B, &["a", "b", "app"]);
    let warm = load(TACTIC_A, TACTIC_B, &[]);
    for build in [&cold, &warm] {
        let a = &build.modules["a"];
        assert_eq!(a.id("a", "start"), Some(61));
        assert_eq!(a.id("a", "chain"), Some(62));
        assert_eq!(a.declarations().len(), 60 + 4);
        assert_eq!(build.modules["b"].declarations().len(), 3);
    }
    let a = TACTIC_A.replace("Refl(1)", "Refl(keep(1))");
    let b = TACTIC_B.replace("{ witness }", "{ Refl(1) }");
    let edit_a = load(&a, TACTIC_B, &["a"]);
    let edit_b = load(&a, &b, &["b"]);
    for (name, edit) in [("a", edit_a), ("b", edit_b)] {
        let old = &cold.modules[name];
        let new = &edit.modules[name];
        assert_eq!(old.interface(), new.interface());
        assert_ne!(old.declarations().last().unwrap().proof, new.declarations().last().unwrap().proof);
    }
    load(&a, &b, &[]);

    // Removing both producers from A transfers installation to B.
    let plain = a.replace("by omega", "Refl(x)").replace("have low: x <= x := by linarith; ", "");
    // `app` uses only a theorem that says the same.
    let moved = load(&plain, &b, &["a", "b"]);
    assert_eq!(moved.modules["a"].declarations().len(), 4);
    assert_eq!(moved.modules["b"].declarations().len(), 60 + 3);
    load(&plain, &b, &[]);
}

#[test]
fn tactic_cache_rejects_corrupt_counts() {
    use heather_k1_store as store;
    let c = Cache::new();
    let load = || build(&c.0, &[("a", TACTIC_A), ("b", TACTIC_B)]).unwrap();
    let valid = load();
    let bytes = valid.modules["a"].read_k1db().unwrap();
    let db = store::Segment::open(&bytes).unwrap();
    for case in 0..3 {
        let mut rows: Vec<_> = (0..db.len()).map(|i| {
            let r = db.get(i).unwrap();
            store::Decl { kind: r.kind, flags: r.flags,
                interface: r.interface().unwrap(), body: r.body().unwrap() }
        }).collect();
        let mut header = rows[0].interface.to_vec();
        match case {
            0 => {
                // After the key, registry hash, what it loaded, what it asked for, what it read,
                // two counts and the first offset comes the producer width.
                let number = |at: usize| u32::from_le_bytes(header[at..][..4].try_into().unwrap()) as usize;
                let mut width = 32 + 32 + 4 + 32;
                let asked = number(width);
                width += 4;
                for _ in 0..asked {
                    width += 8 + number(width);
                    width += 4 + 4 * number(width);
                }
                width += 4 + 4 + 1 + 4 + 32;
                width += 4 + 4 + 4;
                assert_eq!(header[width], 60);
                header[width] -= 1;
                rows[0].interface = &header;
            }
            1 => { rows.remove(2); }
            _ => { rows.insert(2, store::Decl { ..rows[2] }); }
        }
        valid.modules["a"].overwrite_k1db(&store::encode(&rows).unwrap()).unwrap();
        let repaired = load();
        checked(&repaired, &["a"]);
        assert_eq!(repaired.modules["a"].read_k1db().unwrap(), bytes);
        checked(&load(), &[]);
    }
}

#[test]
fn missing_entire_omega_installation_rebuilds() {
    use heather_k1_store as store;
    let c = Cache::new();
    let load = || build(&c.0, &[("m", "theorem t(x: Nat): x == x { by omega }")]).unwrap();
    let original = load();
    let bytes = original.modules["m"].read_k1db().unwrap();
    let db = store::Segment::open(&bytes).unwrap();
    assert_eq!(db.len(), 1 + 60 + 1);
    // Keep the key and the complete theorem row, then recompute K1DB checksums.
    let mut rows = [0, 61].map(|i| {
        let r = db.get(i).unwrap();
        store::Decl { kind: r.kind, flags: r.flags,
            interface: r.interface().unwrap(), body: r.body().unwrap() }
    });
    rows[0].interface = &rows[0].interface[..32];
    original.modules["m"].overwrite_k1db(&store::encode(&rows).unwrap()).unwrap();
    let repaired = load();
    checked(&repaired, &["m"]);
    assert_eq!(repaired.modules["m"].read_k1db().unwrap(), bytes);
    repaired.verify_project_arena(FUEL).unwrap();
    repaired.verify_project_k1(FUEL).unwrap();
    let warm = load();
    checked(&warm, &[]);
    assert_eq!(warm.modules["m"].decoded_bodies(), 0);
}

#[test]
fn independent_sibling_tactic_orders() {
    let a = "theorem a(x: Nat): x == x { by omega } theorem ac(x: Nat): x == x { have low: x <= x := by linarith; Refl() }";
    let b = "theorem bc(x: Nat): x == x { have low: x <= x := by linarith; Refl() } theorem b(x: Nat): x == x { by omega }";
    let edit_a = a.replace("{ by omega }", "{ have same: x == x := by omega; same }");
    let edit_b = b.replace("Refl() }", "low }").replace("x == x { have low: x <= x := by linarith; low", "x == x { have low: x <= x := by linarith; have same: x == x := Refl(); same");
    for imports in ["import A; import B;", "import B; import A;"] {
        let c = Cache::new();
        let app = format!("{imports} theorem left(x: Nat): x == x {{ a(x) }}
            theorem right(x: Nat): x == x {{ bc(x) }}");
        let load = |a: &str, b: &str, misses: &[&str]| {
            let build = build(&c.0, &[("A", a), ("B", b), ("app", &app)]).unwrap();
            checked(&build, misses);
            assert_eq!(build.modules["A"].id("A", "a"), Some(60));
            assert_eq!(build.modules["B"].id("B", "bc"), Some(60));
            assert_eq!(build.modules["app"].id("app", "left"), Some(2));
            build.verify_project_arena(FUEL).unwrap();
            build.verify_project_k1(FUEL).unwrap();
            build.verify_segment_arena("app", FUEL).unwrap();
            build.verify_segment("app", FUEL).unwrap();
            assert!(build.modules.values().all(|m| m.decoded_bodies() == 0));
            build
        };
        let cold = load(a, b, &["A", "B", "app"]);
        load(a, b, &[]);
        for (name, row, edited) in [("A", 60, load(&edit_a, b, &["A"])),
            ("B", 60, load(&edit_a, &edit_b, &["B"]))] {
            let old = &cold.modules[name];
            let new = &edited.modules[name];
            assert_eq!(old.interface(), new.interface());
            assert_ne!(old.declarations()[row].proof, new.declarations()[row].proof);
        }
        load(&edit_a, &edit_b, &[]);
    }
}

#[test]
fn registry_sidecar_lifecycle_and_diamond_cutoff() {
    let cache = Cache::new();
    let project = |extra: &str| build(&cache.0, &[
        ("top", "import left; import right; fn useX -> Nat { x }"),
        ("left", "import core; axiom z: Nat; register native z;"),
        ("right", "import core; register native x;"),
        ("core", &format!("axiom x: Nat; register native x; fn two -> Nat {{ 2 }} theorem two_is: two == 2 {{ Refl() }} {extra}")),
    ]).unwrap();
    let cold = project("");
    let base = &cold.modules["core"];
    assert!(base.path().is_file());
    assert_eq!(base.load_registry().unwrap(), base.registry_delta);
    let top = &cold.modules["top"];
    assert!(top.registry_delta.is_empty());
    assert_eq!(top.load_registry().unwrap(), top.registry_delta);
    let warm = project("");
    checked(&warm, &[]);
    let rows = warm.modules["top"].registry_view.table("native");
    assert_eq!(rows.iter().map(|r| r.head.as_str()).collect::<Vec<_>>(), ["x", "z"]);
    assert_eq!(top.visible(rows[1].decl_id).unwrap().name, "z");
    assert_eq!(warm.modules["top"].registry_view, top.registry_view);
    for corrupt in [false, true] {
        if corrupt { base.overwrite_k1db(b"broken").unwrap() }
        else { base.remove_from_cache().unwrap() }
        checked(&project(""), &["core"]);
        assert_eq!(project("").modules["core"].load_registry().unwrap(), base.registry_delta);
    }
    let changed = project("register grind two_is;");
    checked(&changed, &["core"]);
    assert_eq!(changed.modules["top"].registry_view.table("grind").len(), 1);
    assert!(build(&cache.0, &[("bad", "register native missing;")]).is_err());
}

#[test]
fn linked_imports_track_reads_and_relocate_pure_hits() {
    let cache = Cache::new();
    let project = |extra: &str| build(&cache.0, &[
        ("base", &format!("class Pick(A: Sort) {{ pick: A -> A -> A }}
            axiom Other(A: Sort): Sort;
            inst fn left -> Pick(Nat) {{ Pick::mk(λ (x: Nat, y: Nat) => x) }}
            designation + := Pick::pick; {extra}")),
        ("pure", "import base; fn one -> Nat { 1 } fn two -> Nat { Succ(one) } register native two;"),
        ("user", "import base; fn selected -> Nat { 1 + 2 }"),
        ("app", "import pure; import user; fn copy -> Nat { two } fn both -> Nat { selected }"),
    ]).unwrap();
    let cold = project("");
    checked(&project(""), &[]);
    let base = &cold.modules["base"];
    assert_eq!(base.registry_delta.designations[0].op, "+");
    assert_eq!(base.registry_delta.instances[0].specificity, 1);
    assert!(cold.modules["user"].registry_reads.classes.contains("Pick"));
    assert!(cold.modules["pure"].registry_reads.is_empty());
    let extra = "inst axiom unrelated: Other(Nat);";
    let warm = project(extra);
    checked(&warm, &["base"]);
    let pure = &warm.modules["pure"];
    let prior = &cold.modules["pure"];
    assert_eq!(prior.key(), pure.key());
    // No number in it depends on what else its imports have.
    assert_eq!(prior.load_registry().unwrap(), prior.registry_delta);
    assert_eq!(pure.load_registry().unwrap(), pure.registry_delta);
    assert_eq!(pure.id("pure", "two"), Some(pure.registry_delta.entries[0].decl_id));
    assert_eq!(pure.id("pure", "two").unwrap(), cold.modules["pure"].id("pure", "two").unwrap());
    warm.verify_project_arena(10_000_000).unwrap();
    warm.verify_project_k1(10_000_000).unwrap();
    std::thread::scope(|scope| {
        for layout in ["", extra] {
            scope.spawn(move || {
                for _ in 0..4 {
                    let b = project(layout);
                    let seg = &b.modules["pure"];
                    let delta = seg.load_registry().unwrap();
                    assert_eq!(Some(delta.entries[0].decl_id), seg.id("pure", "two"));
                    b.verify_project_k1(10_000_000).unwrap();
                }
            });
        }
    });
    checked(&project(extra), &[]);
    checked(&project(""), &[]);
    let changed = project("instance Pick(Nat) { pick := λ (x: Nat, y: Nat) => y }");
    checked(&changed, &["base", "user", "app"]);
    assert_ne!(cold.modules["user"].interface(), changed.modules["user"].interface());
    changed.verify_project_k1(10_000_000).unwrap();
}

#[test]
fn instance_body_invalidates_search_and_explicit_references_only() {
    let cache = Cache::new();
    let project = |value: u32| build(&cache.0, &[
        ("dict", &format!("class D {{ value: Nat }}
            inst fn d -> D {{ D::mk({value}) }} fn read(inst x: D) -> Nat {{ x.value }}")),
        ("explicit", "import dict; fn direct -> Nat { d.value }"),
        ("inferred", "import dict; fn selected -> Nat { read }"),
        ("pure", "import dict; fn unchanged -> Nat { 42 }"),
    ]).unwrap();
    let old = project(1);
    let new = project(2);
    checked(&new, &["dict", "explicit", "inferred"]);
    assert_eq!(old.modules["dict"].registry_delta, new.modules["dict"].registry_delta);
    checked(&project(2), &[]);
}

#[test]
fn derivation_sidecars() {
    let cache = Cache::new();
    let compile = |target| build(&cache.0, &[
        ("base", target),
        ("std::core::bool", "inductive Bool { False, True }
            fn Bool::and(a, b: Bool) -> Bool { match a { False => False, True => b } }
            class DecEq(A: Sort(0)) { eq_bit: A -> A -> Bool, eq_cases: (x: A, y: A) -> (R: Bool -> Sort(0)) -> (x == y -> R(True)) -> ((x == y -> Empty) -> R(False)) -> R(eq_bit(x, y)) }"),
        ("std::core::equality", "import std::core::bool;
            fn DecEq::of(implicit A: Sort(0), test: A -> A -> Bool, cases: (x: A, y: A) -> (R: Bool -> Sort(0)) -> (x == y -> R(True)) -> ((x == y -> Empty) -> R(False)) -> R(test(x, y))) -> DecEq(A) { DecEq::mk(test, cases) }
            fn DecEq::cases(implicit A: Sort(0), inst d: DecEq(A), x: A, y: A, R: Bool -> Sort(0), yes: x == y -> R(True), no: (x == y -> Empty) -> R(False)) -> R(d.eq_bit(x, y)) { d.eq_cases(x, y, R, yes, no) }"),
        ("proof", "import base; import std::core::equality; generate ext(P); inductive C { A, B } generate decidable_eq(C);"),
        ("app", "import proof; theorem useExt(a: P): a == a { P::ext(a, a, Refl(), Refl()) }"),
    ]).unwrap();
    let src = "struct P { x: Nat, y: Nat }";
    let cold = compile(src);
    let proof = &cold.modules["proof"];
    let delta = proof.load_registry().unwrap();
    assert_eq!(delta.entries.len(), 2);
    assert_eq!(proof.id("proof", "P::ext"), Some(delta.entries[0].decl_id));
    let warm = compile(src);
    checked(&warm, &[]);
    warm.verify_segment_arena("app", 100_000_000).unwrap();
    assert_eq!(delta, warm.modules["proof"].registry_delta);
    // Corrupting the segment (which carries the inlined delta) triggers a clean recheck.
    proof.overwrite_k1db(b"corrupt").unwrap();
    checked(&compile(src), &["proof"]);
    let changed = compile("struct P { x: Nat, y: Unit }");
    let new = &changed.modules["proof"].registry_delta;
    assert_ne!(new.entries[0].payload_hash, delta.entries[0].payload_hash);
    assert_eq!(new.entries[1].payload_hash, delta.entries[1].payload_hash);
}

/// What a module derives for a type stays, whatever numbers the parts of that type have.
#[test]
fn derived_for_a_type_with_imported_parts() {
    let cache = Cache::new();
    let load = |base: &str| build(&cache.0, &[
        ("base", base),
        ("types", "import base; struct Outer { inner: Inner, y: Nat }"),
        ("own", "import base; struct Pair { a: Inner, b: Inner } generate ext(Pair);"),
        ("other", "import types; generate ext(Outer);"),
    ]).unwrap();
    checked(&load("fn first -> Nat { 0 } struct Inner { x: Nat }"), &["base", "types", "own", "other"]);
    let more = load("fn first -> Nat { 0 } fn new -> Nat { 0 } struct Inner { x: Nat } fn last -> Nat { 0 }");
    checked(&more, &["base"]);
    more.verify_project_arena(100_000_000).unwrap();
    more.verify_project_k1(100_000_000).unwrap();
    checked(&load("fn first -> Nat { 0 } struct Inner { x: Unit }"), &["base", "types", "own", "other"]);
}

#[test]
fn termination_helpers_across_siblings() {
    let cache = Cache::new();
    let project = |proof: &str| build(&cache.0, &[
        ("app", "import loops; import measured;
            theorem use_step(k: Nat): f(Succ(k)) == f(k) { f_eq(Succ(k)) }"),
        ("loops", "fn drain(n: Nat) -> Nat decreases n {
            match n { Zero => 0, Succ(k) => drain(k) }
        }"),
        ("measured", &format!("fn f(n: Nat) -> Nat decreases n {{
            match n {{ Zero => 0, Succ(k) => f(k) }}
        }}
        theorem step(k: Nat): f(Succ(k)) == f(k) {{ f_eq(Succ(k)) }}
        fn run(n, m: Nat) -> Nat decreases n {{
            match n {{ Zero => f(m), Succ(k) => run(k, m) }}
        }}
        theorem result(): 0 == 0 {{ {proof} }}")),
    ]).unwrap();
    for (proof, misses) in [
        ("Refl()", &["app", "loops", "measured"][..]),
        ("Refl()", &[][..]),
        ("Refl(0)", &["measured"][..]),
    ] {
        let b = project(proof);
        checked(&b, misses);
        b.verify_project_k1(100_000_000).unwrap();
        b.verify_project_arena(100_000_000).unwrap();
        b.verify_segment_arena("app", 100_000_000).unwrap();
    }
}

// Stage just the reachable sources so that test callers and proof edits use
// the same filesystem resolver as --root lib without writing into the checkout.
fn std_project(cache: &Cache, name: &str, source: &str) -> Build {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib").canonicalize().unwrap();
    let entry = cache.0.join(format!("{name}.hthr"));
    fs::write(&entry, source).unwrap();
    let entry = entry.canonicalize().unwrap();
    let files = heather_k1_modules::files::discover(&entry, Some(&root), source.into()).unwrap();
    let names: std::collections::BTreeSet<_> = files.iter().map(|file| if file.path == entry { name.into() } else { file.name.clone() }).collect();
    for file in files {
        if file.path != entry {
            let dest = cache.0.join(file.path.strip_prefix(&root).unwrap());
            fs::create_dir_all(dest.parent().unwrap()).unwrap();
            fs::write(dest, file.text).unwrap();
        }
    }
    let build = heather_k1_modules::build_file(&cache.0, &entry, Some(&cache.0)).unwrap();
    // The build has each module that is imported, and no other.
    assert_eq!(build.modules.keys().cloned().collect::<std::collections::BTreeSet<_>>(), names);
    build
}

fn cache_path(cache: &Cache, module: &str) -> PathBuf { cache.0.join(module.replace("::", "/")).with_extension("hthr") }

// Change a theorem body without depending on its spelling or binder names.
fn edit_proof(source: &str) -> Option<String> {
    use heather_syntax_v2::{Item, parse_file};
    let ast = parse_file(source);
    let span = ast.decls.iter().find_map(|d| match d.kind.item {
        Item::Theorem(_, _, body) => Some(ast[body].span),
        _ => None,
    })?;
    let mut edited = source.to_owned();
    edited.replace_range(span.start as usize..span.end as usize,
        &format!("{{ let cacheProbe = 0; {} }}", &source[span]));
    Some(edited)
}

#[test]
fn aggregate_imports_when() {
    let c = Cache::new();
    let b = std_project(&c, "aggregate", "import std::core::when;");
    // Each module has a row for each instance and `register` in its source. It has
    // more if a class extends another one, or if they are derived.
    let mut seen = (0, 0);
    for (name, module) in &b.modules {
        let source = fs::read_to_string(cache_path(&c, name)).unwrap();
        let ast = heather_syntax_v2::parse_file(&source);
        let instances = ast.decls.iter().filter(|d| d.kind.instance).count();
        let entries = ast.decls.iter().filter(|d| matches!(d.kind.item, heather_syntax_v2::Item::Register(..))).count();
        let rows = &module.registry_delta;
        assert!(rows.instances.len() >= instances && rows.entries.len() >= entries, "{name}: {instances} {entries} {rows:?}");
        seen = (seen.0 + instances, seen.1 + entries);
    }
    assert!(seen.0 > 0 && seen.1 > 0);
}

/// What calls leave out of a law, and the parameters of a section, reach
/// importers, from the cache too.
#[test]
fn laws_and_sections_reach_importers() {
    let c = Cache::new();
    let class = "class Eqv<A> { same as ≈: A -> A -> Sort, flip: ∀ { x, y: A }, x ≈ y -> y ≈ x }
        section<K: Eqv>(x: K) { theorem again({ y: K }, h: x ≈ y): x ≈ y { K.flip(K.flip(h)) } }";
    let app = "import class; theorem use<K: Eqv>({ x, y: K }, h: x ≈ y): y ≈ x { K.flip(again(x, h)) }";
    checked(&build(&c.0, &[("app", app), ("class", class)]).unwrap(), &["class", "app"]);
    let app = format!("{app} theorem more<K: Eqv>({{ x, y: K }}, h: x ≈ y): y ≈ x {{ K.flip(h) }}");
    checked(&build(&c.0, &[("app", &app), ("class", class)]).unwrap(), &["app"]);
    let more = class.replace("section<K: Eqv>(x: K)", "section<K: Eqv>({ x: K })");
    assert!(build(&c.0, &[("app", &app), ("class", &more)]).is_err());
}

/// A struct applied without its types can stand in a statement that others use.
#[test]
fn structs_without_their_types_reach_importers() {
    let c = Cache::new();
    let base = "struct Fixed<K>(f: K -> K, x: K) { same: f(x) == x }
        theorem back<K>({ f: K -> K }, { x: K }, h: Fixed(f, x)): f(x) == x { h.same }";
    let app = "import base; theorem again<K>(f: K -> K, x: K, h: Fixed(f, x)): f(x) == x { back(h) }";
    checked(&build(&c.0, &[("app", app), ("base", base)]).unwrap(), &["base", "app"]);
}

/// The instance for `<K: Eqv>` comes before parameters in braces. An importer
/// that looks for it after them has to compile the whole file again.
#[test]
fn bounds_before_hidden_parameters_reach_importers() {
    let c = Cache::new();
    let eqv = "class Eqv<A> { same as ≈: A -> A -> Sort, symm: ∀ { x, y: A }, x ≈ y -> y ≈ x }
        theorem turn<K: Eqv>({ x, y: K }, h: x ≈ y): y ≈ x { K.symm(h) }";
    let app = "import eqv; theorem use<K: Eqv>(x, y: K, h: x ≈ y): y ≈ x { turn(h) }";
    let built = build(&c.0, &[("app", app), ("eqv", eqv)]).unwrap();
    assert_eq!(built.modules["app"].restarts, 0);
}

/// `narrow` is only for a small `α` (constrained by its statement), and says
/// nothing about the `α` of `put`, which has the same place in the text. The
/// real error comes through.
#[test]
fn a_narrow_theorem_leaves_its_namespace_alone() {
    let c = Cache::new();
    let base = "fn small_id({ α: Type }, x: α) -> α { x }
        theorem kept({ α: Type }, x: α): x == x { Refl() }
        struct Box<α> { value: α }
        namespace Box<α> {
            theorem narrow(b: Box<α>): small_id(b) == b { kept(b) }
            fn put(x: α) -> Box<α> { Box { value: x } }
        }";
    build(&c.0, &[("base", base)]).unwrap();
    let app = "import base; theorem wrong(x: Nat): Box::put(x).value == Succ(x) { Refl() }";
    let error = build(&c.0, &[("app", app), ("base", base)]).unwrap_err().to_string();
    assert!(error.contains("both sides compute to the same value"), "{error}");
}

/// A class that needs another one brings it along, from the cache too.
#[test]
fn needs_of_a_class_reach_importers() {
    let c = Cache::new();
    let eqv = "class Eqv<A> { same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x }";
    let order = "import eqv; class Order<A: Eqv> { lt as <: A -> A -> Sort, congr: ∀ { x, y, z: A }, x < y -> y ≈ z -> x < z }";
    let app = "import order; theorem use<K: Order>(x, y: K, h: x < y): x < y { K.congr(h, K.refl(y)) }";
    checked(&build(&c.0, &[("app", app), ("eqv", eqv), ("order", order)]).unwrap(), &["eqv", "order", "app"]);
    let app = format!("{app} theorem more<K: Order>(x, y: K, h: x < y): x < y {{ use(x, y, h) }}");
    checked(&build(&c.0, &[("app", &app), ("eqv", eqv), ("order", order)]).unwrap(), &["app"]);
}

/// A statement can say that a type is small, also of one with a bound (`Type + Eqv`).
/// After a mistake all imports are stated again, and it is the mistake that is reported.
#[test]
fn small_types_with_bounds_are_stated_again() {
    let c = Cache::new();
    let eqv = "class Eqv<A> { same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x }
        fn small_id({ α: Type }, x: α) -> α { x }
        theorem kept({ α: Type }, x: α): x == x { Refl() }
        theorem narrow<K: Type + Eqv>(x: K): x == x { kept(x) }
        namespace Both<K: Eqv, I> {
            theorem any(x: K, i: I): i == i { Refl() }
            theorem second(x: K, i: I): small_id(i) == i { kept(i) }
        }";
    let app = "import eqv; import base; theorem wrong<K: Type + Eqv>(x: K): x ≈ x { narrow(x) }";
    let err = build(&c.0, &[("app", app), ("base", "theorem other: 1 == 1 { Refl() }"), ("eqv", eqv)]).unwrap_err();
    assert!(err.to_string().contains("type mismatch"), "{err}");
}

#[test]
fn type_plus_withheld_class_reports_the_class() {
    let c = Cache::new();
    let hidden = "priv class Secret<A> { val: A }";
    let app = "import hidden; theorem bad<A: Type + Secret>(x: A): x == x { Refl() }";
    let err = build(&c.0, &[("app", app), ("hidden", hidden)]).unwrap_err().to_string();
    assert!(err.contains("name `Secret` is private or not exported"), "{err}");
    assert!(!err.contains("name `Type`"), "{err}");
}

#[test]
fn namespace_cutoff() {
    let c = Cache::new();
    let run = |proof| build(&c.0, &[
        ("base", &format!("namespace A {{ fn f(x: Nat) -> Nat {{ x }}
            namespace B {{ theorem ok: f(1) == 1 {{ {proof} }} }} }}")),
        ("app", "import base; theorem useIt: A::f(1) == 1 { A::B::ok }"),
    ]).unwrap();
    let first = run("Refl()");
    checked(&first, &["app", "base"]);
    checked(&run("Refl()"), &[]);
    let edit = run("Refl(1)");
    checked(&edit, &["base"]);
    assert_eq!(first.modules["base"].interface(), edit.modules["base"].interface());
    edit.verify_segment_arena("app", 10_000_000).unwrap();
}

#[test]
fn proof_constrains_inferred_universe() {
    let c = Cache::new();
    // A theorem proof cannot silently narrow an inferred statement universe.
    let err = build(&c.0, &[
        ("a", "axiom small(T: Sort, x: T): x == x;
               theorem specialized<T>(x: T): x == x { small(T, x) }"),
    ]).unwrap_err().to_string();
    assert!(err.contains("universe mismatch"), "{err}");

    // Constraining `T` in the statement (or via `<T: Type>`) specializes cleanly.
    let b = build(&c.0, &[
        ("a", "axiom small(T: Sort, x: T): x == x;
               theorem specialized<T: Type>(x: T): x == x { small(T, x) }"),
        ("b", "import a; theorem useIt: 1 == 1 { specialized(1) }"),
    ]).unwrap();
    assert_eq!(b.modules["a"].declarations()[1].univ_params, 0);
}

/// The theorems of a namespace share the syntax of `A`, and the statement of one
/// of them can make its own `A` small. The others keep theirs when a module starts
/// over with all imports, as it does to report an error.
#[test]
fn theorems_of_a_namespace_have_universes_of_their_own() {
    let cache = Cache::new();
    let part = "axiom small(T: Sort, x: T): x == x;
        fn small_id({ T: Type }, x: T) -> T { x }
        namespace N<A> {
            theorem open(x: A): x == x { Refl(x) }
            theorem narrowed(x: A): small_id(x) == x { small(A, x) }
            theorem last(x: A): x == x { Refl(x) }
        }";
    let project = build(&cache.0, &[("a", part), ("b", "import a; theorem used: 1 == 1 { N::open(1) }")]).unwrap();
    let params = |name: &str| project.modules["a"].declarations().iter().find(|d| d.name == name).unwrap().univ_params;
    assert_eq!(["N::open", "N::narrowed", "N::last"].map(params), [1, 0, 1]);
    let error = format!("{:?}", build(&cache.0, &[("a", part), ("b", "import a; theorem wrong: 1 == 2 { N::open(1) }")]).err().unwrap());
    assert!(error.contains("type mismatch"), "{error}");
}

/// After an error, a module is checked again with all of its imports, and these
/// are stated without their proofs.
#[test]
fn a_proof_that_narrows_a_bound_hides_no_error() {
    let c = Cache::new();
    let base = "class One<A> { one: A }
        axiom small(T: Sort, x: T): x == x;
        theorem narrow<M: Type + One>(x: M): x == x { small(M, x) }
        theorem wide<M: One>(x: M): x == x { Refl() }
        theorem mixed<A, M: Type + One, n: Nat>(a: A, x: M): x == x { small(M, x) }";
    let run = |app: &str| build(&c.0, &[("base", base), ("app", app)]);
    let b = run("import base; theorem use(x: Nat): x == x { small(Nat, x) }").unwrap();
    let universes = |name: &str| b.modules["base"].declarations().iter().find(|d| d.name == name).unwrap().univ_params;
    assert_eq!((universes("narrow"), universes("wide"), universes("mixed")), (0, 1, 1));
    let error = run("import base; fn wrong -> Nat { nonsense }").unwrap_err().to_string();
    assert!(error.contains("unknown name `nonsense`"), "{error}");
}

#[test]
fn qualified_instance_reference_invalidates_consumer() {
    let cache = Cache::new();
    let run = |n: u32| build(&cache.0, &[
        ("dict", &format!("class D {{ value: Nat }}
            namespace A {{ inst fn d -> D {{ D::mk({n}) }} }}")),
        ("explicit", "import dict; fn direct -> Nat { A::d.value }"),
        ("pure", "import dict; fn unchanged -> Nat { 42 }"),
    ]).unwrap();
    run(1);
    checked(&run(2), &["dict", "explicit"]);
}

#[test]
fn namespace_generator_resolves_parent_scope() {
    let c = Cache::new();
    let run = || build(&c.0, &[
        ("base", "namespace A { struct P { x: Nat } }"),
        ("proof", "import base; namespace A { namespace B { generate ext(P); } }"),
        ("app", "import proof; theorem applyExt(a: A::P): a == a { A::P::ext(a, a, Refl()) }"),
    ]).unwrap();
    let b = run();
    assert!(b.modules["proof"].id("proof", "A::P::ext").is_some());
    checked(&run(), &[]);
}

#[test]
fn inline_arithmetic_and_specialized_universes_replay() {
    let cache = Cache::new();
    let sources = [
        ("a", "theorem commute(x,y: Nat): x * y == y * x { ring() }
               axiom small(T: Sort, x: T): x == x;
               theorem mixed<A: Type, B>(x: A,y: B): x == x { small(A,x) }
               theorem weak(x,y: Nat,h: x <= y): x <= y { linarith() }"),
        ("b", "import a; theorem ok: 1 == 1 { mixed(1,2) }"),
    ];
    for expected in [&["a","b"][..], &[]] {
        let project = build(&cache.0, &sources).unwrap();
        checked(&project, expected);
        let mixed = project.modules["a"].declarations().iter().find(|d| d.name == "mixed").unwrap();
        assert_eq!(mixed.univ_params, 1);
        project.verify_project_k1(100_000_000).unwrap();
    }
}

#[test]
fn an_import_from_disk_gives_the_same_bytes() {
    let cache = Cache::new();
    let sources = [
        ("a", "axiom small(T: Sort, x: T): x == x;
               theorem specialized<T: Type>(x: T): x == x { small(T, x) }
               theorem start(x: Nat): x == x { omega() }
               theorem bound(x: Nat): x <= x { omega() }
               theorem product(x,y: Nat): x * y == y * x { ring() }"),
        ("b", "import a; theorem useIt: 1 == 1 { specialized(1) }
               theorem useBound(x: Nat): x <= x { bound(x) }"),
    ];
    let cold = build(&cache.0, &sources).unwrap();
    checked(&cold, &["a", "b"]);
    let bytes = cold.modules["b"].read_k1db().unwrap();
    cold.modules["b"].remove_from_cache().unwrap();
    let replayed = build(&cache.0, &sources).unwrap();
    checked(&replayed, &["b"]);
    assert_eq!(replayed.modules["b"].read_k1db().unwrap(), bytes);
    replayed.verify_project_arena(FUEL).unwrap();
    replayed.verify_project_k1(FUEL).unwrap();
}

#[test]
fn qualified_header_and_registered_diamond() {
    let c = Cache::new();
    let load = |proof: &str, header: &str| build(&c.0, &[
        ("base", &format!("{header}
            theorem A::step(x: Nat): f(x) == x {{ {proof} }}
            register tactic A::step;
            register grind_reduce A::step;")),
        ("left", "import base; fn l -> Nat { 1 }"),
        ("right", "import base; fn r -> Nat { 2 }"),
        ("top", "import left; import right;
            theorem a(x: Nat): A::f(x) == x { by step(x) }
            theorem b(x: Nat): A::f(x) == x { by grind(reduce) }"),
    ]).unwrap();
    let h = "fn A::f(x: Nat) -> Nat { x }";
    let b = load("Refl()", h);
    let view = &b.modules["top"].registry_view;
    assert_eq!(view.table("tactic").len(), 1);
    let rule = view.table("GrindRule")[0].grind_rule().unwrap();
    assert_eq!((rule.group, rule.trigger), ("reduce", "A::f"));
    assert_eq!(b.modules["base"].load_registry().unwrap(), b.modules["base"].registry_delta);
    b.verify_project_k1(10_000_000).unwrap();
    checked(&load("Refl()", h), &[]);
    checked(&load("Refl(x)", h), &["base"]);
    checked(&load("Refl(x)", "namespace A { fn f(x: Nat) -> Nat { x } }"), &["base"]);
    assert!(build(&c.0, &[("bad", "fn wrong -> Nat { 1 } register tactic wrong;")]).is_err());
}

#[test]
fn inherited_dictionary_import() {
    let c = Cache::new();
    let src = [
        ("base", "class ToNat<C> { toNat: C -> Nat }
            class X<C> extends ToNat<C> { y: C }
            fn read<C>(inst d: ToNat<C>, c: C) -> Nat { d.toNat(c) }"),
        ("user", "import base; fn inherited<C>(inst d: X<C>, c: C) -> Nat { read(c) }"),
    ];
    let b = build(&c.0, &src).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    checked(&build(&c.0, &src).unwrap(), &[]);
}

#[test]
fn import_bool_taut() {
    let cache = Cache::new();
    let run = |proof| std_project(&cache, "use_it", &format!("import std::tactic::sat::bool_taut; {proof}"));
    let theorem = "theorem commute(a,b: Bool): Bool::and(a,b) == Bool::and(b,a) { by bool_taut() }";
    let b = run(theorem);
    assert_eq!(b.modules["use_it"].registry_view.table("tactic").len(), 1);
    b.verify_project_k1(10_000_000).unwrap();
    checked(&run(theorem), &[]);
    checked(&run("theorem idem(a: Bool): Bool::and(a,a) == a { by bool_taut() }"), &["use_it"]);
}

#[test]
fn imported_numeric_carriers() {
    let cache = Cache::new();
    let run = || std_project(&cache, "proof", "import std::num::rat;
        theorem signed(x,y,z: Int, h: Int::Le(x,y), k: Int::Le(y,z)): Int::Le(x,z) { by omega() }
        theorem linear(x: Int): Int::Le(x,x) { by linarith() }
        theorem products(n, k: Nat): Rat::Same(Rat::mk(OfNat(n * k), k), Rat::mk(OfNat(k * (2 * n)), 2 * k + 1)) { by ring }
        theorem below(x: Nat): Rat::Same(Rat::mk(NegSucc(x), 0), Rat::mk(NegSucc(x + x + 1), 1)) { by ring }
        theorem fractions(x: Nat): Rat::Same(Rat::mk(OfNat(x),0), Rat::mk(OfNat(x+x),1)) { by ring() }");
    run().verify_project_k1(10_000_000).unwrap();
    checked(&run(), &[]);
}

#[test]
fn nominal_qualified_header_cutoff() {
    let c = Cache::new();
    let load = |header| build(&c.0, &[
        ("base", header),
        ("user", "import base; fn x -> A::B::D { A::B::D::mk(0) }"),
    ]).unwrap();
    let before = load("struct A::B::D { x: Nat }");
    let after = load("namespace A { namespace B { struct D { x: Nat } } }");
    checked(&after, &["base"]);
    assert_eq!(before.modules["base"].interface(), after.modules["base"].interface());
}

#[test]
fn rule_group_selection_and_removal() {
    let cache = Cache::new();
    let load = |directive: &str, group: &str| build(&cache.0, &[
        ("rules", &format!("axiom f(x: Nat): Nat; axiom reduce(x: Nat): f(x) == x; {directive}")),
        ("app", &format!("import rules; theorem t(x: Nat): f(x) == x {{ by grind({group}) }}")),
    ]);
    let rule = "register grind_arith reduce;";
    load(rule, "arith").unwrap();
    assert!(load(rule, "other").is_err());
    assert!(load("", "arith").is_err());
    load("register grind reduce;", "").unwrap();
}

#[test]
fn private_and_interface_diamond() {
    let c = Cache::new();
    let owner = "priv fn hidden -> Nat { 0 }
        priv theorem secret: hidden == 0 { Refl() }
        interface fn value -> Nat { hidden }
        theorem spec: value == 0 { Refl() }";
    let run = |src: &str, app: &str| build(&c.0, &[
        ("base", src), ("left", "export base::{value, spec};"),
        ("right", "import base; fn copy -> Nat { value }"),
        ("app", app),
    ]);
    let app = "import left; import right; theorem law: value == 0 { spec }";
    let first = run(owner, app).unwrap();
    let seg = &first.modules["app"];
    // It doesn't even load what it can't see through, or what it doesn't mention.
    assert_eq!(seg.id("base", "hidden"), None);
    assert_eq!(seg.id("base", "value"), Some(0));
    assert_eq!(seg.id("base", "spec"), Some(1));
    assert_eq!(seg.id("right", "copy"), None);
    let base = &first.modules["base"];
    assert!(!base.declarations()[2].reducible());
    assert!(matches!(base.body(2).unwrap(), Some(Decl::Def { reducible: false, .. })));
    for src in [
        owner.replace("{ 0 }", "{ Zero }").replace("= Refl();", "= Refl(0);"),
        owner.replace("{ hidden }", "{ 0 }"),
        owner.replace("{ 0 }", "{ (λ (n: Nat) => n)(0) }"),
    ] {
        let b = run(&src, app).unwrap();
        checked(&b, &["base"]);
        assert_eq!(seg.key(), b.modules["app"].key());
        b.verify_project_k1(10_000_000).unwrap();
        b.verify_project_arena(10_000_000).unwrap();
        for name in ["base", "app"] {
            b.verify_segment(name, 10_000_000).unwrap();
            b.verify_segment_arena(name, 10_000_000).unwrap();
        }
    }
    for bad in ["fn leak -> Nat { hidden }", "theorem leak: value == 0 { secret }"] {
        let err = run(owner, &format!("import left; import right; {bad}")).unwrap_err();
        assert!(err.to_string().contains("private"), "{err}");
    }
    let bad = "import base; theorem bad: value == 0 { Refl() }";
    for src in [owner, &owner.replace("{ hidden }", "{ Zero }")] {
        assert!(build(&c.0, &[("base", src), ("bad", bad)]).is_err());
    }
}

#[test]
fn selective_facade_and_direct_path() {
    let c = Cache::new();
    let run = |facade: &str, app: &str| build(&c.0, &[
        ("base", "fn a -> Nat { 1 } namespace N { fn b -> Nat { 2 } } priv fn c -> Nat { 3 }"),
        ("other", "fn d -> Nat { 4 }"), ("api", facade), ("app", app),
    ]);
    let one = "import other; export base::{a};";
    let two = "import other; export base::{a, N::b};";
    let app = "import api; fn read -> Nat { a }";
    let first = run(one, app).unwrap();
    assert!(first.modules["api"].declarations().is_empty());
    checked(&run(one, app).unwrap(), &[]);
    // `app` never asked for `N::b`.
    checked(&run(two, app).unwrap(), &["api"]);
    let read_b = "import api; fn read -> Nat { N::b }";
    run(two, read_b).unwrap();
    for name in ["N::b", "d", "c"] {
        let err = run(one, &format!("import api; fn read -> Nat {{ {name} }}")).unwrap_err();
        assert!(err.to_string().contains("not exported"), "{err}");
    }
    assert!(run("export base::{c};", app).is_err());
    run("export import base;", read_b).unwrap();
    let both = run(one, "import api; import base; fn read -> Nat { N::b }").unwrap();
    assert_eq!(both.modules["app"].id("base", "N::b"), Some(0));
    assert_eq!(both.modules["app"].id("app", "read"), Some(1));
    both.verify_project_k1(10_000_000).unwrap();
    both.verify_project_arena(10_000_000).unwrap();
}

#[test]
fn interface_decreases_keeps_equation_local() {
    let c = Cache::new();
    let owner = "interface fn f(n: Nat) -> Nat decreases n {
        match n { Zero => 0, Succ(k) => f(k) }
    }
    theorem step(k: Nat): f(Succ(k)) == f(k) { f_eq(Succ(k)) }";
    let run = |proof: &str| build(&c.0, &[("base", owner), ("app", &format!(
        "import base; theorem law(k: Nat): f(Succ(k)) == f(k) {{ {proof} }}"))]);
    let b = run("step(k)").unwrap();
    b.verify_project_arena(100_000_000).unwrap();
    b.verify_project_k1(100_000_000).unwrap();
    assert!(run("f_eq(Succ(k))").unwrap_err().to_string().contains("private"));
}

#[test]
fn facade_excludes_colliding_lemmas() {
    let c = Cache::new();
    let sources = [
        ("nat", "fn helper -> Nat { 1 } fn a -> Nat { helper }"),
        ("int", "fn helper -> Nat { 2 } fn b -> Nat { helper }"),
        ("common", "export nat::{a}; export int::{b};"),
        ("app", "import common; theorem law: b == 2 { Refl() } theorem other: a == 1 { Refl() }"),
    ];
    let b = build(&c.0, &sources).unwrap();
    let app = &b.modules["app"];
    assert_eq!(app.id("nat", "helper"), Some(0));
    assert_eq!(app.id("int", "helper"), Some(2));
    b.verify_project_arena(10_000_000).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    let mut edited = sources;
    edited[3].1 = "import common; theorem law: a == 1 { Refl() }";
    checked(&build(&c.0, &edited).unwrap(), &["app"]);
}

#[test]
fn type_selection_and_whole_module_facades() {
    let c = Cache::new();
    let run = |app: &str| build(&c.0, &[
        ("list", "inductive Items { Empty } fn size -> Nat { 0 }"),
        ("data", "export list::{Items};"),
        ("nat", "fn common -> Nat { 1 } fn n -> Nat { common }"),
        ("int", "fn common -> Nat { 2 } fn i -> Nat { common }"),
        ("numbers", "export import nat; export import int;"),
        ("app", app),
    ]);
    let b = run("import data; import numbers; fn xs -> Items { Empty }
        theorem one: n == 1 { Refl() } theorem two: i == 2 { Refl() }").unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    for name in ["common", "size"] {
        assert!(run(&format!("import data; import numbers; fn bad -> Nat {{ {name} }}"))
            .unwrap_err().to_string().contains("not exported"));
    }
}

// A client of the facade passes values across all five library areas.
fn std_client(cache: &Cache) -> Build {
    std_project(cache, "client", "import std::std;
        fn combined() -> Pair<Option<Bool>, Bool> {
            let cs: List<List<Nat>> := [[0], [1]];
            let sat := check(formula_of(cs), cd_refutation(cs, 1, 3));
            let ring := match RSub(RMul(RAtom(0), RAtom(1)), RMul(RAtom(1), RAtom(0))).norm() {
                PZero => true,
                PTerm(_, _, _) => false,
            };
            let xs := Cons(sat, Nil);
            Pair::swap(Pair::mk(ring, Cons(Nat::eq_bool(xs.len(), 1), Nil).get(0)))
        }
        theorem combined_ok(): combined().fst == Some(true) { Refl() }")
}


// Exercise the actual shared graph instead of the former per-directory
// cache fixtures. Edit one proof in each theorem-bearing source and require
// all other modules (including the downstream caller) to remain warm.
fn std_cache() {
    let cache = Cache::new();
    let cold = std_client(&cache);
    for area in ["algebra", "core", "data", "num", "tactic"] {
        assert!(cold.modules.keys().any(|name| name.starts_with(&format!("std::{area}::"))), "std::std has nothing of {area}");
    }
    // Nothing that was elaborated is thrown away.
    for (name, segment) in &cold.modules { assert_eq!(segment.restarts, 0, "{name}"); }
    assert_eq!(cold.checked, cold.modules.keys().cloned().collect());
    let rebuild = || heather_k1_modules::build_file(
        &cache.0, &cache.0.join("client.hthr"), Some(&cache.0)
    ).unwrap();
    checked(&rebuild(), &[]);
    let path = cache.0.join("client.hthr");
    let before = fs::read_to_string(&path).unwrap();
    fs::write(&path, "import std::std; fn tiny -> Bool { true }").unwrap();
    let tiny = rebuild();
    checked(&tiny, &["client"]);
    let client = &tiny.modules["client"];
    assert!(client.visible(5000).is_some());
    assert!(client.id("client", "tiny").unwrap() < 100);
    assert!(client.hydrated < 100);
    fs::write(path, before).unwrap();
    let mut edits = std::collections::BTreeSet::new();
    for (name, segment) in &cold.modules {
        assert_eq!(segment.load_registry().unwrap(), segment.registry_delta);
        if !name.starts_with("std::") { continue }
        let path = cache_path(&cache, name);
        if let Some(edited) = edit_proof(&fs::read_to_string(&path).unwrap()) {
            fs::write(path, edited).unwrap();
            edits.insert(name.clone());
        }
    }
    assert!(!edits.is_empty());
    let changed = rebuild();
    assert_eq!(changed.checked, edits);
    for name in edits {
        let old = &cold.modules[&name];
        let new = &changed.modules[&name];
        assert_eq!(old.interface(), new.interface(), "{name}");
        assert!(old.declarations().iter().zip(new.declarations())
            .any(|(a, b)| a.proof != b.proof), "{name}");
    }
    // The library test in k1-cli has the reference kernel check `cold`.
    changed.verify_project_k1(100_000_000).unwrap();
    for build in [&cold, &changed] { build.verify_project_arena(100_000_000).unwrap(); }
}

#[test]
fn std_facade_opaque_edits() {
    std::thread::Builder::new().stack_size(128 << 20)
        .spawn(std_cache).unwrap().join().unwrap();
}

#[test]
fn sparse_facade_preserves_wire_and_tracks_unfolding_reads() {
    let cache = Cache::new();
    let mut src: String = (0..5100).map(|i| format!("fn spare{i} -> Nat {{ 0 }}\n")).collect();
    src.push_str("fn used -> Nat { spare89 } theorem sealed: used == 0 { Refl() }");
    let run = |src: &str, client: &str| build(&cache.0, &[("large", src),
        ("api", "export import large;"), ("client", client)]).unwrap();
    run(&src, "import api; fn cold -> Nat { 1 }");
    let client = "import api; theorem check: used == 0 { Refl() }";
    let edited = run(&src, client);
    checked(&edited, &["client"]);
    let seg = &edited.modules["client"];
    assert_eq!(seg.visible(5101).unwrap().name, "sealed");
    assert_eq!(seg.id("client", "check"), Some(2));
    assert_eq!(seg.hydrated, 2);
    let opened = heather_k1_modules::open(&cache.0, &[("large", &src), ("api", "export import large;"), ("client", client)]).unwrap();
    opened.with_client("client", |session| {
        // What a definition unfolds to always comes with it.
        assert_eq!(session.check("import api; fn copy -> Nat { used }")?, 2);
        assert_eq!(session.check("import api; theorem t: used == 0 { sealed }")?, 3);
        assert!(session.check("import api; theorem bad: used == 1 { Refl() }").is_err());
        Ok(())
    }).unwrap();
    edited.verify_project_arena(FUEL).unwrap();
    edited.verify_project_k1(FUEL).unwrap();
    let unused = src.replacen("{ 0 }", "{ 1 }", 1);
    let unchanged = run(&unused, client);
    assert!(!unchanged.checked.contains("client"));
    assert_eq!(unchanged.modules["client"].hydrated, 0);
    let changed = unused.replace("spare89 }", "spare90 }");
    assert!(run(&changed, client).checked.contains("client"));
}

#[test]
fn compact_registry_and_nominal_imports() {
    let cache = Cache::new();
    let padding: String = (0..150).map(|i| format!("fn extra{i} -> Nat {{ 0 }}\n")).collect();
    let base = format!("{padding}
        class Pick(A: Sort) {{ pick: A -> A -> A }}
        inst fn left -> Pick(Nat) {{ Pick::mk(λ (x: Nat, y: Nat) => x) }}
        designation + := Pick::pick;
        class ToNat<C> {{ toNat: C -> Nat }}
        class X<C> extends ToNat<C> {{ y: C }}
        fn read<C>(inst d: ToNat<C>, c: C) -> Nat {{ d.toNat(c) }}
        coinductive Stream(A: Sort) {{ head: A, tail: Stream(A) }}
        fn f(x: Nat) -> Nat {{ x }}
        theorem reduce(x: Nat): f(x) == x {{ Refl() }}
        register tactic reduce;
        register grind_arith reduce;");
    let run = |app: &str| build(&cache.0, &[("base", &base), ("app", app)]).unwrap();
    run("import base;");
    for (src, table) in [
        ("fn choose -> Nat { 1 + 2 }", ""),
        ("fn inherited<C>(inst d: X<C>, c: C) -> Nat { read(c) }", ""),
        ("fn first(s: Stream(Nat)) -> Nat { s.head }", ""),
        ("theorem t(x: Nat): f(x) == x { by reduce(x) }", "tactic"),
        ("theorem t(x: Nat): f(x) == x { by grind(arith) }", "GrindRule"),
    ] {
        let b = run(&format!("import base; {src}"));
        let app = &b.modules["app"];
        assert!(app.hydrated < 20, "{src} hydrated {}", app.hydrated);
        if !table.is_empty() { assert!(app.registry_reads.tables.contains(table)); }
        if src.contains('+') { assert!(app.registry_reads.classes.contains("Pick")); }
        b.verify_project_arena(FUEL).unwrap();
        b.verify_project_k1(FUEL).unwrap();
    }
}

// None of these imports show in the tokens of the client. Each one is found
// while a declaration is elaborated, after others are finished.
#[test]
fn late_imports_keep_finished_work() {
    let cache = Cache::new();
    let steps: String = (0..40).map(|i| format!("fn Key::go{i}(k: Key) -> Key {{ Key::mk(k.n) }}\n")).collect();
    let base = format!("struct Key {{ n: Nat }}
        {steps}
        class Size<A> {{ size: A -> Nat }}
        class Pick(A: Sort) {{ pick: A -> A -> A }}
        inst fn left -> Pick(Nat) {{ Pick::mk(λ (x: Nat, y: Nat) => x) }}
        designation + := Pick::pick;
        struct Box<A> {{ item: A }}
        struct Tag {{ at: Nat }}
        instance<A: Size> Size<Box<A>> {{ size := λ (b: Box<A>) => A.size(b.item) }}
        instance Size<Tag> {{ size := λ (t: Tag) => t.at + 5 }}
        fn tagged(n: Nat) -> Box<Box<Tag>> {{ Box::mk(Box::mk(Tag::mk(n))) }}
        fn sized<A: Size>(a: A) -> Nat {{ A.size(a) }}
        fn unused -> Nat {{ 0 }}
        fn opaque(n: Nat) -> Nat {{ n }}
        fn over(n: Nat) -> Nat {{ opaque(n) }}");
    let calls: String = (0..40).map(|i| format!("fn use{i}(k: Key) -> Key {{ k.go{i}() }}
        theorem same{i}(k: Key): use{i}(k).n == k.n {{ Refl() }}\n")).collect();
    let app = format!("import base; {calls}
        theorem chain(n: Nat): sized(tagged(n)) == n {{ Refl() }}
        theorem seen(n: Nat): over(n) == n {{ by decide }}");
    // A new dependency would hand all of its declarations to the client.
    build(&cache.0, &[("base", &base)]).unwrap();
    let b = build(&cache.0, &[("base", &base), ("app", &app)]).unwrap();
    checked(&b, &["app"]);
    let seg = &b.modules["app"];
    assert_eq!((seg.restarts, seg.hydrated), (0, b.modules["base"].declarations().len() - 1));
    b.verify_project_arena(FUEL).unwrap();
    b.verify_project_k1(FUEL).unwrap();
}

// The instance for a bound comes before implicit values, also after an instance
// that the bound itself needs.
#[test]
fn bounds_before_implicit_values_import() {
    let cache = Cache::new();
    let base = "class Same<A> { same: A -> A -> Sort }
        class Above<A: Same> { above: A -> A -> Sort, irrefl: (x: A) -> above(x, x) -> Empty }
        namespace Above<K: Above> { theorem never({ x: K }, h: K.above(x, x)): 1 == 0 { match K.irrefl(x, h) {} } }
        theorem apart<K: Above>({ x, y: K }, h: K.above(x, x), k: K.above(y, y)): 1 == 0 { match K.irrefl(x, h) {} }";
    let app = "import base; theorem one<K: Above>({ x: K }, h: K.above(x, x)): 1 == 0 { K.never(h) }
        theorem two<K: Above>({ x, y: K }, h: K.above(x, x), k: K.above(y, y)): 1 == 0 { apart(h, k) }";
    build(&cache.0, &[("base", base)]).unwrap();
    let b = build(&cache.0, &[("base", base), ("app", app)]).unwrap();
    assert_eq!(b.modules["app"].restarts, 0);
    b.verify_project_k1(FUEL).unwrap();
}

// A function with a measure comes with its form, although two theorems about it
// follow. One with a loop needs the theorems about loops, and its caller doesn't
// say so.
#[test]
fn measures_and_loops_reach_importers_at_once() {
    let c = Cache::new();
    std_project(&c, "client", "import std::core;");
    fs::write(c.0.join("base.hthr"), "import std::core;
        class Steps<R> { left: R -> Nat }
        fn walk<R>(inst steps: Steps<R>, from: R, n: Nat) -> Nat decreases n {
            match n { Zero => steps.left(from), Succ(k) => walk(from, k) }
        }
        fn total(xs: List<Nat>, extra: Nat := 0) -> Nat { let mut n := extra; for x in xs { n := n + x; } n }").unwrap();
    for (name, src) in [
        ("walks", "import base; fn far<R: Steps>(from: R) -> Nat { walk(from, 3) }"),
        ("sums", "import base; import std::core; fn all(xs: List<Nat>) -> Nat { total(xs) }"),
    ] {
        let entry = c.0.join(format!("{name}.hthr"));
        fs::write(&entry, src).unwrap();
        let b = heather_k1_modules::build_file(&c.0, &entry, Some(&c.0)).unwrap();
        assert_eq!(b.modules[name].restarts, 0, "{name}");
    }
}

// Nobody names the last import, and only the tactics' own copy of the arena is
// there when the measure is checked.
#[test]
fn the_last_import_comes_late() {
    let cache = Cache::new();
    let base = "struct Key { n: Nat } fn Key::half(k: Key) -> Nat { k.n }";
    let app = "import base; fn count(k: Key, n: Nat) -> Nat decreases n { match n { Zero => k.half(), Succ(m) => count(k, m) } }";
    build(&cache.0, &[("base", base)]).unwrap();
    let b = build(&cache.0, &[("base", base), ("app", app)]).unwrap();
    assert_eq!(b.modules["app"].restarts, 0);
    b.verify_project_k1(FUEL).unwrap();
}

// `omega` asks for the facts whose terms it can see. A field is a term too.
#[test]
fn facts_about_a_field_are_loaded() {
    let cache = Cache::new();
    let base = "theorem start(x: Nat): x == x { by omega }
        struct None { n: Nat, zero: n == 0 }
        theorem None::is_zero(x: None): x.n == 0 { x.zero }
        register omega None::is_zero;";
    let app = "import base; theorem added(x: None, y: Nat): y == y + x.n { by omega }";
    build(&cache.0, &[("base", base)]).unwrap();
    let b = build(&cache.0, &[("base", base), ("app", app)]).unwrap();
    assert_eq!(b.modules["app"].restarts, 0);
    b.verify_project_k1(FUEL).unwrap();
}

// A default can mention what its importer doesn't see, or names otherwise.
#[test]
fn defaults_come_from_their_own_module() {
    let cache = Cache::new();
    let base = "priv fn start -> Nat { 0 }
        struct Key { n: Nat }
        fn Key::plus(k: Key, by: Nat := start) -> Nat { by }
        class Size<A> { size: A -> Nat }
        fn sized<A: Size>(x: A, n: Nat := A.size(x)) -> Nat { n }
        theorem same(k: Key, n: Nat := k.n): n == n { Refl() }
        struct Pair2 { a: Nat, b: Nat := a }";
    let app = "import base; fn start -> Nat { 1 }
        instance Size<Key> { size := λ (k: Key) => k.n }
        fn get(k: Key) -> Nat { k.plus() }
        theorem zero(k: Key): get(k) == k.plus() { Refl() }
        theorem own(k: Key): sized(k) == k.n { Refl() }
        theorem field(k: Key): k.n == k.n { same(k) }
        fn pair -> Pair2 { Pair2 { a: 2 } }
        theorem second: pair.b == 2 { Refl() }";
    build(&cache.0, &[("base", base)]).unwrap();
    let b = build(&cache.0, &[("base", base), ("app", app)]).unwrap();
    assert_eq!(b.modules["app"].restarts, 0);
    b.verify_project_k1(FUEL).unwrap();
}

// After a function with a measure come its equations, which are called alike.
#[test]
fn measured_functions_keep_their_parameters() {
    let cache = Cache::new();
    let base = "fn count<A>(x: A, n: Nat) -> Nat decreases n { match n { Zero => 0, Succ(k) => count(x, k) } }";
    let app = "import base; theorem none<A>(x: A): count(x, 0) == 0 { Refl() }
        theorem step<A>(x: A, k: Nat): count(x, Succ(k)) == count(x, k) { count_eq(x, Succ(k)) }";
    build(&cache.0, &[("base", base)]).unwrap();
    let b = build(&cache.0, &[("base", base), ("app", app)]).unwrap();
    assert_eq!(b.modules["app"].restarts, 0);
    b.verify_project_k1(FUEL).unwrap();
}

// Nobody asks by name for these: a fact about a field, which `omega` finds by
// its term, and what a function with a loop comes with.
#[test]
fn unnamed_needs_are_loaded() {
    let facts = "import std::num; import std::data::list::list;
        struct Row<A>(n: Nat) { items: List<A>, size: items.len() = n }
        theorem Row::has_size<A>({ n: Nat }, r: Row<A>(n)): r.items.len() = n { r.size }
        register omega Row::has_size;";
    let loops = "import std::core; import std::num;
        fn up({ n: Nat }, f: Nat → Bool, least: n = n) → Nat {
            let mut i := 0;
            while i < n && f(i) { i := i + 1; }
            i
        }";
    let cache = Cache::new();
    for (base, text, app) in [
        ("facts", facts, "import self::facts; import std::num; theorem below({ n: Nat }, r: Row<Nat>(n), i: Nat, h: i < n): i < r.items.len() { by omega }"),
        ("loops", loops, "import self::loops; fn high(n: Nat, f: Nat → Bool) → Nat { up(f, Refl(n)) }"),
    ] {
        std_project(&cache, base, text);
        let path = cache.0.join("app.hthr");
        fs::write(&path, app).unwrap();
        let b = heather_k1_modules::build_file(&cache.0, &path, Some(&cache.0)).unwrap();
        let (loaded, all) = (b.modules["app"].hydrated, b.modules.values().map(|m| m.declarations().len()).sum::<usize>());
        assert!(0 < loaded && loaded < all / 2, "{base}: {loaded} of {all}");
    }
}

// The client can load either meaning of a name first. It still has to be told
// about the other one.
#[test]
fn late_homonyms_stay_ambiguous() {
    let cache = Cache::new();
    let key = "struct Key { n: Nat }";
    let read = "import key; fn Key::read(k: Key) -> Nat { k.n }";
    let run = |app: &str| build(&cache.0, &[("key", key), ("one", read), ("two", read), ("app", app)]);
    run("import key; import one; import two;").unwrap();
    let error = run("import key; import one; import two; fn get(k: Key) -> Nat { k.read() }").err().unwrap();
    assert!(format!("{error}").contains("ambiguous"), "{error}");
    run("import key; import one; fn get(k: Key) -> Nat { k.read() }").unwrap().verify_project_k1(FUEL).unwrap();
}

#[test]
fn compact_sealed_and_measured_imports() {
    let cache = Cache::new();
    let padding: String = (0..150).map(|i| format!("fn extra{i} -> Nat {{ 0 }}\n")).collect();
    let owner = format!("{padding}
        priv fn hidden -> Nat {{ 0 }}
        interface fn value -> Nat {{ hidden }}
        theorem spec: value == 0 {{ Refl() }}
        fn f(n: Nat) -> Nat decreases n {{ match n {{ Zero => 0, Succ(k) => f(k) }} }}");
    let run = |app: &str| build(&cache.0, &[("base", &owner),
        ("api", "export base::{value, spec, f, f_eq};"), ("app", app)]);
    run("import api;").unwrap();
    let b = run("import api; theorem law: value == 0 { spec }
        theorem step(k: Nat): f(Succ(k)) == f(k) { f_eq(Succ(k)) }").unwrap();
    assert!(b.modules["app"].hydrated < 100);
    b.verify_project_arena(FUEL).unwrap();
    b.verify_project_k1(FUEL).unwrap();
    assert!(run("import api; theorem bad: value == 0 { Refl() }").is_err());
    assert!(run("import api; fn leak -> Nat { hidden }").is_err());
}

#[test]
fn cached_live_tactic_reaudits_opaque_assumptions() {
    let cache = Cache::new();
    let run = |proof: &str| build(&cache.0, &[
        ("base", &format!("axiom assumed(x: Nat): x == x;
            theorem leaf(x: Nat): x == x {{ {proof} }}
            theorem close(x: Nat): x == x {{ leaf(x) }}
            register tactic close;")),
        ("app", "import base; theorem t(x: Nat): x == x { by close(x) }"),
    ]);
    run("Refl()").unwrap();
    checked(&run("Refl()").unwrap(), &[]);
    assert!(run("assumed(x)").unwrap_err().to_string().contains("axiom-free"));
}

#[test]
fn modules_may_declare_the_same_name() {
    let c = Cache::new();
    let run = |app: &str| build(&c.0, &[
        ("a", "fn fits -> Nat { 1 } theorem a_law: fits == 1 { Refl() }"),
        ("b", "fn fits -> Nat { 2 } theorem b_law: fits == 2 { Refl() }"),
        ("both", "export import a; export import b;"),
        ("own", "import a; fn fits -> Nat { 3 }"),
        ("app", app),
    ]);
    let verify = |b: &Build| {
        b.verify_project_arena(10_000_000).unwrap();
        b.verify_project_k1(10_000_000).unwrap();
    };
    // Importing both is fine until the shared name is used.
    for app in [
        "import a; import b; theorem law: 1 == 1 { Refl() }",
        "import a; import b; theorem law: a::fits == 1 { a_law } theorem other: b::fits == 2 { b_law }",
        "import a; import b::{fits}; theorem law: fits == 2 { Refl() }",
        "import a; import b; fn fits -> Nat { 4 } theorem law: fits == 4 { Refl() } theorem old: a::fits == 1 { Refl() }",
        // An importer of `own` sees its declaration and not the one it shadows.
        "import own; theorem law: fits == 3 { Refl() }",
        // Several names for one declaration are not a conflict.
        "import a; import a::{fits}; theorem law: fits == 1 { Refl() }",
    ] {
        verify(&run(app).unwrap_or_else(|e| panic!("{app}: {e}")));
        checked(&run(app).unwrap(), &[]);
    }
    for (app, expected) in [
        ("import a; import b; fn use -> Nat { fits }", "`fits` is ambiguous: declared by `a` and `b`"),
        ("import b; import a; fn use -> Nat { fits }", "`fits` is ambiguous"),
        ("import a; import own; fn use -> Nat { fits }", "`fits` is ambiguous: declared by `a` and `own`"),
        ("import a; fn x -> Nat { 0 } fn x -> Nat { 1 }", "`x` is already declared in this module"),
    ] {
        let err = run(app).err().unwrap_or_else(|| panic!("{app}")).to_string();
        assert!(err.contains(expected), "{app}: {err}");
    }
}

#[test]
fn modules_may_register_the_same_tactic() {
    let c = Cache::new();
    let run = |app: &str| build(&c.0, &[
        ("a", "theorem step(n: Nat): n + 0 == n + 0 { Refl() } register tactic step;"),
        ("b", "theorem step(n: Nat): n + 1 == n + 1 { Refl() } register tactic step;"),
        ("app", app),
    ]);
    run("import a; theorem use(n: Nat): n + 0 == n + 0 { by step(n) }").unwrap();
    run("import a; import b; theorem other: 1 == 1 { Refl() }").unwrap();
    let err = run("import a; import b; theorem use(n: Nat): n + 0 == n + 0 { by step(n) }").unwrap_err();
    assert!(err.to_string().contains("tactic `step` is ambiguous"), "{err}");
}

#[test]
fn a_shared_name_never_captures_a_dependency() {
    // `left` and `right` were checked against different `helper`s. Their
    // meaning and cached segments must not depend on what the client imports.
    let c = Cache::new();
    let run = |app: &str| build(&c.0, &[
        ("x", "fn helper -> Nat { 1 }"), ("y", "fn helper -> Nat { 2 }"),
        ("left", "import x; fn left -> Nat { helper }"),
        ("right", "import y; fn right -> Nat { helper }"),
        ("app", app),
    ]).unwrap();
    let app = "import left; import right; fn helper -> Nat { 9 }
        theorem l: left == 1 { Refl() } theorem r: right == 2 { Refl() }";
    let b = run(app);
    b.verify_project_arena(10_000_000).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    let swapped = run(&app.replace("import left; import right;", "import right; import left;"));
    checked(&swapped, &["app"]);
    swapped.verify_project_k1(10_000_000).unwrap();
}

#[test]
fn an_operator_stays_out_of_modules_that_never_saw_it() {
    // `core` is rebuilt beside `ops`, whose `+` it does not import.
    let c = Cache::new();
    let core = ("core", "inductive I { pos(n: Nat) } fn plus(a, b: I) -> I { match a { pos(m) => match b { pos(n) => pos(m + n) } } }");
    let ops = ("ops", "class Add<A> { add: A -> A -> A } designation + := Add::add;
        fn plain(a, b: Nat) -> Nat { match a { 0 => b, Succ(k) => Succ(plain(k, b)) } }
        instance Add<Nat> { add := plain }");
    for warm in [false, true] {
        let b = build(&c.0, &[core, ops, ("app", "import ops; import core;
            instance Add<I> { add := plus }
            theorem t: pos(1) + pos(2) == pos(1 + 2) { Refl() }")]).unwrap();
        checked(&b, if warm { &[] } else { &["core", "ops", "app"] });
    }
}

#[test]
fn shared_constructor_names_cross_modules() {
    let c = Cache::new();
    let sizes = ("sizes", "inductive S { b8, b16 } inductive T { b16, b32 }");
    let up = ("up", "import sizes; fn up(s: S) -> T { match s { b8 => T::b32, b16 => T::b16 } } fn half -> S { b16 }");
    for warm in [false, true] {
        let b = build(&c.0, &[sizes, up, ("app", "import sizes; import up;
            theorem t(): up(S::b16) == T::b16 { Refl() }
            fn only(n: Nat) -> S { b8 }")]).unwrap();
        checked(&b, if warm { &[] } else { &["sizes", "up", "app"] });
    }
    let e = build(&c.0, &[sizes, ("app", "import sizes; fn f -> T { S::b16 }")]).err().unwrap();
    assert!(e.to_string().contains("type mismatch"), "{e}");
}

#[test]
fn prop_family_hydrates_from_warm_cache_and_invalidates_on_change() {
    let c = Cache::new();
    let core_prop = "
        prop inductive Even(n: Nat) { mk }
        prop struct Ok(n: Nat) { eq: n == n }
        axiom use_even(n: Nat, h: Even(n)): Nat;
        axiom use_ok(n: Nat, h: Ok(n)): Nat;
    ";
    let app = "
        import core;
        fn f(n: Nat, h: Even(n)) -> Nat { use_even(n, _) }
        fn g(n: Nat, h: Ok(n)) -> Nat { use_ok(n, _) }
    ";
    let cold = build(&c.0, &[("core", core_prop), ("app", app)]).unwrap();
    checked(&cold, &["core", "app"]);
    cold.verify_project_k1(FUEL).unwrap();

    // Warm cache hit for existing modules.
    let warm = build(&c.0, &[("core", core_prop), ("app", app)]).unwrap();
    checked(&warm, &[]);

    // A brand-new importer loading `core` strictly from the warm cache still sees `Family::prop`.
    let app2 = "
        import core;
        fn f2(n: Nat, h: Even(n)) -> Nat { use_even(n, _) }
        fn g2(n: Nat, h: Ok(n)) -> Nat { use_ok(n, _) }
    ";
    let warm_import = build(&c.0, &[("core", core_prop), ("app", app), ("app2", app2)]).unwrap();
    checked(&warm_import, &["app2"]);

    // Removing `prop` from either `inductive` or `struct` invalidates `core` and rejects the importer.
    let no_prop_ind = core_prop.replace("prop inductive Even", "inductive Even");
    let err_ind = build(&c.0, &[("core", &no_prop_ind), ("app", app)]).unwrap_err().to_string();
    assert!(err_ind.contains("unsolved hole"), "{err_ind}");

    let no_prop_struct = core_prop.replace("prop struct Ok", "struct Ok");
    let err_struct = build(&c.0, &[("core", &no_prop_struct), ("app", app)]).unwrap_err().to_string();
    assert!(err_struct.contains("unsolved hole"), "{err_struct}");
}

// The loader asks for these names by text. A renamed one would just not be
// loaded, and a loop, a condition or `by read` would fail without it.
#[test]
fn names_that_the_elaborator_loads_are_in_the_library() {
    fn declared(dir: &std::path::Path, out: &mut std::collections::BTreeSet<String>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() { declared(&path, out); continue }
            if path.extension().is_none_or(|e| e != "hthr") { continue }
            let text = fs::read_to_string(&path).unwrap();
            let mut space = String::new();
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("namespace ") { space = format!("{}::", rest.split(['<', '(', ' ']).next().unwrap()); }
                if line == "}" { space.clear() }
                for keyword in ["fn ", "theorem ", "record ", "struct ", "inductive ", "class "] {
                    let Some((_, rest)) = line.split_once(keyword) else { continue };
                    let name = rest.split(|c: char| !c.is_alphanumeric() && !"_:".contains(c)).next().unwrap();
                    out.insert(format!("{space}{}", name.trim_end_matches(':')));
                }
            }
        }
    }
    let mut names = std::collections::BTreeSet::new();
    let lib = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    declared(&lib, &mut names);
    let missing: Vec<_> = heather_elab_v2_arena::Module::condition_names(|_| true).map(str::to_owned)
        .chain(heather_elab_v2_arena::Module::library_names())
        .chain(heather_elab_v2_arena::Module::omega_bool_names().map(str::to_owned))
        .filter(|name| !names.contains(name) && !name.strip_suffix("::mk").is_some_and(|n| names.contains(n))).collect();
    assert_eq!(missing, [""; 0]);
    // These have their module in front. They may be constructors or fields, so
    // look for the last word in the module's file. The rest has no module.
    let missing: Vec<_> = heather_elab_v2_arena::Module::read_names().filter(|path| {
        // A struct's `mk` isn't written out where it is declared.
        let word = path.strip_suffix("::mk").unwrap_or(path).rsplit("::").next().unwrap();
        let file = path.match_indices("::").map(|(i, _)| lib.join(path[..i].replace("::", "/")).with_extension("hthr")).filter(|f| f.is_file()).last();
        let Some(file) = file else { return !names.contains(path) && path != "Some" };
        let text = fs::read_to_string(file).unwrap();
        !text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == word)
    }).collect();
    assert_eq!(missing, [""; 0]);
}

#[test]
fn priv_fn_computes_across_modules() {
    let c = Cache::new();
    let base = "priv fn inc(n: Nat) -> Nat { Succ(n) }
        fn add2(n: Nat) -> Nat { inc(inc(n)) }
        priv theorem inc_zero: inc(0) == 1 { Refl() }
        fn one_eq() -> (1 == 1) { inc_zero }";
    let app = "import base;
        theorem check_add2: add2(2) == 4 { Refl() }
        theorem check_one: 1 == 1 { one_eq() }";
    let b = build(&c.0, &[("base", base), ("app", app)]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    let err = build(&c.0, &[("base", base), ("bad", "import base; fn f -> Nat { inc(0) }")]).unwrap_err();
    assert!(err.to_string().contains("private"), "{err}");
}

#[test]
fn interface_fn_unfolding_rejected_in_transparent_fn() {
    let c = Cache::new();
    let bad = "interface fn secret -> Nat { 0 }
        fn leak() -> (secret == 0) { Refl() }";
    let err = build(&c.0, &[("base", bad)]).unwrap_err();
    assert!(!err.to_string().is_empty(), "{err}");
    let good = "interface fn secret -> Nat { 0 }
        theorem spec: secret == 0 { Refl() }";
    let b = build(&c.0, &[("base", good), ("app", "import base; theorem ok: secret == 0 { spec }")]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    assert!(build(&c.0, &[("base", good), ("bad", "import base; theorem no: secret == 0 { Refl() }")]).is_err());
}

#[test]
fn private_type_in_public_signature_rejected() {
    let c = Cache::new();
    let fn_leak = "priv struct Secret { x: Nat }
        fn leak(s: Secret) -> Nat { s.x }";
    let err = build(&c.0, &[("a", fn_leak)]).unwrap_err();
    assert!(err.to_string().contains("exposes private type"), "{err}");

    let struct_leak = "priv struct Secret { x: Nat }
        struct Pub { s: Secret }";
    let err = build(&c.0, &[("b", struct_leak)]).unwrap_err();
    assert!(err.to_string().contains("exposes private type"), "{err}");

    let inst_type_leak = "class HasState<A> { State: Sort, init: State }
        priv struct Secret { x: Nat }
        inst fn has_nat -> HasState<Nat> { HasState { State: Secret, init: Secret { x: 0 } } }";
    let err = build(&c.0, &[("c", inst_type_leak)]).unwrap_err();
    assert!(err.to_string().contains("exposes private type"), "{err}");

    let inst_internal_ok = "class Box<A> { get: A -> Nat }
        priv struct Helper { x: Nat }
        inst fn box_nat -> Box<Nat> { Box { get: λ n => Helper { x: n }.x } }";
    let b = build(&c.0, &[("d", inst_internal_ok), ("e", "import d; theorem ok: box_nat.get(3) = 3 { Refl() }")]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
}

#[test]
fn opaque_fn_stays_opaque_with_eq_and_replay() {
    let c = Cache::new();
    let base = "opaque fn answer -> Nat { 42 }
        opaque fn bump(n: Nat) -> Nat { Succ(Succ(n)) }
        opaque fn id_op<A>(x: A) -> A { x }
        priv opaque fn hidden(n: Nat) -> Nat { Succ(n) }
        theorem answer_is: answer = 42 { answer_eq }
        theorem bump_is(n: Nat): bump(n) = Succ(Succ(n)) { bump_eq(n) }
        theorem bump_rw(n: Nat): bump(n) = Succ(Succ(n)) { rw(bump); Refl() }
        theorem id_is<A>(x: A): id_op(x) = x { id_op_eq(x) }
        theorem hidden_is(n: Nat): hidden(n) = Succ(n) { hidden_eq(n) }";
    let app = "import base;
        theorem app_answer: answer = 42 { answer_eq }
        theorem app_bump_rw(n: Nat): bump(n) = Succ(Succ(n)) { rw(bump); Refl() }
        theorem app_poly(n: Nat): id_op(n) = n { id_op_eq(n) }";
    let b = build(&c.0, &[("base", base), ("app", app)]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    // Statements read back cleanly for both owner and importer.
    let stmts = b.statements().unwrap();
    assert!(stmts.read_back("base").unwrap().iter().all(|(_, r)| r.problem.is_none()));
    assert!(stmts.read_back("app").unwrap().iter().all(|(_, r)| r.problem.is_none()));
    // Replay-preserving opacity: even in flat k1 replay, `answer` does NOT reduce to `42`.
    let linked = b.link(["base", "app"]).unwrap();
    let mut env = heather_k1::Env::default();
    for d in &linked.decls { env.add(d, 10_000_000).unwrap(); }
    let answer_id = linked.symbols.iter().position(|s| s.module == "base" && s.name == "answer").unwrap() as u32;
    assert_eq!(
        env.def_eq(0, &heather_k1::Node::Const(answer_id, vec![]).expr(), &heather_k1::Node::NatLit(42).expr(), 100_000),
        Ok(false),
        "opaque fn must stay opaque in flat k1 replay"
    );
    // Formatting preserves `opaque fn` and `priv opaque fn`.
    let formatted = heather_syntax_v2::format_source("opaque fn a -> Nat { 1 }\npriv opaque fn b(n: Nat) -> Nat { n }\n").unwrap();
    assert!(formatted.contains("opaque fn a"), "{formatted}");
    assert!(formatted.contains("priv opaque fn b"), "{formatted}");
    // Negative controls: Refl fails in owner and importer; priv opaque fn & its _eq stay private.
    assert!(build(&c.0, &[("owner_bad", "opaque fn c -> Nat { 42 } theorem no: c = 42 { Refl() }")]).is_err());
    assert!(build(&c.0, &[("base", base), ("imp_bad", "import base; theorem no: bump(0) = 2 { Refl() }")]).is_err());
    let priv_err = build(&c.0, &[("base", base), ("p1", "import base; fn f(n: Nat) -> Nat { hidden(n) }")]).unwrap_err();
    assert!(priv_err.to_string().contains("private"), "{priv_err}");
    let priv_eq_err = build(&c.0, &[("base", base), ("p2", "import base; theorem t(n: Nat): n = n { let _ := hidden_eq(n); Refl() }")]).unwrap_err();
    assert!(priv_eq_err.to_string().contains("private"), "{priv_eq_err}");
    let inst_err = build(&c.0, &[("inst_bad", "class C<A> { x: A } opaque inst fn c_nat -> C<Nat> { C { x: 0 } }")]).unwrap_err();
    assert!(inst_err.to_string().contains("`fn` after `opaque`"), "{inst_err}");
    let dec_err = build(&c.0, &[("dec_bad", "opaque fn f(n: Nat) -> Nat decreases n { n }")]).unwrap_err();
    assert!(dec_err.to_string().contains("decreases"), "{dec_err}");
}

#[test]
fn proof_fields_and_loop_proofs_lift_to_theorems() {
    let c = Cache::new();
    let base = "struct Bag {
            carrier: Sort,
            prop eqv: carrier -> carrier -> Sort,
            val: carrier,
            law: eqv(val, val),
        }
        fn make_bag(n: Nat) -> Bag {
            Bag {
                carrier: Nat,
                eqv: λ x y => x = y,
                val: Succ(n),
                law: J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, Refl(), Refl(Succ(n))), Refl(Succ(n))),
            }
        }
        theorem owner_val(n: Nat): make_bag(n).val = Succ(n) { Refl() }";
    let app = "import base;
        theorem app_val(n: Nat): make_bag(n).val = Succ(n) { Refl() }
        theorem app_law(n: Nat): make_bag(n).eqv(make_bag(n).val, make_bag(n).val) { make_bag(n).law }";
    let b = build(&c.0, &[("base", base), ("app", app)]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    let lifted_sig = b.modules["base"].declarations().iter()
        .find(|d| d.name == "make_bag#proof/law")
        .expect("proof field `law` should be lifted to `make_bag#proof/law`");
    assert!(!lifted_sig.reducible() && lifted_sig.is_theorem(), "lifted proof must be an opaque theorem");
    // Warm cache hit reuses segments cleanly with lifted layout entries.
    let b2 = build(&c.0, &[("base", base), ("app", app)]).unwrap();
    assert!(b2.checked.is_empty(), "expected warm hit, checked: {:?}", b2.checked);
    b2.verify_project_k1(10_000_000).unwrap();
    let stmts = b2.statements().unwrap();
    assert!(stmts.read_back("base").unwrap().iter().all(|(_, r)| r.problem.is_none()));
    assert!(stmts.read_back("app").unwrap().iter().all(|(_, r)| r.problem.is_none()));
    // Formatting preserves `prop` on struct fields.
    let formatted = heather_syntax_v2::format_source("struct S { prop rel: Nat -> Nat -> Sort, }\n").unwrap();
    assert!(formatted.contains("prop rel:"), "{formatted}");

    // Loop termination proof (`while ... decreases`) and body proof (`for` with `have`) lift and
    // stay synchronized with `loop_eq` across both kernels and warm cache.
    let lc = Cache::new();
    std_project(&lc, "client", "import std::core;");
    let loop_src = "import std::core;
        fn count_down(n: Nat) -> Nat {
            let mut i := 0;
            let mut acc := 0;
            while i < n decreases n - i {
                acc := acc + 1;
                i := i + 1;
            }
            acc
        }
        fn checked_sum(n: Nat) -> Nat {
            let mut acc := 0;
            for k in n {
                have ok: k + 1 <= n + 1 := by omega;
                acc := acc + k;
            }
            acc
        }
        theorem count_down_step(n, i, acc: Nat): count_down::loop(n).run((i, acc)) = count_down::loop(n).run((i, acc)) {
            let _ := count_down::loop_eq(n, i, acc);
            let _ := checked_sum::loop_eq(n, i, acc);
            Refl()
        }";
    let entry = lc.0.join("loops_lift.hthr");
    fs::write(&entry, loop_src).unwrap();
    let lb = heather_k1_modules::build_file(&lc.0, &entry, Some(&lc.0)).unwrap();
    assert!(
        lb.modules["loops_lift"].declarations().iter().any(|d| d.name.starts_with("count_down::loop#proof/")),
        "expected lifted termination proof on `count_down::loop`"
    );
    assert!(
        lb.modules["loops_lift"].declarations().iter().any(|d| d.name.starts_with("checked_sum::loop#proof/")),
        "expected lifted `have` proof on `checked_sum::loop`"
    );
    lb.verify_project_k1(10_000_000).unwrap();
    lb.verify_project_arena(10_000_000).unwrap();
    let lb2 = heather_k1_modules::build_file(&lc.0, &entry, Some(&lc.0)).unwrap();
    assert!(lb2.checked.is_empty(), "expected warm loop hit, checked: {:?}", lb2.checked);
}

#[test]
fn proof_lifting_preserves_plain_data_refl_and_post_loop_omega() {
    let c = Cache::new();
    let src = "struct Carry {
            val: Nat,
            prop ok: val = val,
        }
        fn make_carry(n: Nat) -> Carry {
            Carry {
                val: Succ(n),
                ok: J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, Refl(), Refl(Succ(n))), Refl(Succ(n))),
            }
        }
        struct PlainData {
            val: Nat,
            eq: val = val,
        }
        fn plain_a(n: Nat) -> PlainData {
            PlainData {
                val: Succ(n),
                eq: J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, Refl(), Refl(Succ(n))), Refl(Succ(n))),
            }
        }
        fn plain_b(n: Nat) -> PlainData {
            PlainData {
                val: Succ(n),
                eq: J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, J(λ (v: Nat, p: Succ(n) = v) => Succ(n) = v, Refl(), Refl(Succ(n))), Refl(Succ(n))),
            }
        }
        theorem plain_refl(n: Nat): plain_a(n) = plain_b(n) { Refl() }";
    let b = build(&c.0, &[("data_lift", src)]).unwrap();
    b.verify_project_k1(10_000_000).unwrap();
    b.verify_project_arena(10_000_000).unwrap();
    assert!(
        b.modules["data_lift"].declarations().iter().any(|d| d.name == "make_carry#proof/ok"),
        "value-valued `prop` field should lift to `make_carry#proof/ok`"
    );
    assert!(
        !b.modules["data_lift"].declarations().iter().any(|d| d.name.starts_with("plain_a#proof/")),
        "plain data struct `Id` field should not lift and break `Refl()`"
    );

    // Loop that lifts a non-irrelevant proof inside its step followed by `by omega`
    // mentioning the loop result must stay definitionally consistent in K1.
    let lc = Cache::new();
    std_project(&lc, "client", "import std::core;");
    let loop_omega = "import std::core;
        struct Box { room: Nat, len: Nat }
        axiom bump(v: Box, small: v.room < 100): Box;
        fn after_loop_omega(n, k: Nat) -> Nat {
            let mut v := Box { room: 4, len: 0 };
            for i in n {
                if small: v.room < 100 {
                    v := bump(v, small);
                }
            }
            if there: k < v.len {
                have ok: k < v.len := by omega;
                0
            } else {
                0
            }
        }";
    let entry = lc.0.join("post_loop_omega.hthr");
    fs::write(&entry, loop_omega).unwrap();
    let lb = heather_k1_modules::build_file(&lc.0, &entry, Some(&lc.0)).unwrap();
    lb.verify_project_k1(10_000_000).unwrap();
    lb.verify_project_arena(10_000_000).unwrap();
}



