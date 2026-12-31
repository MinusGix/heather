//! Regression tests for `Client` restarts (`Contents::check` integrity) and
//! kernel-level `Decl::Axiom` accounting across segments and `.k1t` receipts.
use heather_k1::Decl;
use heather_k1_modules::{build_files, check_files, files, open};
use std::{fs, path::PathBuf};

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("heather-client-restart-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir.canonicalize().unwrap())
    }
}

impl Drop for TempDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

/// Demand restarts and `Client::begin` must preserve import checking on all
/// subsequent queries on the same `Client`.
#[test]
fn client_demand_restart_and_follow_up_edits() {
    let dir = TempDir::new("restart");
    let base = "fn three → Nat { 3 }
        fn four → Nat { 4 }
        theorem small: three = 3 { Refl() }
        inductive Hidden { mk }
        fn make → Hidden { Hidden::mk }
        theorem install_omega: 1 + 1 = 2 { by omega }
        fn Hidden::bump(h: Hidden) → Nat { match h { mk => 1 + 1 } }";
    let opened = open(&dir.0, &[("base", base), ("client", "import base;")]).unwrap();
    opened.with_client("client", |client| {
        // First query triggers a demand restart because `make.bump()` discovers
        // `Hidden::bump`, which pulls in `#nat/0`.
        let loaded = client.check("import base; fn f → Nat { make.bump() }")?;
        assert!(loaded > 0);
        // Follow-up queries reuse the checked `Kept` state and must still reject false claims.
        assert!(client.check("import base; theorem ok: three = 3 { small }").is_ok());
        assert!(client.check("import base; theorem wrong: four = 3 { small }").is_err());
        // `begin` on a restarting prefix keeps subsequent extensions sound too.
        let _ = client.begin("import base; fn f → Nat { make.bump() }")?;
        assert!(client.check("import base; fn f → Nat { make.bump() } theorem ok: three = 3 { small }").is_ok());
        assert!(client.check("import base; fn f → Nat { make.bump() } theorem wrong: four = 3 { small }").is_err());
        Ok(())
    }).unwrap();
}

/// Kernel `Decl::Axiom` counts match the compiled segments and linked output,
/// and persist through `.k1t` receipts across warm checks.
#[test]
fn kernel_axioms_match_segments_and_receipts() {
    let dir = TempDir::new("axioms");
    fs::write(dir.0.join("clean.hthr"),
        "inductive Bit { Off, On }\n\
         coinductive Bits { head: Bit, tail: Bits }\n\
         struct Box { x: Nat }\n\
         fn one → Nat { 1 }\n\
         theorem refl: one == 1 { Refl() }\n").unwrap();
    fs::write(dir.0.join("assumed.hthr"),
        "import clean;\n\
         namespace N { axiom trusted: Nat; }\n\
         axiom extra(x: Nat): Nat;\n\
         fn use_it → Nat { extra(N::trusted) }\n").unwrap();
    let files = files::discover_all(&[&dir.0.join("assumed.hthr")], &dir.0).unwrap();
    let cache = dir.0.join("cache");

    let cold = build_files(&cache, &files).unwrap();
    assert_eq!(cold.modules["clean"].kernel_axioms(), 0);
    assert_eq!(cold.declared["clean"].kernel_axioms, 0);
    assert_eq!(cold.modules["assumed"].kernel_axioms(), 2);
    assert_eq!(cold.declared["assumed"].kernel_axioms, 2);
    assert_eq!(cold.declared["assumed"].axioms, vec!["trusted", "extra"]);
    let linked = cold.link(files.iter().map(|f| f.name.as_str())).unwrap();
    let linked_axioms = linked.decls.iter().filter(|d| matches!(d, Decl::Axiom { .. })).count();
    assert_eq!(linked_axioms, 2);

    // Warm receipt-only check keeps the exact kernel axiom counts without opening segments.
    let warm = check_files(&cache, &files).unwrap();
    assert!(warm.modules.is_empty());
    assert_eq!(warm.declared["clean"].kernel_axioms, 0);
    assert_eq!(warm.declared["assumed"].kernel_axioms, 2);
    assert_eq!(warm.declared["assumed"].axioms, vec!["trusted", "extra"]);
}

// An in-memory client must produce the same standalone wire as a fresh
// ordinary link. Test both import orders in the diamond. A generated
// constructor and a coinductive projection are referenced by later rows.
#[test]
fn edits_match_independent_links() {
    use heather_k1::wire;
    let tmp = TempDir::new("edit-links");
    let common = ("common", "fn seed -> Nat { 3 } theorem small: seed == 3 { Refl() }");
    let left = ("left", "export import common; fn one -> Nat { seed }");
    let right = ("right", "export import common; fn other -> Nat { seed }");
    for (a, b) in [(left, right), (right, left)] {
        let header = format!("import {}; import {};", a.0, b.0);
        let source = format!("{header}
            inductive Color {{ Blue, Green }}
            struct Pair {{ color: Color, n: Nat }}
            coinductive Layer {{ pair: Pair }}
            fn get(l: Layer) -> Nat {{ l.pair.n }}
            fn some -> Pair {{ Pair::mk(Blue, one) }}
            theorem same: some.n == other {{ small }}");
        let fresh = open(&tmp.0, &[common, a, b, ("job", &source)]).unwrap();
        assert!(fresh.link(["common", a.0, b.0]).is_err());
        let full = fresh.link(["common", a.0, b.0, "job"]).unwrap();
        let wanted = wire::encode(&full.decls).unwrap();
        let opened = open(&tmp.0, &[common, a, b, ("job", &header)]).unwrap();
        opened.with_edits("job", wire::Limits::default(), |session| {
            let n = session.imports();
            for _ in 0..2 {
                let edit = session.check(&source)?;
                assert_eq!(edit.symbols(), &full.symbols[n..]);
                let actual = edit.wire()?;
                assert_eq!(actual, wanted);
                wire::replay(&actual, wire::Limits::default()).unwrap();
                assert_eq!(k1_arena::replay(&actual, wire::Limits::default()).unwrap(), (full.symbols.len(), 0));
            }
            Ok(())
        }).unwrap();
    }
}

#[test]
fn edits_isolate_names_and_reject_changed_imports_or_axioms() {
    use heather_k1::wire;
    let tmp = TempDir::new("edit-isolated");
    let opened = open(&tmp.0, &[
        ("base", "fn value -> Nat { 1 }"),
        ("job", "import base;"),
        ("assume", "axiom answer: Nat;"),
        ("other", "import assume;"),
    ]).unwrap();
    assert!(opened.with_edits("other", wire::Limits::default(), |_| Ok(())).is_err());
    opened.with_edits("job", wire::Limits::default(), |session| {
        let original = "import base; fn local -> Nat { value } theorem ok: local == 1 { Refl() }";
        let previous = session.check(original)?.wire()?;
        for bad in [
            "import base; theorem later: local == 1 { Refl() }",
            "import base; fn local -> Nat { 2 } theorem ok: local == 1 { Refl() }",
            "import assume; fn q -> Nat { answer }",
            "import base; axiom invented: Nat; fn q -> Nat { invented }",
            "import base; theorem ok: value == 9 { Refl() }",
            "import base; fn f -> Nat { 1 } test theorem nope: f == 9 { Refl() }",
        ] {
            assert!(session.check(bad).is_err(), "{bad}");
            assert_eq!(session.check(original)?.wire()?, previous);
        }
        assert_ne!(session.check("import base; fn local -> Nat { 2 }")?.wire()?, previous);
        Ok(())
    }).unwrap();
}

#[test]
fn edits_keep_interface_functions_local() {
    use heather_k1::wire;
    let tmp = TempDir::new("edit-interface");
    let base = ("base", "interface fn value -> Nat { 1 } theorem spec: value == 1 { Refl() }");
    let source = "import base;
        interface fn x -> Nat { value }
        theorem here: x == 1 { spec }
        opaque fn f -> Nat { 2 }
        theorem proof: f == 2 { f_eq }";
    let opened = open(&tmp.0, &[base, ("job", "import base; fn old -> Nat { 7 }")]).unwrap();
    let fresh = open(&tmp.0, &[base, ("job", source)]).unwrap();
    let wanted = wire::encode(&fresh.link(["base", "job"]).unwrap().decls).unwrap();
    opened.with_edits("job", wire::Limits::default(), |session| {
        for bad in [
            "import base; theorem no: value == 1 { Refl() }",
            "import base; theorem no: old == 7 { Refl() }",
            &source.replace("f_eq", "Refl()"),
        ] {
            assert!(session.check(bad).is_err(), "{bad}");
        }
        let actual = session.check(source)?.wire()?;
        assert_eq!(actual, wanted);
        wire::replay(&actual, wire::Limits::default()).unwrap();
        Ok(())
    }).unwrap();
}

#[test]
fn edits_recheck_late_loaded_arithmetic() {
    use heather_k1::wire;
    let tmp = TempDir::new("edit-implicit");
    let source = "import base; fn x -> Nat { make.bump() } theorem p: x == 2 { Refl() }";
    let opened = open(&tmp.0, &[
        ("base", "inductive Hidden { mk } fn make -> Hidden { Hidden::mk }
            fn Hidden::bump(h: Hidden) -> Nat { match h { mk => 1 + 1 } }"),
        ("job", "import base;"),
    ]).unwrap();
    opened.with_edits("job", wire::Limits::default(), |session| {
        let proof = session.check(source)?.wire()?;
        wire::replay(&proof, wire::Limits::default()).unwrap();
        assert!(session.check(&source.replace("x == 2", "x == 1")).is_err());
        assert_eq!(session.check(source)?.wire()?, proof);
        Ok(())
    }).unwrap();
}

// File discovery resolves each path once, including the directory of
// the template. Editing the buffer must keep that binding without
// having to load or resolve the file again.
#[test]
fn edits_keep_relative_imports_bound_to_the_snapshot() {
    use heather_k1::wire;
    use heather_k1_modules::open_files;
    let tmp = TempDir::new("edit-relative");
    let folder = tmp.0.join("proofs/group");
    fs::create_dir_all(&folder).unwrap();
    let base = folder.join("value.hthr");
    let other = tmp.0.join("proofs/value.hthr");
    let path = folder.join("client.hthr");
    let source = "import self::value::{ one }; import super::value;
        theorem answer: one + two == 3 { Refl() }";
    fs::write(&base, "fn one -> Nat { 1 } fn three -> Nat { 3 }").unwrap();
    fs::write(&other, "fn two -> Nat { 2 }").unwrap();
    fs::write(&path, source).unwrap();
    let files = files::discover_all(&[&path], &tmp.0).unwrap();
    let opened = open_files(&tmp.0.join("cache"), &files).unwrap();
    let normal = opened.link(files.iter().map(|f| f.name.as_str())).unwrap();
    let expected = wire::encode(&normal.decls).unwrap();
    fs::write(&base, "fn one -> Nat { 2 }").unwrap();
    fs::remove_file(&other).unwrap();
    opened.with_edits("proofs::group::client", wire::Limits::default(), |session| {
        assert_eq!(session.check(source)?.wire()?, expected);
        for bad in [
            source.replace("self::", "super::"),
            source.replace("super::", "self::"),
            source.replace("{ one }", "{ one, three }"),
            source.replace("import self", "export import self"),
            source.replace("== 3", "== 4"),
        ] {
            assert!(session.check(&bad).is_err(), "{bad}");
            assert_eq!(session.check(source)?.wire()?, expected);
        }
        let absolute = source.replace("self::", "proofs::group::").replace("super::", "proofs::");
        assert_eq!(session.check(&absolute)?.wire()?, expected);
        Ok(())
    }).unwrap();
}
