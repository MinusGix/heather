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
        // `Hidden::bump`, which pulls in `#omega/0`.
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
