use heather_k1::{Decl, Node, wire};
use std::{fs, process::Command};

const DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../elab-v2/tests/data.hthr");

struct Temp(String);

impl Temp {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("heather-k1-{}-{name}", std::process::id()));
        Self(path.into_os_string().into_string().unwrap())
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn run(args: &[&str], success: bool) -> String {
    // The workspace's /bin/sh rustc wrapper can drop hyphenated environment keys.
    let binary = option_env!("CARGO_BIN_EXE_heather-k1")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            let exe = std::env::current_exe().unwrap();
            let dir = exe
                .ancestors()
                .find(|p| p.ends_with("build") || p.ends_with("deps"))
                .unwrap();
            dir.parent()
                .unwrap()
                .join(format!("heather-k1{}", std::env::consts::EXE_SUFFIX))
        });
    let output = Command::new(binary).args(args).output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 1 }),
        "{args:?}: {output:?}"
    );
    String::from_utf8(if success {
        output.stdout
    } else {
        output.stderr
    })
    .unwrap()
}

#[test]
fn check_and_parse_data() {
    let summary = run(&["check", DATA], true);
    assert!(summary.contains("checked 20 declarations") && summary.contains("ms"));
    let stats = run(&["parse", DATA], true);
    for field in ["20 roots", "0 errors", "tokens", "bytes", "ms"] {
        assert!(stats.contains(field), "{stats}");
    }
}

#[test]
fn format_modes() {
    let file = Temp::new("fmt.hthr");
    let src = "fn    one -> Nat {1}";
    fs::write(&file.0, src).unwrap();
    let formatted = run(&["fmt", &file.0], true);
    assert!(formatted.contains("fn one"));
    assert!(run(&["fmt", &file.0, "--check"], false).contains("needs formatting"));
    assert_eq!(fs::read_to_string(&file.0).unwrap(), src);
    run(&["fmt", &file.0, "--write"], true);
    assert_eq!(fs::read_to_string(&file.0).unwrap(), formatted);
    run(&["fmt", &file.0, "--check"], true);
}

#[test]
fn wire_round_trip_and_fuel() {
    let out = Temp::new("data.k1");
    run(&["wire", DATA, "-o", &out.0], true);
    assert!(run(&["replay", "--arena", &out.0], true).contains("29 entries"));
    assert!(run(&["replay", &out.0, "--arena", "--fuel", "0"], false).contains("fuel exhausted"));
    let bytes = fs::read(&out.0).unwrap();
    let decls = wire::decode(&bytes).unwrap();
    assert_eq!(decls.len(), 20);
    assert!(matches!(
        decls[1],
        Decl::Def {
            reducible: false,
            ..
        }
    ));
    assert!(run(&["replay", &out.0], true).contains("29 entries"));
    assert!(run(&["replay", &out.0, "--fuel", "0"], false).contains("fuel exhausted"));
    fs::write(&out.0, &bytes[..bytes.len() - 1]).unwrap();
    assert!(run(&["replay", &out.0], false).contains("malformed"));
    assert!(run(&["replay", "--arena", &out.0], false).contains("malformed"));
}

#[test]
fn replay_rechecks_tampered_proof() {
    let out = Temp::new("proof.k1");
    run(&["check", DATA, "--wire-out", &out.0], true);
    let mut decls = wire::decode(&fs::read(&out.0).unwrap()).unwrap();
    let Decl::Def { body, .. } = &mut decls[1] else {
        panic!("missing theorem")
    };
    *body = Node::NatLit(0).expr();
    fs::write(&out.0, wire::encode(&decls).unwrap()).unwrap();
    assert!(run(&["replay", &out.0], false).contains("Mismatch"));
    assert!(run(&["replay", "--arena", &out.0], false).contains("Mismatch"));
}

#[test]
fn syntax_error_blocks_formatting() {
    let file = Temp::new("syntax.hthr");
    let src = "\nfn bad -> Nat { ; }\n";
    fs::write(&file.0, src).unwrap();
    let error = run(&["parse", &file.0], false);
    assert!(
        error.starts_with(&format!("{}:2:17: error: expected", file.0)),
        "{error}"
    );
    assert!(error.ends_with("fn bad -> Nat { ; }\n                ^\n"));
    run(&["fmt", &file.0, "--write"], false);
    assert_eq!(fs::read_to_string(&file.0).unwrap(), src);
}

#[test]
fn type_error_uses_character_columns() {
    let file = Temp::new("type.hthr");
    fs::write(&file.0, "\nfn α -> Nat { Nat }\n").unwrap();
    let error = run(&["check", &file.0], false);
    assert!(
        error.starts_with(&format!("{}:2:15: error:", file.0)),
        "{error}"
    );
    assert!(error.ends_with("fn α -> Nat { Nat }\n              ^^^\n"));
}

#[test]
fn reports_axioms() {
    let file = Temp::new("axiom.hthr");
    fs::write(&file.0, "axiom assumed(): Nat;").unwrap();
    assert!(run(&["check", &file.0], true).contains("axioms: assumed"));
}

#[test]
fn wire_refuses_source_as_output() {
    let file = Temp::new("same.hthr");
    let src = "fn one -> Nat { 1 }";
    fs::write(&file.0, src).unwrap();
    assert!(run(&["wire", &file.0, "-o", &file.0], false).contains("overwrite"));
    assert_eq!(fs::read_to_string(&file.0).unwrap(), src);
}

#[test]
fn replay_nominal_and_axiom_counts() {
    let src = Temp::new("nominal.hthr");
    let out = Temp::new("nominal.k1w");
    fs::write(
        &src.0,
        "inductive Bit { Off, On }
        coinductive Bits { head: Bit, tail: Bits }
        axiom input(): Bits;",
    )
    .unwrap();
    run(&["wire", &src.0, "-o", &out.0], true);
    let reference = run(&["replay", &out.0], true);
    let arena = run(&["replay", &out.0, "--arena"], true);
    assert_eq!(reference.split(" (").next(), arena.split(" (").next());
    assert!(arena.contains("axioms: 1"));
}
