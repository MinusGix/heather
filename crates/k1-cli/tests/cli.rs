use heather_k1::{Decl, Node, wire};
use std::{fs, process::Command};

const DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data.hthr");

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

fn binary() -> std::path::PathBuf {
    // The workspace's /bin/sh rustc wrapper can drop hyphenated environment keys.
    option_env!("CARGO_BIN_EXE_heather-k1")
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
        })
}

fn run(args: &[&str], success: bool) -> String {
    let output = Command::new(binary()).args(args).output().unwrap();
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

struct Project(std::path::PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("k1-cli-{}-{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn put(&self, name: &str, source: &str) -> String {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, source).unwrap();
        path.to_str().unwrap().to_owned()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn diamond_with_namespaces_and_relative_aliases() {
    let p = Project::new("diamond");
    let base = p.put("lib/base.hthr", "namespace Shared {
        inductive Boxed { Wrap(n: Nat) }
        fn make(n: Nat) -> Boxed { Wrap(n) }
    }");
    p.put("lib/left.hthr", "import self::base;
        namespace Left { fn value -> Shared::Boxed { Shared::make(1) } }");
    p.put("lib/sub/right.hthr", "import super::base;
        namespace Right { fn pass(x: Shared::Boxed) -> Shared::Boxed { x } }");
    let entry = p.put("bin/app.hthr", "import lib::left; import lib::sub::right; import lib::base;
        fn result -> Shared::Boxed { Right::pass(Left::value) }");
    let root = p.0.to_str().unwrap();
    let wire = p.0.join("project.k1");
    let out = wire.to_str().unwrap();
    let summary = run(&["check", "--root", root, &entry, "--wire-out", out], true);
    assert!(summary.contains("in 4 files"), "{summary}");
    assert_eq!(wire::decode(&fs::read(out).unwrap()).unwrap().len(), 5);
    run(&["replay", out], true);
    assert!(run(&["check", "--root", root, &entry, "--wire-out", &base], false)
        .contains("overwrite"));
}

#[test]
fn import_errors_point_to_the_responsible_edge() {
    let p = Project::new("errors");
    let entry = p.put("app.hthr", "import a;");
    p.put("a.hthr", "import b;");
    p.put("b.hthr", "\n  import no::such;");
    let missing = run(&["check", &entry], false);
    assert!(missing.contains("b.hthr:2:3") && missing.contains("no::such")
        && missing.contains("no/such.hthr") && missing.contains("^^"), "{missing}");
    p.put("b.hthr", "import a;");
    let cycle = run(&["check", &entry], false);
    assert!(cycle.contains("b.hthr:1:1") && cycle.contains("cycle: a -> b -> a"), "{cycle}");
    p.put("b.hthr", "import super::outside;");
    assert!(run(&["check", &entry], false).contains("escapes root"));
    p.put("b.hthr", "fn broken -> Nat { unknown }");
    assert!(run(&["check", &entry], false).contains("b.hthr:1:"));
}

#[test]
fn wave_two_project() {
    let p = Project::new("wave2");
    let mut entry = String::new();
    for (name, imports) in [
        ("bool", ""),
        ("nat", "import bool;"),
        ("option", "import bool;"),
        ("list", "import nat; import option;"),
    ] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../k1-corpus/wave2").join(format!("{name}.hthr"));
        let body = fs::read_to_string(path).unwrap();
        entry = p.put(&format!("{name}.hthr"), &format!("{imports}\n{body}"));
    }
    assert!(run(&["check", &entry], true).contains("in 4 files"));
}

#[cfg(unix)]
#[test]
fn symlink_aliases_share_a_module_and_cannot_escape_root() {
    use std::os::unix::fs::symlink;
    let p = Project::new("aliases");
    let entry = p.put("src/app.hthr", "import base; import alias;");
    let base = p.put("src/base.hthr", "fn one -> Nat { 1 }");
    symlink(base, p.0.join("src/alias.hthr")).unwrap();
    assert!(run(&["check", &entry], true).contains("checked 1 declarations in 2 files"));
    let outside = p.put("outside.hthr", "fn outside -> Nat { 2 }");
    symlink(outside, p.0.join("src/link.hthr")).unwrap();
    p.put("src/app.hthr", "import link;");
    assert!(run(&["check", &entry], false).contains("escapes root"));
}

#[test]
fn wire_refuses_hard_link_to_import_or_entry() {
    let p = Project::new("hard-link");
    let src = "fn one -> Nat { 1 }";
    let base = p.put("base.hthr", src);
    let entry = p.put("app.hthr", "import base; fn answer -> Nat { one }");
    let alias = p.0.join("alias.k1");
    fs::hard_link(&base, &alias).unwrap();
    let out = alias.to_str().unwrap();
    for input in [&entry, &base] {
        assert!(run(&["check", input, "--wire-out", out], false).contains("overwrite"));
        assert_eq!(fs::read_to_string(&base).unwrap(), src);
        assert_eq!(fs::read_to_string(out).unwrap(), src);
    }
}

#[test]
fn wire_atomically_replaces_existing_output() {
    let p = Project::new("atomic");
    let entry = p.put("app.hthr", "fn one -> Nat { 1 }");
    let out = p.put("old.k1", "previous output");
    let old = p.0.join("previous.k1");
    fs::hard_link(&out, &old).unwrap();
    run(&["wire", &entry, "-o", &out], true);
    assert_eq!(fs::read_to_string(old).unwrap(), "previous output");
    run(&["replay", &out], true);
    assert_eq!(fs::read_dir(&p.0).unwrap().count(), 3);
}

#[test]
fn wire_preserves_unused_universes_after_imported_block() {
    let p = Project::new("universes");
    p.put("base.hthr", "inductive Bit { Off, On } axiom a: Nat;");
    let entry = p.put("app.hthr", "import base; axiom b.[u]: Nat; axiom c.[u,v]: Nat;");
    let out = Temp::new("universes.k1");
    run(&["check", &entry, "--wire-out", &out.0], true);
    let decls = wire::decode(&fs::read(&out.0).unwrap()).unwrap();
    assert!(matches!(decls.as_slice(), [
        Decl::IndBlock(_),
        Decl::Axiom { univ_params: 0, .. },
        Decl::Axiom { univ_params: 1, .. },
        Decl::Axiom { univ_params: 2, .. },
    ]));
    run(&["replay", "--arena", &out.0], true);
}

#[test]
fn wave_four_replays_with_default_arena_fuel() {
    let entry = concat!(env!("CARGO_MANIFEST_DIR"), "/../k1-corpus/wave4/entry.hthr");
    let out = Temp::new("wave4.k1");
    run(&["wire", entry, "-o", &out.0], true);
    assert!(run(&["replay", "--arena", &out.0], true).contains("493 entries"));
}

#[test]
fn build_object() {
    let source = Temp::new("sum.hthr");
    let obj = Temp::new("sum.o");
    let header = Temp::new("sum.h");
    let generated = Temp::new("sum.c");
    let caller = Temp::new("caller.c");
    let exe = Temp::new("caller");
    fs::write(&source.0, r#"
        inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
        fn add(a, b: Nat) -> Nat { match a { Zero => b, Succ(_, ih) => Succ(ih) } }
        fn sum_u64(xs: List<Nat>) -> Nat {
            match xs { Nil => 0, Cons(x, tail) => add(x, sum_u64(tail)) }
        }
    "#).unwrap();
    let args = ["build", &source.0, "--export", "sum_u64", "--obj", &obj.0,
        "--header", &header.0, "--emit-c", &generated.0];
    run(&args, true);
    assert!(fs::read_to_string(&generated.0).unwrap().contains("uint64_t sum_u64("));
    let nm = Command::new("nm").args(["-g", &obj.0]).output().unwrap();
    assert!(nm.status.success());
    let symbols = String::from_utf8(nm.stdout).unwrap();
    assert_eq!(symbols.lines().count(), 1);
    assert!(symbols.trim_end().ends_with(" T sum_u64"));
    fs::write(&caller.0, r#"
        int main(void) {
            uint64_t xs[] = {10, 20, 12};
            uint64_t edge[] = {UINT64_MAX};
            return sum_u64(xs, 3) != 42 || sum_u64(NULL, 0) != 0 ||
                   sum_u64(edge, 1) != UINT64_MAX;
        }
    "#).unwrap();
    assert!(Command::new("gcc").args(["-std=c99", "-Wall", "-Wextra", "-Werror",
        "-include", &header.0, &caller.0, &obj.0, "-o", &exe.0]).status().unwrap().success());
    assert!(Command::new(&exe.0).status().unwrap().success());

    let before = fs::read(&obj.0).unwrap();
    let result = Command::new(binary()).env("PATH", "/nonexistent").args(args).output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8(result.stderr).unwrap().contains("install cc or gcc"));
    assert!(run(&["build", &source.0, "--obj", &obj.0, "--export", "missing"], false)
        .contains("unknown export"));
    assert!(run(&["build", &source.0, "--obj", &obj.0, "--header", &obj.0, "--export", "add"], false)
        .contains("distinct"));
    assert!(run(&["build", &source.0, "--obj", &source.0, "--export", "add"], false)
        .contains("overwrite"));
    assert_eq!(fs::read(&obj.0).unwrap(), before);
}
