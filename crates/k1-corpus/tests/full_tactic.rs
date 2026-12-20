#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/tactic");

// Legacy declarations all start in column zero in these ten files.
// Match each separately against the parsed K1 AST. A helper introduced
// during lowering can never compensate for a missing original theorem.
fn port_name(name: &str) -> &str {
    match name {
        "BExpr::env" => "bool_env",
        "BExpr::set" => "set_bit",
        "BExpr::check" => "bool_check",
        "BExpr::check_sound" => "bool_check_sound",
        "CDWatch::empty" => "empty_watch",
        "CDWatch::insert" => "watch_insert",
        "CDCut::resolve" => "resolve_cut",
        "CDUip::clause" => "uip_clause",
        "CDState::insert" => "cd_insert",
        "CDState::assign" => "cd_assign",
        "CDState::restore" => "cd_restore",
        "CDState::jump" => "cd_jump",
        "CDState::analyze" => "cd_analyze",
        "CDState::step" => "cd_step",
        "Captures::get" => "capture_get",
        "Captures::expr" => "capture_expr",
        "AtomTable::empty" => "empty_atoms",
        "SHead::is" => "is_global",
        _ => name.rsplit("::").next().unwrap(),
    }
}

fn coverage(file: &files::Source, ast: &heather_syntax_v2::Ast<'_>) -> usize {
    use std::collections::BTreeMap;
    let mut declarations = BTreeMap::new();
    for d in &ast.decls {
        let (header, kind) = match &d.kind.item {
            Item::Import(..) | Item::Register(..) => continue,
            Item::Theorem(h, ..) => (h, "theorem"),
            Item::Fn(h, ..) => (h, "fn"),
            Item::Inductive(h, ..) | Item::Struct(h, ..) => (h, "data"),
            _ => panic!("unexpected declaration in {}", file.name),
        };
        assert!(declarations.insert(ast[header.name.kind], kind).is_none());
    }
    let proofs = declarations.values().filter(|&&k| k == "theorem").count();
    let loc = file.text.lines().count();
    let count = declarations.len();
    if matches!(file.name.as_str(), "support" | "requests" | "entry") {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return 0;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/tactic")
        .join(format!("{}.hthr", file.name));
    let legacy = fs::read_to_string(path).unwrap();
    let mut mapped = 0;
    for line in legacy.lines() {
        let Some((tag, rest)) = line.split_once(' ') else {
            continue;
        };
        let kind = match tag {
            "fn" | "def" => "fn",
            "theorem" => "theorem",
            "record" | "inductive" => "data",
            _ => continue,
        };
        let name = rest
            .split(['(', '<', ' '])
            .next()
            .unwrap()
            .trim_end_matches(':');
        assert_eq!(
            declarations.remove(port_name(name)),
            Some(kind),
            "{}: {name}",
            file.name
        );
        mapped += 1;
    }
    eprintln!(
        "{} {} -> {loc} LOC {count} decls {proofs} thms {mapped} mapped",
        file.name,
        legacy.lines().count()
    );
    mapped
}

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    assert_eq!(sources.len(), 13);
    let mut mapped = 0;
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer("] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        mapped += coverage(&file, &ast);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    assert_eq!(mapped, 254);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);
    let dir = std::env::temp_dir().join(format!("k1-full-tactic-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_tactic_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_tactic() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[(&str, bool)] = &[
    ("distribute", true),
    ("parity", true),
    ("non_equivalent", false),
    ("witness", true),
    ("reified_xor", true),
    ("captured_twice", true),
    ("different_captures", false),
    ("forward_chain", true),
    ("wrong_hint", false),
    ("moved_watch", true),
    ("budget_exhausted", true),
    ("validated_sat", true),
    ("units", true),
    ("learn_and_jump", true),
];

fn decisions(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &(name, expected) in PROBLEMS {
        let call = global(name);
        let answer = global(if expected { "True" } else { "False" });
        let mut times = Vec::new();
        for round in 0..=if bench { 5 } else { 0 } {
            let start = std::time::Instant::now();
            let value = env
                .whnf(0, &call, 100_000_000)
                .unwrap_or_else(|err| panic!("{name}: {err:?}"));
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(value, answer, "{name}");
            if round > 0 {
                times.push(elapsed);
            } else {
                eprintln!("{name}={expected} first ns {elapsed}");
            }
        }
        if bench {
            times.sort_unstable();
            eprintln!("{name} median ns {}", times[2]);
        }
    }
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_tactic_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
