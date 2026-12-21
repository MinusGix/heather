#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::collections::BTreeMap;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/c0");

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut actual = BTreeMap::new();
    assert_eq!(sources.len(), 25);

    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer", "axiom"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        for d in &ast.decls {
            let (h, kind) = match &d.kind.item {
                Item::Import(..) | Item::Register(..) => continue,
                Item::Namespace(..) if file.name == "entry" => continue,
                Item::Theorem(h, ..) => (h, "theorem"),
                Item::Fn(h, ..) => (h, "fn"),
                Item::Inductive(h, ..) => (h, "inductive"),
                Item::Struct(h, ..) => (h, "struct"),
                _ => panic!("unexpected item in {}", file.name),
            };
            assert!(
                actual
                    .insert((file.name.clone(), ast[h.name.kind].to_string()), kind)
                    .is_none()
            );
        }
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }

    assert_eq!(actual.len(), 1489);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    // Wire replay shares one budget across all 25 modules.
    let env = wire::replay(
        &bytes,
        wire::Limits {
            fuel: 400_000_000,
            ..wire::Limits::default()
        },
    )
    .unwrap();
    assert_eq!(env.len(), module.env().len());
    assert_eq!(env.len(), 2429);
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);

    let dir = std::env::temp_dir().join(format!("k1-full-c0-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_c0_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_c0() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_c0_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[(&str, bool)] = &[
    ("benchSubst", true),
    ("benchScope", true),
    ("benchOpen", false),
    ("benchDag", true),
    ("benchDecode", true),
    ("benchCycle", false),
    ("benchBatch", true),
    ("benchCheck", true),
    ("benchReject", false),
    ("benchWeaken", true),
    ("benchInversion", false),
    ("benchWhnf", true),
    ("benchWhnfError", false),
    ("benchAcyclic", true),
    ("benchBackEdge", false),
    ("benchCheckBody", true),
    ("benchMismatch", false),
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
