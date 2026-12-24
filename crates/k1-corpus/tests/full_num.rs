#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
use heather_k1_modules::files;

#[path = "support/library.rs"]
mod library;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("std/num.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let is_num = |name: &str| name == "std::num" || name.starts_with("std::num::");
    assert_eq!(sources.iter().filter(|s| is_num(&s.name)).count(), 9);
    let mut counts = (0, 0);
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
        if file.name == "std::num::numbers" {
            assert_eq!(file.imports, ["std::num::nat", "std::num::int", "std::num::rat", "std::tactic::arith::ring"]);
        }
        if is_num(&file.name) {
            library::count(&ast, &mut counts);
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
    assert_eq!(counts, (1457, 1122));
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    decisions(&module, &env, bench);
}

#[test]
fn full_num() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const PROBLEMS: &[&str] = &[
    "nat_product",
    "nat_root",
    "int_product",
    "int_remainder",
    "bounded_sum",
    "word_wrap",
    "bounded_clamp",
    "rational_sum",
    "rational_midpoint",
    "rational_recip_zero",
];

fn decisions(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &name in PROBLEMS {
        let call = global(name);
        let answer = global("true");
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
                eprintln!("{name} first ns {elapsed}");
            }
        }
        if bench {
            times.sort_unstable();
            eprintln!("{name} median {:.6} ms", times[2] as f64 / 1e6);
        }
    }
}

#[test]
#[ignore = "K1 evaluation benchmark"]
fn full_num_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
