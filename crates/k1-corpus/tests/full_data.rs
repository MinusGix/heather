#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

#[path = "support/library.rs"]
mod library;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("std/data.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let is_owned = |name: &str| {
        name == "std::data"
            || name.starts_with("std::data::")
            || matches!(name, "std::core::fin" | "std::core::fintype" | "std::core::fintype_card" | "std::core::perm")
    };
    assert_eq!(sources.iter().filter(|s| is_owned(&s.name)).count(), 19);
    let mut counts = (0, 0);
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer", "unsafe"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        if is_owned(&file.name) {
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

    assert_eq!(counts, (1522, 951));
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    workloads(&module, &env, bench);
}

#[test]
fn full_data() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const WORKLOADS: &[(&str, bool)] = &[
    ("lookup_hit", true),
    ("insert_hit", true),
    ("update_hit", true),
    ("membership", false),
    ("cardinality", true),
    ("combined_card", true),
    ("agreement", true),
    ("count_matches", true),
    ("finite_search", true),
    ("finite_all", true),
    ("shared_write", true),
    ("stale_write", false),
    ("mirror_size", true),
    ("annotation", true),
    ("word_length", true),
    ("small_wrap", true),
    ("dense_read", true),
    ("cloned", true),
    ("list_reverse", true),
    ("duplicate_image", true),
    ("bit_count", true),
    ("vector_search", true),
    ("ring_read", true),
    ("slot_reuse", true),
    ("table_set", true),
    ("table_delete", false),
    ("list_prefix_zip", true),
    ("list_equal_roundtrip", true),
    ("packed_boundary", true),
    ("table_scan_hit", true),
    ("table_scan_miss", true),
    ("table_walk", true),
    ("table_physical", true),
];

fn workloads(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &(name, expected) in WORKLOADS {
        let call = global(name);
        let answer = global(if expected { "true" } else { "false" });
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
#[ignore = "K1 evaluation benchmark"]
fn full_data_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
