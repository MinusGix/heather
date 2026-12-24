#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "support/library.rs"]
pub mod library;
use heather_k1_modules::files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{DeclId, Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

fn project() {
    let entry = "std/core/when.hthr";
    let root = Path::new(ROOT);
    let path = root.join(entry);
    let sources = files::discover(&path, Some(root), fs::read_to_string(&path).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut ports = Vec::new();
    let mut loc = 0;
    let mut declarations = 0;
    let mut theorems = 0;
    for file in &sources {
        loc += file.text.lines().count();
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors);
        for forbidden in ["sorry", "defer("] {
            assert!(!file.text.contains(forbidden), "{}", file.name);
        }
        let mut proofs = 0;
        let before = declarations;
        for (i, d) in ast.decls.iter().enumerate() {
            match d.kind.item {
                _ if library::generated(&ast, DeclId(i as u32)) => {}
                Item::Axiom(..) => panic!("axiom in {}", file.name),
                Item::Theorem(..) => proofs += 1,
                Item::Import(..) | Item::Register(..) | Item::LinkedDesignation(..) => continue,
                _ => {}
            }
            declarations += 1;
        }
        theorems += proofs;
        ports.push((file.name.as_str(), declarations - before, proofs));
        ast.roots.drain(..file.imports.len());
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(
                        &file.path.to_string_lossy(),
                        &file.text,
                        e.span,
                        &format!("{e:?}")
                    )
                );
            });
    }
    ports.sort_unstable();
    assert_eq!(
        ports,
        [
            ("std::core::bool", 150, 110),
            ("std::core::clone", 22, 6),
            ("std::core::common", 0, 0),
            ("std::core::condition", 41, 23),
            ("std::core::equality", 8, 0),
            ("std::core::erased", 2, 1),
            ("std::core::logic", 67, 50),
            ("std::core::loop", 117, 77),
            ("std::core::option", 29, 16),
            ("std::core::option_result", 4, 2),
            ("std::core::pair", 3, 1),
            ("std::core::relation::laws", 9, 0),
            ("std::core::result", 10, 2),
            ("std::core::when", 34, 22),
            ("std::core::world", 60, 13),
            ("std::data::list::core", 2, 0),
            ("std::data::store::support", 24, 10),
            ("std::num::nat", 475, 386),
            ("std::num::sub_repr", 17, 7)
        ]
    );
    eprintln!("{entry}: {loc} lines, {declarations} source declarations, {theorems} theorems");
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!(
        "{entry}: {} roots, {} globals, {} bytes",
        decls.len(),
        env.len(),
        bytes.len()
    );
}

#[test]
fn full_core() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(project)
        .unwrap()
        .join()
        .unwrap();
}
