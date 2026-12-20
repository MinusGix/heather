// Share the production loader exactly as k1-cli does.
#[path = "../../k1-modules/src/files.rs"]
mod files;

#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path, time::Instant};

#[test]
fn wave3() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("wave3");
    let entry = root.join("entry.hthr");
    let start = Instant::now();
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    // Postorder is part of this check. In particular both store_graph and
    // certified_lookup import list, but its definitions must be emitted once.
    let expected = [
        ("bool", 15, 9),
        ("logic", 2, 0),
        ("nat", 21, 17),
        ("option", 13, 5),
        ("list", 17, 9),
        ("store", 8, 0),
        ("store_graph", 4, 0),
        ("certified_lookup", 9, 4),
        ("result", 8, 2),
        ("option_result", 3, 2),
        ("tree", 14, 5),
        ("pair", 3, 1),
        ("parser_core", 18, 2),
        ("parser_combinators", 16, 2),
        ("parser_primitives", 8, 0),
        ("entry", 5, 4),
    ];
    assert_eq!(sources.len(), expected.len());
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (file, (name, count, proofs)) in sources.iter().zip(expected) {
        assert_eq!(file.name, name);
        if matches!(name, "store_graph" | "certified_lookup") {
            assert!(file.imports.iter().any(|dep| dep == "list"));
        }
        assert!(!file.text.contains("sorry"), "{name}");
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{name}: {:?}", ast.errors.first());
        ast.roots.drain(..file.imports.len());
        let mut items = 0;
        let mut theorems = 0;
        for decl in &ast.decls {
            match decl.kind.item {
                Item::Import(_) | Item::Namespace(..) | Item::Mutual(_) => continue,
                Item::Axiom(..) => panic!("axiom in {name}"),
                Item::Theorem(..) => theorems += 1,
                _ => {}
            }
            items += 1;
        }
        assert_eq!((items, theorems), (count, proofs), "{name}");
        let before = decls.len();
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        // The first omega call in Nat installs 57 declarations, 50 opaque.
        let added = &decls[before..];
        let opaque = added
            .iter()
            .filter(|d| {
                matches!(
                    d,
                    Decl::Def {
                        reducible: false,
                        ..
                    }
                )
            })
            .count();
        let (extra, opaque_extra) = if name == "nat" { (57, 50) } else { (0, 0) };
        assert_eq!(
            (added.len(), opaque),
            (count + extra, proofs + opaque_extra),
            "{name}"
        );
    }
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let cold = start.elapsed();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let replay = start.elapsed();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!(
        "{} files, {} declarations, cold + encode {cold:?}, replay {replay:?}",
        sources.len(),
        decls.len()
    );
}
