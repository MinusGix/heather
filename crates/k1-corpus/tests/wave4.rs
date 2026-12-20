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
fn wave4() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("wave4");
    let entry = root.join("entry.hthr");
    let start = Instant::now();
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    // Pin the production loader's postorder, including the shared BitVec
    // dependency of the ELF, trie, rotation and compiler branches.
    let expected = [
        ("support", 15, 3),
        ("bitvec", 14, 1),
        ("nat_map", 10, 0),
        ("incremental_cc", 9, 0),
        ("tree_finite_set", 3, 0),
        ("tree_list_set_transfer", 4, 2),
        ("bitvec_rotate", 4, 2),
        ("elf64", 14, 3),
        ("k0_5_elf", 5, 2),
        ("x86_64", 15, 2),
        ("c0", 10, 0),
        ("k0_5_dag", 3, 0),
        ("x86_64_data_read", 9, 1),
        ("c0_ir", 7, 1),
        ("c0_func", 3, 0),
        ("c0_high", 19, 11),
        ("k0_5_arena", 17, 0),
        ("k0_5_whnf", 17, 0),
        ("k0_5_core", 48, 0),
        ("k0_5_conv", 17, 0),
        ("k0_5_check", 12, 0),
        ("k0_5_parse", 7, 0),
        ("entry", 13, 13),
    ];
    assert_eq!(sources.len(), expected.len());
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (file, (name, count, proofs)) in sources.iter().zip(expected) {
        assert_eq!(file.name, name);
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
        // The first omega call in support installs 57 declarations, 50 opaque.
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
        let (extra, opaque_extra) = if name == "support" { (57, 50) } else { (0, 0) };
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
