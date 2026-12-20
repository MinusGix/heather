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
fn wave5() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("wave5");
    let entry = root.join("entry.hthr");
    let start = Instant::now();
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    // Pin loader postorder, source declarations, proofs and tactic calls.
    // String brings in Char transitively. Support must be emitted only once.
    let expected = [
        ("support", 10, 2, 0, 0, 1),
        ("bitblast", 4, 4, 3, 1, 0),
        ("bitvec_omega", 8, 8, 4, 1, 7),
        ("cdcl_replay_complete", 2, 2, 0, 1, 3),
        ("hgrind_core", 5, 5, 3, 1, 0),
        ("k0_domain_tok", 5, 4, 2, 1, 6),
        ("longest", 17, 11, 1, 1, 2),
        ("omega", 6, 4, 3, 1, 0),
        ("regalloc", 10, 4, 1, 1, 0),
        ("relation", 6, 4, 2, 0, 0),
        ("robin_hood", 8, 4, 2, 0, 0),
        ("solver_auto_path", 6, 6, 4, 2, 0),
        ("char", 9, 2, 1, 0, 0),
        ("string", 13, 7, 0, 1, 2),
        ("entry", 1, 1, 0, 0, 0),
    ];
    assert_eq!(fs::read_dir(&root).unwrap().count(), expected.len());
    assert_eq!(sources.len(), expected.len());
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (file, (name, count, proofs, rewrite, rw_then, omega)) in sources.iter().zip(expected) {
        assert_eq!(file.name, name);
        assert!(!file.text.contains("sorry"), "{name}");
        let calls = ["by rewrite(", "by rw_then(", "by omega"]
            .map(|pattern| file.text.matches(pattern).count());
        assert_eq!(calls, [rewrite, rw_then, omega], "{name}");
        let mut ast = parse_file(&file.text);
        assert_eq!(heather_syntax_v2::format_ast(&ast), file.text, "{name}");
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
