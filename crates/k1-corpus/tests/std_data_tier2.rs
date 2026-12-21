#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::Decl;
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

fn check_project() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std/data/entry_tier2.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let imports = &sources.last().unwrap().imports;
    // Share repeated terms during kernel conversion, as in heather check.
    let mut module = Module::with_interning(true);
    let mut counts = (0, 0);
    for file in &sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        if imports.contains(&file.name) || file.name == "std::data::entry_tier2" {
            counts.0 += ast.roots.len();
            counts.1 += ast
                .decls
                .iter()
                .filter(|d| matches!(d.kind.item, Item::Theorem(..)))
                .count();
        }
        let start = module.len();
        let mut batch = Vec::new();
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        let checked = module.reference_batch(start, &batch).unwrap();
        assert!(
            !checked.iter().any(|d| matches!(d, Decl::Axiom { .. })),
            "axiom in {}",
            file.name
        );
    }
    // Direct imports cover the ports. Count the entry's examples too,
    // while allowing the shared core, number and data libraries to grow.
    assert_eq!(imports.len(), 62);
    assert_eq!(counts, (942, 340));
}

#[test]
fn std_data_tier2() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(check_project)
        .unwrap()
        .join()
        .unwrap();
}
