#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::Decl;
use heather_syntax_v2::{Item, parse_file};
use std::{collections::BTreeSet, fs, path::Path};

fn check_project() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std/data/tier2.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let imports = &sources.last().unwrap().imports;
    // Share repeated terms during kernel conversion, as in heather check.
    let mut module = Module::with_interning(true);
    let mut counts = (0, 0);
    let mut proofs = BTreeSet::new();
    for file in &sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        if imports.contains(&file.name) || file.name == "std::data::tier2" {
            library::count(&ast, &mut counts);
            for (name, item) in library::named_items(&ast) {
                if matches!(item, Item::Theorem(..)) {
                    proofs.insert(name);
                }
            }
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
    // An unrelated helper must not silently replace a correctness theorem.
    for name in [
        "XorFilter::no_false_negatives",
        "uf_find_is_root",
        "uf_find_compress_valid",
        "uf_union_parents",
        "eg_close_agrees",
        "eg_preview_spec",
        "eg_winner_minimum",
        "eg_advance_exact",
        "cc_undo_restore",
        "cc_close_connected_sound",
        "cc_rollback_close",
        "fenwick_range_sum_spec",
        "seg_lookup_modify_other",
        "seg_query_modify",
        "wb_insert_spec",
        "rh_lookup_some_iff",
        "finite_image_union",
        "tree_image_composition",
        "tree_of_list_image",
        "span_minus_has",
    ] {
        assert!(proofs.contains(name), "missing Tier-2 theorem {name}");
    }
    assert_eq!(counts, (1337, 670));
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
