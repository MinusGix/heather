#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::Decl;
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

fn check(entry: &str, expected: &[&str], totals: (usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let path = root.join(entry);
    let files = files::discover(&path, Some(&root), fs::read_to_string(&path).unwrap()).unwrap();
    let root_file = files.last().unwrap();
    let imports = &root_file.imports;
    if !expected.is_empty() {
        assert_eq!(imports.len(), expected.len());
        for name in expected {
            assert!(imports.iter().any(|s| s == name), "missing import {name}");
        }
    }

    let mut module = Module::with_interning(true);
    let mut counts = (0, 0);
    for file in &files {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        let owned = if expected.is_empty() {
            file.name == root_file.name
        } else {
            imports.contains(&file.name) || file.name == root_file.name
        };
        if owned {
            let theorems = ast
                .decls
                .iter()
                .filter(|d| matches!(d.kind.item, Item::Theorem(..)))
                .count();
            assert!(
                !ast.roots.is_empty() || file.name == root_file.name,
                "empty module {}",
                file.name
            );
            counts.0 += ast.roots.len();
            counts.1 += theorems;
        }

        // Check every dependency too. Import discovery uses the single lib root.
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
    // Pin the port, while allowing the shared dependency closure to grow.
    assert_eq!(counts, totals, "{entry} (declarations, theorems)");
}

fn run(entry: &'static str, expected: &'static [&'static str], totals: (usize, usize)) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || check(entry, expected, totals))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn algorithms() {
    run(
        "std/data/graph.hthr",
        &[
            "std::data::graph::dijkstra",
            "std::data::graph::kruskal",
            "std::data::graph::kruskal_paths",
        ],
        (198, 116),
    );
    run("std/sys/regalloc.hthr", &[], (95, 40));
}

#[test]
fn extended_tactics() {
    run(
        "std/tactic/ext.hthr",
        &[
            "std::tactic::core::mono",
            "std::tactic::core::mono_laws",
            "std::tactic::core::wlog",
            "std::tactic::arith::norm_num",
            "std::tactic::cc::forest_cc",
            "std::tactic::cc::forest_cc_sound",
            "std::tactic::cc::set_tactic",
            "std::tactic::cc::incremental_grind",
            "std::tactic::cc::incremental_grind_complete",
            "std::tactic::cc::dag_grind",
            "std::tactic::cc::egraph_conflict",
        ],
        (315, 71),
    );
}
