#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::Decl;
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

fn check_package(package: &str, expected_files: usize, expected_counts: (usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std").join(format!("{package}.hthr"));
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let exact = format!("std::{package}");
    let prefix = format!("{exact}::");
    let mut module = Module::with_interning(true);
    let mut counts = (0, 0);
    let mut local_files = 0;
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        if file.name == exact || file.name.starts_with(&prefix) {
            local_files += 1;
            library::count(&ast, &mut counts);
        }
        let start = module.len();
        let mut decls = Vec::new();
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        for decl in module.reference_batch(start, &decls).unwrap() {
            assert!(
                !matches!(decl, Decl::Axiom { .. }),
                "axiom in {}",
                file.name
            );
        }
    }
    assert_eq!(local_files, expected_files);
    assert_eq!(
        counts, expected_counts,
        "{package} declarations and theorems"
    );
    eprintln!(
        "{package}: {} declarations, {} theorems",
        counts.0, counts.1
    );
}

#[test]
fn std_parser_text() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| {
            check_package("parse", 8, (168, 63));
            check_package("text", 12, (628, 372));
        })
        .unwrap()
        .join()
        .unwrap();
}
