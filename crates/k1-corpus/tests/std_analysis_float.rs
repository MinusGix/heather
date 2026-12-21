#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, wire::Limits};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

fn check(package: &str, expected: (usize, usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std").join(format!("{package}.hthr"));
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let exact = format!("std::{}", package.replace('/', "::"));
    let prefix = format!("{exact}::");
    let mut module = Module::with_interning(true);
    let mut reference = Env::default();
    let mut counts = (0, 0);
    let mut local_files = 0;
    let mut creal = (0, 0);
    // A matching count alone would allow a central law to be replaced by a helper.
    let mut required = match package {
        "float" => vec![
            "nearest_even_same", "rounds_unique", "rounds_real_unique",
            "two_sum_in_range", "two_product_in_range",
            "p3109_encode_decode", "p3109_decode_encode", "series_enclose_auto_has",
        ],
        "analysis" => vec![
            "UnifContOn_ivt_nonconst", "Contraction_fixed_point", "DerivOn_mul",
            "DerivOn_poly", "CReal_exp_rat_strict_mono", "CReal_atanh_strict_mono",
            "CReal_log_image_mono",
        ],
        _ => Vec::new(),
    };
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
            for decl in &ast.decls {
                if let Item::Theorem(header, ..) = &decl.kind.item {
                    required.retain(|name| *name != ast[header.name.kind]);
                }
            }
        } else if file.name == "std::num::creal" {
            library::count(&ast, &mut creal);
        }

        // Check the full import closure in both kernels, including generated declarations.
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
        for (i, decl) in module
            .reference_batch(start, &batch)
            .unwrap()
            .iter()
            .enumerate()
        {
            assert!(
                !matches!(decl, Decl::Axiom { .. }),
                "axiom in {}",
                file.name
            );
            reference
                .add(decl, Limits::default().fuel)
                .unwrap_or_else(|e| panic!("{} declaration {}: {e:?}", file.name, i + 1));
        }
        assert_eq!(reference.len(), module.len());
    }
    eprintln!(
        "{package} {local_files} files, {counts:?} declarations and theorems, creal {creal:?}"
    );
    assert_eq!(creal, (218, 168), "shared CReal declarations and theorems");
    assert!(required.is_empty(), "missing {package} theorems {required:?}");
    assert_eq!((local_files, counts.0, counts.1), expected);
}

fn run(package: &'static str, expected: (usize, usize, usize)) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || check(package, expected))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn float() {
    run("float", (26, 1576, 980));
}

#[test]
fn analysis() {
    run("analysis", (11, 264, 206));
}

#[test]
fn locale() {
    run("topology/locale", (8, 160, 75));
}
