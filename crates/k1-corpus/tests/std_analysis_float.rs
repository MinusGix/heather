#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, wire::Limits};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

fn check(package: &str, expected: (usize, usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std").join(package).join("entry.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let prefix = format!("std::{}::", package.replace('/', "::"));
    let mut module = Module::with_interning(true);
    let mut reference = Env::default();
    let mut counts = (0, 0);
    let mut local_files = 0;
    let mut creal = (0, 0);
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        if file.name.starts_with(&prefix) {
            local_files += 1;
            library::count(&ast, &mut counts);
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
    run("num/float", (26, 1354, 785));
}

#[test]
fn analysis() {
    run("analysis", (12, 180, 131));
}

#[test]
fn locale() {
    run("locale", (8, 160, 75));
}
