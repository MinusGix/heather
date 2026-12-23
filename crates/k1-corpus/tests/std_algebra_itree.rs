#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/scopes.rs"]
mod scopes;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Kind};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

// Source counts include classes and instances, and exclude imports and generated globals.
type Counts = (usize, usize, usize);

fn check(package: &str, expected: Counts) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join(format!("std/{package}.hthr"));
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut env = heather_k1::Env::default();
    let mut scopes = scopes::Scopes::default();
    let mut counts = (0, 0, 0);
    let mut data = (0, 0, 0);
    let exact = format!("std::{}", package.replace('/', "::"));
    let prefix = format!("{exact}::");
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        scopes.enter(&mut module, &file.name, &file.imports, &mut ast);
        let owned = if file.name == exact
            || file.name.starts_with(&prefix)
            || (package == "algebra" && file.name.starts_with("std::order::"))
        {
            Some(&mut counts)
        } else if package == "algebra"
            && matches!(
                file.name.as_str(),
                "std::core::fin"
                    | "std::core::perm"
                    | "std::data::vec::sorting"
                    | "std::data::vec::vector"
            )
        {
            Some(&mut data)
        } else {
            None
        };
        if let Some(counts) = owned {
            counts.0 += 1;
            for d in &ast.decls {
                match &d.kind.item {
                    Item::Theorem(..) => counts.2 += 1,
                    Item::Fn(..)
                    | Item::Struct(..)
                    | Item::Inductive(..)
                    | Item::Coinductive(..) => {}
                    Item::Axiom(..) => panic!("axiom in {}", file.name),
                    _ => continue,
                }
                counts.1 += 1;
            }
        }
        // Recheck every arena declaration with the independent reference kernel.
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
        for (index, decl) in module
            .reference_batch(start, &batch)
            .unwrap()
            .iter()
            .enumerate()
        {
            assert!(!matches!(decl, Decl::Axiom { .. }));
            env.add(decl, heather_k1::wire::Limits::default().fuel)
                .unwrap_or_else(|e| panic!("{} declaration {}: {e:?}", file.name, index + 1));
        }
        assert_eq!(module.len(), env.len());
    }
    eprintln!("{package} (files, declarations, theorems) = {counts:?}");
    assert_eq!(counts, expected);
    if package == "algebra" {
        assert_eq!(data, (4, 207, 153));
    }
    if package == "codata" {
        let tree = module.lookup("CoITree").expect("missing CoITree");
        assert!(matches!(env.decl(tree).unwrap().kind, Kind::CoInd));
    }

    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
}

fn run(package: &'static str, expected: Counts) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || check(package, expected))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn relation() {
    run("core/relation", (7, 246, 156));
}

#[test]
fn algebra() {
    run("algebra", (23, 883, 590));
}

#[test]
fn itree() {
    run("codata", (12, 621, 395));
}
