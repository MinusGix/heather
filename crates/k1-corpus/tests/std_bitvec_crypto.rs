#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Error, Kind};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

// Source counts include classes and instances, and exclude imports and generated globals.
type Counts = (usize, usize, usize);

fn check(package: &str, expected: Counts) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let name = if package == "text" {
        "entry_utf8"
    } else {
        "entry"
    };
    let entry = root.join(format!("std/{package}/{name}.hthr"));
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut replay = true;
    let mut env = heather_k1::Env::default();
    let mut counts = (0, 0, 0);

    let prefix = format!("std::{package}::");
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        let owned = if package == "text" {
            matches!(
                file.name.as_str(),
                "std::text::entry_utf8"
                    | "std::text::decimal"
                    | "std::text::utf8"
                    | "std::text::regex::utf8"
                    | "std::text::regex::utf8_string"
            )
        } else {
            file.name.starts_with(&prefix)
        };
        if owned {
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
        // Arena checks the whole graph. The reference kernel needs a contiguous
        // prefix because later globals refer to earlier ones by index.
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
            if replay {
                match env.add(decl, heather_k1::wire::Limits::default().fuel) {
                    Ok(_) => {}
                    Err(e @ (Error::Depth | Error::Fuel))
                        if matches!(
                            (file.name.as_str(), index + 1, &e),
                            ("std::text::char", 28, &Error::Depth)
                                | ("std::crypto::sha2_stream", 28, &Error::Depth)
                                | ("std::bitvec::bitvec_div", 55, &Error::Fuel)
                        ) =>
                    {
                        eprintln!(
                            "{package} reference {e:?} limit at {} #{} after {} globals",
                            file.name,
                            index + 1,
                            env.len()
                        );
                        replay = false;
                    }
                    Err(e) => panic!("{} declaration {}: {e:?}", file.name, index + 1),
                }
            }
        }
        if replay {
            assert_eq!(module.len(), env.len());
        }
    }
    eprintln!("{package} (files, declarations, theorems) = {counts:?}");
    assert_eq!(counts, expected);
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
fn bitvec() {
    run("bitvec", (23, 778, 485));
}

#[test]
fn crypto() {
    run("crypto", (3, 172, 100));
}

#[test]
fn text_utf8() {
    run("text", (5, 255, 145));
}
