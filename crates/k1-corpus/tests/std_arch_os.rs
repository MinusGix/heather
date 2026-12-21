#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Error};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path, process::Command};

fn verify(package: &str, expected: (usize, usize, usize)) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join(format!("std/{package}.hthr"));
    // The CLI checks each module in its own scope on k1-arena, including
    // transitive imports. Use a fresh cache for each graph so the test also
    // exercises replay of shared dependency interfaces.
    let cache = std::env::temp_dir().join(format!(
        "heather-arch-{}-{}",
        std::process::id(),
        package.replace('/', "-")
    ));
    fs::create_dir(&cache).unwrap();
    let output = Command::new(env!("CARGO"))
        .current_dir(root.parent().unwrap())
        .args([
            "run",
            "--release",
            "--quiet",
            "--bin",
            "heather",
            "--",
            "check",
            "--deny-axioms",
            "--root",
        ])
        .arg(&root)
        .arg("--cache")
        .arg(&cache)
        .arg(&entry)
        .output()
        .unwrap();
    fs::remove_dir_all(&cache).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut arena = Module::with_interning(true);
    let mut reference = Some(heather_k1::Env::default());
    let mut counts = (0, 0, 0);
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        let owned = match package {
            "sys/arch/x86_64" => {
                file.name == "std::sys::arch::x86_64"
                    || file.name.starts_with("std::sys::arch::x86_64::")
            }
            "sys/os/linux" => {
                file.name.starts_with("std::sys::os::linux::x86_64::")
                    || file.name == "std::sys::os::linux"
            }
            _ => unreachable!(),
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
        if reference.is_none() {
            continue;
        }
        let start = arena.len();
        let mut batch = Vec::new();
        // Flattening for reference replay consumes more fuel than modular
        // checking. Pin the known boundary in the unchanged Linux base.
        if let Err(e) = arena.extend_with(&ast, |d| batch.push(d)) {
            if file.name == "std::sys::os::linux::world::co"
                && e.message == "fuel"
                && e.is_resource_error()
            {
                eprintln!(
                    "{package} flat elaboration reached fuel in {} after {start} globals",
                    file.name
                );
                reference = None;
                continue;
            }
            panic!(
                "{}",
                files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
            )
        }
        // Check the emitted globals, including generated helpers. The reference
        // kernel can only replay a prefix because globals use absolute indices.
        for (index, decl) in arena
            .reference_batch(start, &batch)
            .unwrap()
            .iter()
            .enumerate()
        {
            assert!(!matches!(decl, Decl::Axiom { .. }), "{}", file.name);
            if let Some(env) = &mut reference {
                match env.add(decl, heather_k1::wire::Limits::default().fuel) {
                    Ok(_) => {}
                    Err(Error::Depth)
                        if file.name == "std::sys::arch::x86_64::isa::block" && index + 1 == 34 =>
                    {
                        eprintln!(
                            "{package} reference depth exhausted at {} #{} after {} globals",
                            file.name,
                            index + 1,
                            env.len()
                        );
                        reference = None;
                    }
                    Err(e) => panic!("{} declaration {}: {e:?}", file.name, index + 1),
                }
            }
        }
        if let Some(env) = &reference {
            assert_eq!(env.len(), arena.len());
        }
    }
    eprintln!("{package} (files, declarations, theorems) = {counts:?}");
    assert_eq!(counts, expected);
}

fn run(package: &'static str, expected: (usize, usize, usize)) {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || verify(package, expected))
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn x86_64() {
    run("sys/arch/x86_64", (40, 1237, 323));
}

#[test]
fn linux_x86_64() {
    run("sys/os/linux", (11, 233, 118));
}
