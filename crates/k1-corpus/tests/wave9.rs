#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, Surface, format_ast, parse_file};
use std::{fs, path::Path, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/wave9");

const PORTS: [(&str, usize); 26] = [
    ("algebra/algebra_rel", 3),
    ("algebra/difference", 2),
    ("algebra/fixpoint", 3),
    ("algebra/morphism", 3),
    ("algebra/pcm", 3),
    ("algebra/pcm_share", 3),
    ("algebra/semiring", 3),
    ("core/clone", 2),
    ("core/loop", 4),
    ("core/when", 2),
    ("data/collection_api", 3),
    ("data/sorting", 4),
    ("itree/itree", 3),
    ("itree/itree_state", 3),
    ("itree/itree_trace", 3),
    ("machine/layout", 4),
    ("machine/list_path", 3),
    ("machine/memory", 3),
    ("machine/path", 3),
    ("machine/stored", 3),
    ("machine/word_repr", 2),
    ("parser/diagnostics", 4),
    ("relation/transition", 4),
    ("text/decimal", 4),
    ("text/regex", 4),
    ("text/utf8", 7),
];

fn project() -> Vec<u8> {
    let entry = "entry.hthr";
    let root = Path::new(ROOT);
    let path = root.join(entry);
    let sources = files::discover(&path, Some(root), fs::read_to_string(&path).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut ports = Vec::new();
    let mut loc = 0;
    let mut declarations = 0;
    let mut theorems = 0;
    for file in &sources {
        loc += file.text.lines().count();
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors);
        assert_eq!(
            format_ast(&ast),
            file.text
                .replace("while n > 0 decreasing", "while n > 0 decreases")
        );
        for forbidden in ["sorry", "defer("] {
            assert!(!file.text.contains(forbidden), "{}", file.name);
        }
        let mut proofs = 0;
        for (i, d) in ast.decls.iter().enumerate() {
            // Generate directives have an Axiom placeholder in syntax-v2.
            // Check the elaborated declarations and replayed globals below.
            if ast
                .syntax
                .iter()
                .any(|s| matches!(s, Surface::Generate(id) if id.0 as usize == i))
            {
                continue;
            }
            match d.kind.item {
                Item::Axiom(..) => panic!("axiom in {}", file.name),
                Item::Theorem(..) => proofs += 1,
                Item::Import(..) | Item::Register(..) | Item::LinkedDesignation(..) => continue,
                _ => {}
            }
            declarations += 1;
        }
        theorems += proofs;
        ports.push((file.name.as_str(), proofs));
        ast.roots.drain(..file.imports.len());
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                );
            });
    }
    ports.sort_unstable();
    eprintln!("{entry}: {loc} lines, {declarations} source declarations, {theorems} theorems");
    let mut expected = vec![("support", 6), ("entry", 4)];
    for (path, count) in PORTS {
        let (area, name) = path.rsplit_once('/').unwrap();
        assert!(
            root.join(format!("../../../lib/std/{path}.hthr")).is_file(),
            "missing {path}"
        );
        for wave in 1..=8 {
            // Earlier waves also qualified names, e.g. parser_core.
            for stem in [name.to_owned(), format!("{area}_{name}")] {
                assert!(
                    !root.join(format!("../wave{wave}/{stem}.hthr")).exists(),
                    "duplicate {path}"
                );
            }
        }
        expected.push((name, count));
    }
    expected.sort_unstable();
    assert_eq!(ports, expected);
    assert_eq!(decls.len(), 230);
    assert!(module.lookup("countdown_eq").is_some());
    let text = sources.iter().map(|f| f.text.as_str()).collect::<String>();
    for form in [
        "= omega()",
        "= simp()",
        ":= calc {",
        "= by calc {",
        "= apply(",
        "generate decidable_eq(",
        "generate ext(",
        "designation * :=",
        "register simp",
        "decreases n",
        "while n > 0 decreasing n",
        "= countdown_eq(",
    ] {
        assert!(text.contains(form), "lost coverage of {form}");
    }
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!(
        "{entry}: {} roots, {} globals, {} bytes",
        decls.len(),
        env.len(),
        bytes.len()
    );
    bytes
}

#[test]
fn wave9() {
    // Leave stack space for conversion of open while-loop examples.
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            project();
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "release cache and independent replay benchmark"]
fn wave9_bench() {
    let bytes = project();
    let dir = std::env::temp_dir().join(format!("k1-wave9-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = Command::new("bash")
        .arg("tests/support/wave9_bench.sh")
        .arg(ROOT)
        .arg(&dir)
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}
