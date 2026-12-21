#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, Surface, format_ast, parse_file};
use std::{fs, path::Path, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/wave8");

const PORTS: [(&str, usize); 20] = [
    ("algebra/lattice", 3),
    ("algebra/order", 2),
    ("data/byte_trie", 3),
    ("data/eytzinger", 7),
    ("data/fin", 5),
    ("data/fintype", 3),
    ("data/list_words", 2),
    ("data/perm", 2),
    ("data/sparse_set", 3),
    ("data/store_copy", 5),
    ("data/store_path", 5),
    ("data/view", 3),
    ("data/wbtree", 4),
    ("num/bounded", 4),
    ("num/sub_repr", 5),
    ("parser/contracts", 4),
    ("parser/recursion", 3),
    ("parser/repetition", 5),
    ("relation/labelled_transition", 3),
    ("relation/relation_props", 4),
];

fn project(entry: &str) -> Vec<u8> {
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
    if entry == "entry.hthr" {
        let mut expected = vec![("support", 4), ("entry", 5), ("termination", 4)];
        for (path, count) in PORTS {
            let name = path.rsplit_once('/').unwrap().1;
            let original = root.join(format!("../../../lib/std/{path}.hthr"));
            assert!(original.is_file(), "missing {path}");
            for wave in 1..=7 {
                assert!(
                    !root.join(format!("../wave{wave}/{name}.hthr")).exists(),
                    "duplicate {name}"
                );
            }
            expected.push((name, count));
        }
        expected.sort_unstable();
        assert_eq!(ports, expected);
        assert_eq!(decls.len(), 213);
        assert!(module.lookup("measured_eq").is_some());
        let text = sources.iter().map(|f| f.text.as_str()).collect::<String>();
        for form in [
            "decreases n",
            "while n > 0 decreasing n",
            "= measured_eq(",
            "= omega()",
            "= simp()",
            ":= calc {",
            "= by calc {",
            "= apply(",
            "generate decidable_eq(",
            "generate ext(",
            "designation * :=",
            "register simp",
        ] {
            assert!(text.contains(form), "lost coverage of {form}");
        }
    } else {
        assert_eq!(
            ports,
            [
                ("contracts", 4),
                ("repetition", 5),
                ("support", 4),
                ("termination", 4)
            ]
        );
        assert_eq!(decls.len(), 106);
        let text = &sources.last().unwrap().text;
        for form in ["decreases n", "while n > 0 decreasing n", "= measured_eq("] {
            assert!(text.contains(form), "lost coverage of {form}");
        }
        assert!(module.lookup("measured_eq").is_some());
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
fn wave8() {
    // Leave stack space for conversion of open while-loop examples.
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            project("entry.hthr");
            project("termination.hthr");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "release cache and independent replay benchmark"]
fn wave8_bench() {
    let bytes = project("entry.hthr");
    let dir = std::env::temp_dir().join(format!("k1-wave8-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = Command::new("bash")
        .arg("tests/support/wave8_bench.sh")
        .arg(ROOT)
        .arg(&dir)
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}
