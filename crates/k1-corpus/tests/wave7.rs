#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, format_ast, parse_file};
use std::{fs, path::Path, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/wave7");
const PORTS: [(&str, usize); 18] = [
    ("array_dense", 3),
    ("big_operator", 4),
    ("bitset", 3),
    ("bitvec_bits", 4),
    ("bitvec_bounds", 4),
    ("bitvec_concat", 2),
    ("bitvec_count", 8),
    ("bitvec_loop", 2),
    ("bitvec_resize", 4),
    ("bitvec_shift_nat", 4),
    ("bitvec_signed", 8),
    ("byte", 3),
    ("finite_fold", 3),
    ("list_pointwise", 3),
    ("swiss_table", 3),
    ("trail_array", 6),
    ("vector", 4),
    ("xor_filter", 3),
];

fn project(entry: &str) -> Vec<u8> {
    let root = Path::new(ROOT);
    let path = root.join(entry);
    let sources = files::discover(&path, Some(root), fs::read_to_string(&path).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut ports = Vec::new();
    for file in &sources {
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}: {:?}", file.name, ast.errors);
        // The formatter normalizes the accepted loop alias. Keep testing the input spelling.
        assert_eq!(
            format_ast(&ast),
            file.text
                .replace("while n > 0 decreasing", "while n > 0 decreases")
        );
        for forbidden in ["sorry", "defer("] {
            assert!(!file.text.contains(forbidden), "{}", file.name);
        }
        let mut proofs = 0;
        for d in &ast.decls {
            match d.kind.item {
                Item::Axiom(..) => panic!("axiom in {}", file.name),
                Item::Theorem(..) => proofs += 1,
                _ => {}
            }
        }
        match file.name.as_str() {
            "support" => assert_eq!(proofs, 2),
            "entry" => assert_eq!(proofs, 6),
            "termination" => assert_eq!(proofs, 6),
            name => ports.push((name, proofs)),
        }
        ast.roots.drain(..file.imports.len());
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    ports.sort_unstable();
    if entry == "entry.hthr" {
        assert_eq!(ports, PORTS);
        assert_eq!(sources.len(), 21);
        assert_eq!(decls.len(), 215);
        assert!(module.lookup("measured_eq").is_some());
        let text = sources.iter().map(|f| f.text.as_str()).collect::<String>();
        for form in [
            "decreases n",
            "while n > 0 decreasing n",
            "= measured_eq(",
            "= omega()",
            "= simp()",
            ":= calc {",
            "= apply(",
            "designation - :=",
            "register simp",
        ] {
            assert!(text.contains(form), "lost coverage of {form}");
        }
    } else {
        assert_eq!(ports, [("bitvec_concat", 2), ("bitvec_loop", 2)]);
        assert_eq!(decls.len(), 102);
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
fn wave7() {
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
fn wave7_bench() {
    let bytes = project("entry.hthr");
    let dir = std::env::temp_dir().join(format!("k1-wave7-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = Command::new("bash")
        .arg("tests/support/wave7_bench.sh")
        .arg(ROOT)
        .arg(&dir)
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}
