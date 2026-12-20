#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, Surface, format_ast, parse_file};
use std::{fs, path::Path, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/wave10");

const PORTS: [(&str, usize); 30] = [
    ("algebra/ordered_sign", 3),
    ("arch/x86_64/x86_64_layout", 3),
    ("arch/x86_64/x86_64_relative_bounds", 3),
    ("arch/x86_64/x86_64_stack", 3),
    ("bitvec/bitvec_bytes", 3),
    ("bitvec/bitvec_nat", 2),
    ("bitvec/bitvec_order", 3),
    ("bitvec/bitvec_zero_mask", 3),
    ("data/backtrack_union_find", 3),
    ("data/egraph_history", 3),
    ("data/patricia_bits", 2),
    ("data/patricia_map", 3),
    ("itree/coitree", 2),
    ("itree/coitree_lag", 3),
    ("itree/itree_deep", 4),
    ("locale/formal_topology", 3),
    ("locale/frame", 3),
    ("machine/part", 3),
    ("machine/part_path", 4),
    ("machine/vector_path", 2),
    ("num/bounded_int", 3),
    ("num/float/dyadic", 3),
    ("num/float/interval", 3),
    ("num/float/summation", 4),
    ("num/int", 2),
    ("num/rat", 3),
    ("os/linux/linux_calls", 5),
    ("os/linux/linux_world", 2),
    ("text/regex/dfa", 2),
    ("text/regex/matcher", 3),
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
                .replace("while m > 0 decreasing", "while m > 0 decreases")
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
    let mut expected = vec![("support", 12), ("entry", 9)];
    for (path, count) in PORTS {
        let (area, name) = path.rsplit_once('/').unwrap();
        assert!(
            root.join(format!("../../../lib/std/{path}.hthr")).is_file(),
            "missing {path}"
        );
        for wave in 1..=9 {
            // Earlier waves also qualified names, e.g. parser_core.
            for stem in [
                name.to_owned(),
                format!("{}_{name}", area.replace('/', "_")),
                format!("{}_{name}", area.rsplit('/').next().unwrap()),
            ] {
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

    assert_eq!(decls.len(), 254);
    assert!(module.lookup("stride_eq").is_some());
    let entry_text = &sources.iter().find(|f| f.name == "entry").unwrap().text;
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
    ] {
        assert!(text.contains(form), "lost coverage of {form}");
    }
    for form in ["decreases n", "while m > 0 decreasing m", "= stride_eq("] {
        assert!(entry_text.contains(form), "lost entry coverage of {form}");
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
fn wave10() {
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
fn wave10_bench() {
    let bytes = project();
    let dir = std::env::temp_dir().join(format!("k1-wave10-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = Command::new("bash")
        .arg("tests/support/wave10_bench.sh")
        .arg(ROOT)
        .arg(&dir)
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}
