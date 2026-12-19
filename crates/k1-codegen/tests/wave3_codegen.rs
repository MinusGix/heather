//! Run with K1_SANITIZE=1 outside the virtual memory limit for ASan + UBSan.
//! cargo test --release -p heather-k1-codegen --test wave3_codegen -- --ignored --nocapture
#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/replay.rs"]
mod replay;
mod support;
#[path = "support/timing.rs"]
mod timing;

use heather_elab_v2::Module;
use heather_k1::{Decl, Expr, Node::Const};
use heather_k1_codegen::{Error, Value, erase, erase_decls};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

const CALLERS: &str = r#"
fn payload(o: Option<GraphNode>) -> Nat {
    match Option::ok_or(o, 7) { Ok(n) => n.value, Err(e) => e }
}
fn read_live -> Nat { payload(Store::get(sample_graph(), MkKey(1, 1))) }
fn read_stale -> Nat { payload(Store::get(sample_graph(), MkKey(1, 0))) }
fn follow_live -> Nat { payload(Graph::follow(sample_graph(), MkKey(0, 0), 0)) }
fn follow_stale -> Nat { payload(Graph::follow(sample_graph(), MkKey(0, 0), 1)) }
fn follow_missing -> Nat { payload(Graph::follow(sample_graph(99), MkKey(0, 0), 2)) }

fn valid(k: Unit, v: Nat) -> Sort { v == v }
fn equal(x, y: Unit) -> Or::<x == y, x == y → Empty> { Inl(Refl(x)) }
fn row -> CertifiedEntry<Unit, Nat>(valid) { MkCertifiedEntry(Triv, 5, Refl(5)) }
fn hit -> Nat { lookup_option_payload(9, lookup(valid, equal, Triv, [row, row])) }
fn miss -> Nat { lookup_option_payload(9, lookup<Unit, Nat>(valid, equal, Triv, [])) }

fn fold_tree -> Nat {
    tree_fold(MkTreeAlg<Nat, Nat>(|x: Nat| Succ(x), |x, y: Nat| x + y),
              Node(Node(Leaf(2), Leaf(3)), Leaf(5)))
}
fn remaining -> Nat { List::len(List::drop(List::range(8), 3)) }
fn bits -> Nat { Nat::of_bit(True) + 19 + Nat::of_bit(False) }
fn keep(a: 0 + 4 = 4, b: Succ(2) = Succ(2), c: 3 = 3) -> Nat { bits }
fn certified -> Nat {
    keep(Nat::add_left_zero(4), Nat::cong(|x: Nat| Succ(x), 2, 2, Refl()), Refl())
}

fn input -> List<Nat> { [2, 4] }
theorem room: 0 <= List::len(input) { Nat::nonneg(List::len(input)) }
fn pos -> Cursor<Nat>(input) { MkCursor(Refl(), 0, room) }
fn failure_size -> Nat {
    match fail_at<Nat, Nat>(input, pos, [7, 8]) {
        Ok(s) => s.value, Err(e) => List::len(committed(input, e).expected)
    }
}
fn parse_tree -> Nat {
    match Parser::run_start(complete(token<Tree<Nat>>(7), 8), [Leaf(3)]) {
        Ok(t) => tree_fold(MkTreeAlg<Nat, Nat>(|x: Nat| x, |x, y: Nat| x + y), t),
        Err(e) => 9
    }
}
fn project -> Nat {
    read_live + read_stale + follow_live + follow_stale + follow_missing +
    hit + miss + fold_tree + remaining + certified + failure_size
}
"#;

const CASES: &[(&str, u64)] = &[
    ("read_live", 42),
    ("read_stale", 7),
    ("follow_live", 42),
    ("follow_stale", 7),
    ("follow_missing", 7),
    ("hit", 5),
    ("miss", 9),
    ("fold_tree", 13),
    ("remaining", 5),
    ("certified", 20),
    ("failure_size", 2),
    ("project", 159),
];

fn load() -> (Module, Vec<Decl>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../k1-corpus/wave3");
    let entry = root.join("entry.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    assert_eq!(
        sources
            .iter()
            .map(|file| file.name.as_str())
            .collect::<Vec<_>>(),
        [
            "bool",
            "logic",
            "nat",
            "option",
            "list",
            "store",
            "store_graph",
            "certified_lookup",
            "result",
            "option_result",
            "tree",
            "pair",
            "parser_core",
            "parser_combinators",
            "parser_primitives",
            "entry"
        ]
    );
    let mut module = Module::default();
    let mut decls = Vec::new();
    let mut extend = |source: &str, imports, path: &str| {
        let mut ast = parse_file(source);
        assert!(ast.errors.is_empty(), "{path}: {:?}", ast.errors);
        ast.roots.drain(..imports);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| panic!("{}", files::diagnostic(path, source, e.span, &e.message)));
    };
    for file in sources {
        extend(&file.text, file.imports.len(), &file.path.to_string_lossy());
    }
    extend(CALLERS, 0, "callers");
    (module, decls)
}

fn root(m: &Module, name: &str) -> Expr {
    Const(m.lookup(name).unwrap(), vec![]).expr()
}

#[test]
fn connected() {
    let (m, decls) = load();
    let parse = root(&m, "parse_tree");
    assert_eq!(support::kernel(m.env(), &parse), "3");
    // The normal declaration audit preserves opacity. Even opening the
    // checked proofs as in Wave 2 encounters an unsupported ElimEmpty.
    assert_eq!(
        erase_decls(&decls, &parse).unwrap_err(),
        Error::Unsupported("dynamic type")
    );
    let env = replay::transparent(decls, &m);
    assert_eq!(
        erase(&env, &parse).unwrap_err(),
        Error::Unsupported("absurd elimination")
    );
    for &(name, expected) in CASES {
        eprintln!("{name}");
        let e = root(&m, name);
        assert_eq!(support::kernel(m.env(), &e), expected.to_string());
        let checked = match name {
            "certified" | "failure_size" | "project" => &env,
            _ => m.env(),
        };
        let p = erase(checked, &e).unwrap();
        let src = p.c99();
        if name == "certified" {
            let plain = erase(m.env(), &root(&m, "bits")).unwrap();
            assert_eq!(p.ir(), plain.ir());
            assert_eq!(src, plain.c99());
        }
        let ir = format!("{:?}", p.ir());
        for marker in ["Id(", "Refl", "by omega", "by rw"] {
            assert!(!ir.contains(marker) && !src.contains(marker));
        }
        assert!(matches!(p.run(support::FUEL).unwrap(), Value::Nat(n) if n == expected));
        support::compiled_with("gcc", src, 8192, &expected.to_string());
    }
    support::oracle(m.env(), root(&m, "bits"), "20");
}

#[test]
#[ignore = "release timing requires gcc and GNU size"]
fn release() {
    if cfg!(debug_assertions) {
        panic!("use --release");
    }
    let compile = || {
        let start = std::time::Instant::now();
        let (m, decls) = load();
        let env = replay::transparent(decls, &m);
        let e = root(&m, "project");
        let p = erase(&env, &e).unwrap();
        let src = p.c99();
        (start.elapsed().as_secs_f64() * 1000., m, e, p, src)
    };
    let (ms, m, e, p, src) = compile();
    let times = std::array::from_fn(|i| if i == 0 { ms } else { compile().0 });
    let dir = std::env::temp_dir().join(format!("k1-wave3-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let (text, bytes, k, ir, c) = timing::runtime(&dir, m.env(), &e, &p, &src, 159);
    fs::remove_dir_all(dir).unwrap();
    println!("compile_ms C_bytes text_bytes object_bytes k1_us IR_us C_us k1/IR k1/C IR/C");
    println!(
        "{:.3} {} {text} {bytes} {k:.6} {ir:.6} {c:.6} {:.2} {:.2} {:.2}",
        timing::median(times),
        src.len(),
        k / ir,
        k / c,
        ir / c
    );
}
