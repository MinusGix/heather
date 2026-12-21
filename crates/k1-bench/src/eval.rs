//! cargo run --release -p heather-k1-bench -- --eval
use super::modules::files;
use heather_elab_v2_arena::Module;
use heather_k1::{Expr, Node::Const, wire};
use heather_syntax_v2::parse_file;
use k1_arena::Arena;
use std::{fs, path::Path, time::Instant};

const GAS: u64 = 100_000_000;

fn median(answer: &Expr, mut eval: impl FnMut() -> Expr) -> u128 {
    assert_eq!(&eval(), answer);
    let mut times = [0; 5];
    for ns in &mut times {
        let start = Instant::now();
        let value = eval();
        *ns = start.elapsed().as_nanos();
        assert_eq!(&value, answer);
    }
    times.sort_unstable();
    times[2]
}

fn project(entry_rel: &str, names: &[&str]) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std").join(format!("{entry_rel}.hthr"));
    let sources = files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut decls = Vec::new();
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(ast.errors.is_empty(), "{}", file.name);
        ast.roots.drain(..file.imports.len());
        let start = module.len();
        let mut batch = Vec::new();
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| panic!("{}: {e:?}", file.name));
        decls.extend(module.reference_batch(start, &batch).unwrap());
    }
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let mut db = Arena::from_wire(&bytes, wire::Limits::default(), false).unwrap();
    let global = |name| Const(module.lookup(name).unwrap(), vec![]).expr();
    let answer = global("True");
    for name in names {
        let call = global(name);
        let id = db.import(&call).unwrap();
        let reference = median(&answer, || env.whnf(0, &call, GAS).unwrap());
        let arena = median(&answer, || db.whnf(0, id, GAS).unwrap());
        println!("{name} median ns: k1 {reference}, arena {arena}");
    }
}

pub fn run() {
    project("tactic/base", &["learn_and_jump"]);
    project("num", &["nat_root", "int_remainder"]);
    project("tactic/engines", &["diagnose_wrap"]);
}
