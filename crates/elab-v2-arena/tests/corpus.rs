#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::{Item, parse_file};

macro_rules! source {
    ($wave:literal, $name:ident) => {
        include_str!(concat!("../../k1-corpus/", $wave, "/", stringify!($name), ".hthr"))
    };
}

// As in the corpus loader, process imports before passing a file to the
// elaborator. Count callbacks for every full file, including namespaces.
fn check(module: &mut Module, src: &str, count: usize) -> Vec<Decl> {
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let imports = ast.roots.iter().take_while(|&&id| matches!(ast[id].kind.item, Item::Import(_))).count();
    ast.roots.drain(..imports);
    let start = module.len();
    let mut batch = vec![];
    module.extend_with(&ast, |d| batch.push(d)).unwrap_or_else(|e| {
        panic!("after {} at {} {:?}: {}", batch.len(), src[..e.span.start as usize].lines().count(),
               &src[e.span], e.message)
    });
    assert_eq!(batch.len(), count);
    module.reference_batch(start, &batch).unwrap()
}

fn replay(module: &Module, decls: &[Decl]) {
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.len());
}

#[test]
fn wave2_independent_files() {
    let mut m = Module::default();
    check(&mut m, source!("wave2", bool), 15);
    check(&mut m, source!("wave2", result), 8);
    check(&mut m, source!("wave2", tree), 13);
    check(&mut m, source!("wave2", galois), 15);
    check(&mut m, source!("wave2", nucleus), 9);
}

// Only the dependencies use a subset. Take their real, checked definitions
// straight from the AST, without stubs or proof replacements.
fn dependency(m: &mut Module, src: &str, names: &[&str]) {
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty());
    let keep: Vec<_> = ast.decls.iter().map(|decl| match &decl.kind.item {
        Item::Fn(h, ..) | Item::Inductive(h, ..) => names.contains(&ast[h.name.kind]),
        Item::Namespace(..) => true,
        _ => false,
    }).collect();
    for decl in &mut ast.decls {
        if let Item::Namespace(_, children) = &mut decl.kind.item {
            children.retain(|id| keep[id.0 as usize]);
        }
    }
    ast.roots.retain(|id| keep[id.0 as usize]);
    let mut n = 0;
    m.extend_with(&ast, |_| n += 1).unwrap();
    assert_eq!(n, names.len());
}

#[test]
fn wave3_without_tactic_proofs() {
    let mut m = Module::default();
    check(&mut m, source!("wave3", bool), 15);
    check(&mut m, source!("wave3", logic), 2);
    dependency(&mut m, source!("wave3", nat), &["same"]);
    dependency(&mut m, source!("wave3", option), &["Option", "and_then"]);
    dependency(&mut m, source!("wave3", list), &["List", "nth"]);
    check(&mut m, source!("wave3", store), 8);
    check(&mut m, source!("wave3", store_graph), 4);
    check(&mut m, source!("wave3", certified_lookup), 9);
    check(&mut m, source!("wave3", result), 8);
    check(&mut m, source!("wave3", option_result), 3);
    check(&mut m, source!("wave3", tree), 14);
    check(&mut m, source!("wave3", pair), 3);
}

// Each full wave includes the 57 declarations installed by the first
// omega proof. Replay the complete callback stream in import order.
#[test]
fn wave2_full() {
    let mut m = Module::default();
    let mut decls = vec![];
    decls.extend(check(&mut m, source!("wave2", bool), 15));
    decls.extend(check(&mut m, source!("wave2", nat), 21 + 57));
    decls.extend(check(&mut m, source!("wave2", option), 14));
    decls.extend(check(&mut m, source!("wave2", list), 16));
    decls.extend(check(&mut m, source!("wave2", result), 8));
    decls.extend(check(&mut m, source!("wave2", set_ops), 5));
    decls.extend(check(&mut m, source!("wave2", tree), 13));
    decls.extend(check(&mut m, source!("wave2", galois), 15));
    decls.extend(check(&mut m, source!("wave2", nucleus), 9));
    decls.extend(check(&mut m, source!("wave2", parser_core), 19));
    decls.extend(check(&mut m, source!("wave2", parser_combinators), 16));
    decls.extend(check(&mut m, source!("wave2", parser_primitives), 8));
    decls.extend(check(&mut m, source!("wave2", bit_tree), 5));
    replay(&m, &decls);
}

#[test]
fn wave3_full() {
    let mut m = Module::default();
    let mut decls = vec![];
    decls.extend(check(&mut m, source!("wave3", bool), 15));
    decls.extend(check(&mut m, source!("wave3", logic), 2));
    decls.extend(check(&mut m, source!("wave3", nat), 21 + 57));
    decls.extend(check(&mut m, source!("wave3", option), 13));
    decls.extend(check(&mut m, source!("wave3", list), 17));
    decls.extend(check(&mut m, source!("wave3", store), 8));
    decls.extend(check(&mut m, source!("wave3", store_graph), 4));
    decls.extend(check(&mut m, source!("wave3", certified_lookup), 9));
    decls.extend(check(&mut m, source!("wave3", result), 8));
    decls.extend(check(&mut m, source!("wave3", option_result), 3));
    decls.extend(check(&mut m, source!("wave3", tree), 14));
    decls.extend(check(&mut m, source!("wave3", pair), 3));
    decls.extend(check(&mut m, source!("wave3", parser_core), 18));
    decls.extend(check(&mut m, source!("wave3", parser_combinators), 16));
    decls.extend(check(&mut m, source!("wave3", parser_primitives), 8));
    decls.extend(check(&mut m, source!("wave3", entry), 5));
    replay(&m, &decls);
}

#[allow(dead_code)]
#[path = "../../k1-modules/src/files.rs"]
mod files;

fn project(wave: &str, entry: &str, expected: &[(&str,usize)]) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../k1-corpus").join(wave);
    let entry = root.join(entry);
    let sources = files::discover(&entry, Some(&root), std::fs::read_to_string(&entry).unwrap()).unwrap();
    assert_eq!(sources.len(), expected.len());
    let mut module = Module::default();
    let mut decls = vec![];
    for (file, &(name, count)) in sources.iter().zip(expected) {
        assert_eq!(file.name, name);
        decls.extend(check(&mut module, &file.text, count));
    }
    replay(&module, &decls);
}

#[test]
fn wave4_full() {
    project("wave4", "entry.hthr", &[
        ("support", 15 + 57),
        ("bitvec", 14),
        ("nat_map", 10),
        ("incremental_cc", 9),
        ("tree_finite_set", 3),
        ("tree_list_set_transfer", 4),
        ("bitvec_rotate", 4),
        ("elf64", 14),
        ("k0_5_elf", 5),
        ("x86_64", 15),
        ("c0", 10),
        ("k0_5_dag", 3),
        ("x86_64_data_read", 9),
        ("c0_ir", 7),
        ("c0_func", 3),
        ("c0_high", 19),
        ("k0_5_arena", 17),
        ("k0_5_whnf", 17),
        ("k0_5_core", 48),
        ("k0_5_conv", 17),
        ("k0_5_check", 12),
        ("k0_5_parse", 7),
        ("entry", 13),
    ]);
}

#[test]
fn wave5_full() {
    project("wave5", "entry.hthr", &[
        ("support", 10 + 57),
        ("bitblast", 4),
        ("bitvec_omega", 8),
        ("cdcl_replay_complete", 2),
        ("hgrind_core", 5),
        ("k0_domain_tok", 5),
        ("longest", 17),
        ("omega", 6),
        ("regalloc", 10),
        ("relation", 6),
        ("robin_hood", 8),
        ("solver_auto_path", 6),
        ("char", 9),
        ("string", 13),
        ("entry", 1),
    ]);
}

#[test]
fn selfcheck_full() {
    project("selfcheck", "examples.hthr", &[
        ("level", 44),
        ("expr", 9),
        ("check", 72),
        ("decoder", 52),
        ("examples", 31),
    ]);
}

#[test]
fn standalone_corpus_and_data() {
    let corpus: [(&str, &str); 13] = [
        ("binary", source!("corpus", binary)),
        ("c0_mini", source!("corpus", c0_mini)),
        ("codata_itree", source!("corpus", codata_itree)),
        ("control", source!("corpus", control)),
        ("deque", source!("corpus", deque)),
        ("instances", source!("corpus", instances)),
        ("isort", source!("corpus", isort)),
        ("list_option", source!("corpus", list_option)),
        ("nat_arith", source!("corpus", nat_arith)),
        ("registers", source!("corpus", registers)),
        ("ripple", source!("corpus", ripple)),
        ("rose", source!("corpus", rose)),
        ("vec_indexed", source!("corpus", vec_indexed)),
    ];
    let data = include_str!("../../elab-v2/tests/data.hthr");
    for (name, src) in corpus.into_iter().chain([("data", data)]) {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{name} {:?}", ast.errors);
        let mut module = Module::default();
        let mut batch = vec![];
        module.extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| panic!("{name} after {} at {:?}: {}", batch.len(), &src[e.span], e.message));
        replay(&module, &module.reference_batch(0, &batch).unwrap());
    }
}
