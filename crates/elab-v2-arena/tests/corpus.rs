#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::{Item, parse_file};

macro_rules! source {
    ($wave:literal, $name:ident) => {
        include_str!(concat!("../../k1-corpus/", $wave, "/", stringify!($name), ".hthr"))
    };
}

// As in the corpus loader, process imports before passing a file to the
// elaborator. Count callbacks for every full file, including namespaces.
fn check(module: &mut Module, src: &str, count: usize) {
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let imports = ast.roots.iter().take_while(|&&id| matches!(ast[id].kind.item, Item::Import(_))).count();
    ast.roots.drain(..imports);
    let mut n = 0;
    module.extend_with(&ast, |_| n += 1)
        .unwrap_or_else(|e| panic!("after {n} at {} {:?}: {}", src[..e.span.start as usize].lines().count(), &src[e.span], e.message));
    assert_eq!(n, count);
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

// The complete waves exercise the proof dependencies too. Keep these
// executable in corpus order for Phase 3, including the parser clients.
#[test]
#[ignore = "Phase 3: omega and rw install arithmetic and supply List/Option proofs"]
fn wave2_full() {
    let mut m = Module::default();
    check(&mut m, source!("wave2", bool), 15);
    check(&mut m, source!("wave2", nat), 21);
    check(&mut m, source!("wave2", option), 14);
    check(&mut m, source!("wave2", list), 16);
    check(&mut m, source!("wave2", result), 8);
    check(&mut m, source!("wave2", set_ops), 5);
    check(&mut m, source!("wave2", tree), 13);
    check(&mut m, source!("wave2", galois), 15);
    check(&mut m, source!("wave2", nucleus), 9);
    check(&mut m, source!("wave2", parser_core), 19);
    check(&mut m, source!("wave2", parser_combinators), 16);
    check(&mut m, source!("wave2", parser_primitives), 8);
    check(&mut m, source!("wave2", bit_tree), 5);
}

#[test]
#[ignore = "Phase 3: transitive imports require omega and rw"]
fn wave3_full() {
    let mut m = Module::default();
    check(&mut m, source!("wave3", bool), 15);
    check(&mut m, source!("wave3", logic), 2);
    check(&mut m, source!("wave3", nat), 21);
    check(&mut m, source!("wave3", option), 13);
    check(&mut m, source!("wave3", list), 17);
    check(&mut m, source!("wave3", store), 8);
    check(&mut m, source!("wave3", store_graph), 4);
    check(&mut m, source!("wave3", certified_lookup), 9);
    check(&mut m, source!("wave3", result), 8);
    check(&mut m, source!("wave3", option_result), 3);
    check(&mut m, source!("wave3", tree), 14);
    check(&mut m, source!("wave3", pair), 3);
    check(&mut m, source!("wave3", parser_core), 18);
    check(&mut m, source!("wave3", parser_combinators), 16);
    check(&mut m, source!("wave3", parser_primitives), 8);
    check(&mut m, source!("wave3", entry), 5);
}
