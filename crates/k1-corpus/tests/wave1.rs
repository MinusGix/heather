#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::parse_file;

fn check(src: &str, declarations: usize, theorems: usize) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors.first());
    let mut module = Module::default();
    let mut decls = Vec::new();
    module
        .extend_with(&ast, |decl| decls.push(decl))
        .unwrap_or_else(|e| {
            let line = 1 + src[..e.span.start as usize].matches('\n').count();
            panic!("line {line} {:?}: {}", &src[e.span], e.message)
        });

    // Count the declarations inside namespaces, including local dependencies.
    assert_eq!(decls.len(), declarations);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let proofs = decls
        .iter()
        .filter(|d| {
            matches!(
                d,
                Decl::Def {
                    reducible: false,
                    ..
                }
            )
        })
        .count();
    assert_eq!(proofs, theorems);
    let bytes = wire::encode(&decls).unwrap();
    let replay = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(replay.len(), module.env().len());
}

macro_rules! wave1 {
    ($name:ident, $decls:literal, $proofs:literal) => {
        #[test]
        fn $name() {
            let src = include_str!(concat!("../wave1/", stringify!($name), ".hthr"));
            check(src, $decls, $proofs);
        }
    };
}

wave1!(pair, 3, 1);
wave1!(erased, 2, 1);
wave1!(location, 9, 3);
wave1!(logic, 65, 50);
wave1!(option_result, 5, 2);
wave1!(relation_function, 3, 1);
wave1!(certified_lookup, 12, 4);
