#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::parse_file;

macro_rules! fixture {
    ($name:ident, $decls:literal, $proofs:literal) => {
        (
            stringify!($name),
            include_str!(concat!("../wave2/", stringify!($name), ".hthr")),
            $decls,
            $proofs,
        )
    };
}

#[test]
fn wave2() {
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (name, src, count, proofs) in [
        fixture!(bool, 15, 9),
        // The first omega proof also installs 59 arithmetic declarations
        // (52 opaque). Replay and axiom checks cover the entire prefix.
        fixture!(nat, 81, 70),
        fixture!(option, 14, 5),
        fixture!(list, 16, 9),
        fixture!(result, 8, 2),
        fixture!(set_ops, 5, 0),
        fixture!(tree, 13, 5),
        fixture!(galois, 15, 11),
        fixture!(nucleus, 9, 1),
        fixture!(parser_core, 19, 2),
        fixture!(parser_combinators, 16, 2),
        fixture!(parser_primitives, 8, 0),
        fixture!(bit_tree, 5, 5),
        // Concrete callers exercise consumption, diagnostics and commitment.
        (
            "parser examples",
            r#"
            theorem one: Parser::run_start(complete(token<Nat>(7), 8), [3]) = Ok<Nat, ErrorView>(3) { Refl() }
            theorem empty_input: Parser::run_start(token<Nat>(7), []) =
                Err<Nat, ErrorView>(ErrorView::mk(0, [7], Retryable)) { Refl() }
            theorem extra_input: Parser::run_start(complete(token<Nat>(7), 8), [3, 4]) =
                Err<Nat, ErrorView>(ErrorView::mk(1, [8], Committed)) { Refl() }
        "#,
            3,
            3,
        ),
    ] {
        assert!(!src.contains("sorry"), "{name}");
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{name}: {:?}", ast.errors.first());
        let start = decls.len();
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                let line = 1 + src[..e.span.start as usize].matches('\n').count();
                panic!("{name}:{line} {:?}: {}", &src[e.span], e.message)
            });
        let added = &decls[start..];
        assert!(
            !added.iter().any(|d| matches!(d, Decl::Axiom { .. })),
            "{name}"
        );
        let opaque = added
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
        assert_eq!(added.len(), count, "{name}");
        assert_eq!(opaque, proofs, "{name}");
    }
    let bytes = wire::encode(&decls).unwrap();
    let replay = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(replay.len(), module.env().len());
}
