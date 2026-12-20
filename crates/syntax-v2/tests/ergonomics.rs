#![forbid(unsafe_code)]
use heather_syntax_v2::{format_ast, parse_decl};

#[test]
fn binding_and_pattern_round_trips() {
    for src in [
        "fn f -> M { let x <- a; let y ← b; pure(x + y) }",
        "fn f -> M { match <- get() { Some(x) => pure(x), _ => none } }",
        "fn f -> T { if let Some(v) = o { v } else { d } }",
        "fn f -> T { a < -b }",
    ] {
        let printed = format_ast(&parse_decl(src).unwrap());
        assert_eq!(printed, format_ast(&parse_decl(&printed).unwrap()));
        assert!(!printed.contains("#match"));
    }
    for bad in ["let x < -a; x", "match < -a { _ => x }", "if let Some(x) = o { x }"] {
        assert!(parse_decl(&format!("fn f -> T {{ {bad} }}")).is_err());
    }
}
