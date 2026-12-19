#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

#[test]
fn compare_checked_declarations() {
    let ast = parse_file(
        "fn ident(implicit A: Sort, x: A) -> A { x }
 axiom combine(x: Nat, y: Nat): Nat;
 fn lift(x: Nat) -> Nat { match x { Zero => 0, Succ(k) => ident(combine(k,x)) } }
 theorem law(x: Nat): ident(lift(x)) == lift(x) = Refl();
 fn inc() -> Nat -> Nat { |x: Nat| Succ(x) }
 fn dep() -> Pi(|A: Sort, x: A| A) { |A: Sort, x: A| ident(x) }
 theorem same: Id(Nat,Zero,Zero) = Refl(Zero);",
    );
    let mut expected = vec![];
    heather_elab_v2::Module::default()
        .extend_with(&ast, |d| expected.push(d))
        .unwrap();
    let mut got = vec![];
    Module::default()
        .extend_with(&ast, |d| got.push(d))
        .unwrap();
    assert_eq!(got, expected);
}

#[test]
fn failed_declaration_never_published() {
    let mut m = Module::default();
    m.extend_with(&parse_file("theorem opaque: Nat = 0;"), drop)
        .unwrap();
    for src in [
        "theorem bad: 0 == 1 = Refl();",
        "theorem bad: opaque == 0 = Refl();",
        "fn bad(x: Nat) -> Nat { Nat }",
        "fn bad(x: Nat) -> Nat { unknown(x) }",
        "axiom bad: Zero;",
        "fn bad(x: Nat) -> Nat { match x { Zero => 0, Zero => 1 } }",
        "axiom opaque: Nat;",
    ] {
        let ast = parse_file(src);
        assert!(ast.errors.is_empty(), "{src}");
        let result = m.extend_with(&ast, |_| panic!("published {src}"));
        assert!(result.is_err(), "{src}");
        if src.starts_with("theorem") {
            assert_eq!(result, Err("K1 rejected declaration"));
        }
        assert_eq!(m.env().len(), 1);
    }
    m.extend_with(&parse_file("fn bad() -> Nat { opaque }"), drop)
        .unwrap();
    assert_eq!(m.env().len(), 2);
}

#[test]
fn unresolved_implicits_fail() {
    let mut m = Module::default();
    let ast = parse_file("axiom forget(implicit A: Sort): Nat; fn useIt() -> Nat { forget() }");
    assert_eq!(m.extend_with(&ast, drop), Err("unsolved implicit"));
    assert_eq!(m.env().len(), 1);
}

#[test]
fn kernel_checks_inferred_implicit_domains() {
    // Solving A := Sort would make the result fit, but Sort : Sort 1.
    let ast = parse_file(
        "fn ident(implicit A: Sort, x: A) -> A { x }
                          fn bad() -> Sort { ident(Nat) }",
    );
    let mut m = Module::default();
    assert_eq!(m.extend_with(&ast, drop), Err("K1 rejected declaration"));
    assert_eq!(m.env().len(), 1);
}
