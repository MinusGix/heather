#![forbid(unsafe_code)]
use heather_elab_v2_arena::{Error, Module};
use heather_syntax_v2::parse_file;

// Loops need the library. See `crates/k1-cli/tests/loops.hthr` for them.

fn elaborate(src: &str) -> Result<Module, Error> {
    let mut m = Module::default();
    m.extend_with(&parse_file(src), drop)?;
    Ok(m)
}

fn bad(src: &str) -> Error {
    elaborate(src).err().expect("unexpected success")
}

fn good(src: &str) {
    elaborate(src).unwrap_or_else(|e| panic!("{} at {:?}", e.message, &src[e.span]));
}

#[test]
fn reassign_reads_previous_version() {
    good(r#"
        fn bump(n: Nat) -> Nat {
            var x: Nat := n;
            x = Succ(x);
            let snapshot = x;
            x = 0;
            x = Succ(snapshot);
            x
        }
        theorem bumped: bump(3) == 5 { Refl() }
    "#);
}

#[test]
fn branches_join_and_respect_shadowing() {
    // The variables that an `if` changes come out of it as one tuple with their names.
    good(r#"
        inductive Bool { True, False }
        struct Pair<A, B> { fst: A, snd: B }
        fn Pair::Named(names: Nat, T: Sort) -> Sort { T }
        fn choose(b: Bool) -> Nat {
            var x := 1;
            var y := 2;
            if b { x = y; y = Succ(x); } else { y = x; var x := 8; x = 9; };
            if b { x = y; } else { y = 6; };
            x
        }
        theorem yes: choose(True) == 3 { Refl() }
        theorem no: choose(False) == 1 { Refl() }
    "#);
    let src = "inductive Bool { False, True } fn bad -> Nat {
        var x := 0; if True { x = 1; } else { x = False; }; x }";
    let e = bad(src);
    assert_eq!(&src[e.span], "False");
}

#[test]
fn unbounded_while_rolls_back_the_declaration() {
    let mut m = elaborate("fn keep -> Nat { 1 }").unwrap();
    let before = m.len();
    let statement = "while x { x = Succ(x); }";
    let src = format!("fn bad -> Nat {{ var x := 0; {statement} x }}");
    let e = m.extend_with(&parse_file(&src), drop).unwrap_err();
    assert_eq!(&src.as_str()[e.span], "x");
    assert_eq!(e.message, "this needs `Decide` from `std::core::bool`. Add `import std::core;`");
    assert_eq!(m.len(), before);
    m.extend_with(&parse_file("fn bad -> Nat { keep }"), drop).unwrap();
}

#[test]
fn mut_parameters_are_local_values() {
    good(r#"
        fn advance(mut x: Nat, n: Nat) -> Nat {
            x = Succ(x);
            x = x + n;
            x
        }
        fn caller -> Nat {
            var original := 3;
            let result = advance(original, 2);
            original
        }
        theorem changed: advance(3, 2) == 6 { Refl() }
        theorem unchanged: caller == 3 { Refl() }
    "#);
}

#[test]
fn immutable_targets_and_unsupported_mut_are_located() {
    for (src, msg) in [
        ("fn bad -> Nat { let x = 1; x = 2; x }", "local var"),
        ("fn bad -> Nat { var x := 1; let x = 2; x = 3; x }", "local var"),
        ("axiom bad(mut x: Nat): Nat;", "only supported on fn"),
    ] {
        let e = bad(src);
        assert!(e.message.contains(msg), "{e:?}");
        assert_eq!(&src[e.span], "x");
    }
}

#[test]
fn rejects_non_lists_and_malformed_list_shapes() {
    for decl in [
        "inductive Other { Nil, Cons(x: Nat, tail: Other) }",
        "inductive List { Nil, Cons(x: Nat, tail: Nat) }",
    ] {
        let src = format!("{decl} fn bad -> Nat {{ var x := 0; for Nil |i| {{ x = i; }} x }}");
        let e = bad(&src);
        assert!(e.message.contains("`for` can't go over"), "{e:?}");
        assert_eq!(&src.as_str()[e.span], "Nil");
    }
}
