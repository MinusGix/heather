use heather_syntax_v2::{Item, Kind, Surface, format_ast, lex, parse_decl, parse_file};
use std::{fs, path::{Path, PathBuf}};

fn canonical(src: &str) -> String {
    let a = parse_file(src);
    assert!(a.errors.is_empty(), "{src} {:?}", a.errors.first());
    let printed = format_ast(&a);
    let b = parse_file(&printed);
    assert!(b.errors.is_empty(), "{printed} {:?}", b.errors.first());
    assert_eq!(printed, format_ast(&b));
    printed
}

#[test]
fn generators_and_modifiers_retain_arguments() {
    let out = canonical(r#"
        import records as r;
        laid(endian := BigEndian, codecs := [byte()]) struct H { input: [u8; 4] }
        runtime(levels := 16) fn H::sum(h: H) -> u64 decreases h.n depth 3 { 0u64 }
        generate plan(read(), "name", 4096, signed := True);
        generate snapshot();
        scale(3) def nine = 3;
        register def row = Row("a");
    "#);
    for spelling in ["import records as r;", "laid(endian = BigEndian", "runtime(levels = 16)",
                     "decreases h.n depth 3", r#"plan(read(), "name", 4096, signed = True)"#,
                     "generate snapshot();", "scale(3) def nine = 3;"] {
        assert!(out.contains(spelling), "{out}");
    }
    let a = parse_decl("generate decidable(M::ok);").unwrap();
    assert!(a.syntax.contains(&Surface::Generate(a.roots[0])));
}

#[test]
fn ownership_and_loop_forms() {
    let out = canonical(r#"
        owned fn split(move xs: List<u8>, n: Nat) -> (lo: Nat, rest: &{xs[lo..][..n]} List<u8>) {
            let mut k := 0;
            for _ in 0..n { k += 1; }
            while k < n invariant k <= n decreases n - k { k += 1; }
            (k, take(move xs))
        }
        fn update(x: &mut T) { store(&mut x, ~0xffu8); }
    "#);
    for spelling in ["move xs", "for _ in 0 .. n", "&{xs[lo..][..n]}", "k += 1;",
                     "invariant k <= n decreases n - k", "~0xffu8"] {
        assert!(out.contains(spelling), "{out}");
    }
}

#[test]
fn literals_and_projection_boundaries() {
    canonical("fn id(b': Nat) -> Nat { b' }");
    let src = r#"0..n 0x80u8.toNat() 0b101u3 1e-3 0x1.8p3 b'"' b'\x7f' b"ok""#;
    let tokens = lex(src);
    let literals: Vec<_> = tokens.iter().filter(|t| matches!(t.kind, Kind::Nat | Kind::Str))
        .map(|t| &src[t.span]).collect();
    assert_eq!(literals, ["0", "0x80u8", "0b101u3", "1e-3", "0x1.8p3", "b'\"'", r"b'\x7f'", "b\"ok\""]);
    assert_eq!(tokens[1].kind, Kind::Dot);
    assert_eq!(tokens[2].kind, Kind::Dot);
    for bad in ["0x_g", "0b102u8", "1_u8", r"b'\xg1'"] {
        assert!(parse_decl(&format!("def x = {bad};")).is_err());
    }
}

/// The tokens of a text, each with the kinds that are nothing special as they are written.
fn cut(src: &str) -> Vec<(Kind, &str)> {
    lex(src).into_iter().filter(|t| t.kind != Kind::Eof).map(|t| (t.kind, &src[t.span])).collect()
}

#[test]
fn a_token_is_the_longest_text_of_a_kind() {
    use Kind::*;
    for (src, tokens) in [
        ("1e5x", vec![(Nat, "1e5"), (Ident, "x")]),
        ("1e+x", vec![(Nat, "1"), (Ident, "e"), (Plus, "+"), (Ident, "x")]),
        ("1u8.2", vec![(Nat, "1u8"), (Dot, "."), (Nat, "2")]),
        ("1.5.2", vec![(Nat, "1.5"), (Dot, "."), (Nat, "2")]),
        // What goes on further than a number is one piece.
        ("1__2e5", vec![(Invalid, "1__2"), (Ident, "e5")]),
        ("0x1u8z", vec![(Invalid, "0x1u8z")]),
        ("0b12.5", vec![(Invalid, "0b12"), (Dot, "."), (Nat, "5")]),
        ("b'a' b'a'c b' 'c", vec![(Str, "b'a'"), (Ident, "b'a'c"), (Str, "b' '"), (Ident, "c")]),
    ] {
        assert_eq!(cut(src), tokens, "{src}");
    }
}

#[test]
fn a_line_reads_the_same_whatever_is_before_it() {
    use Kind::*;
    let next = vec![(RBrace, "}"), (Str, "\"a\"")];
    for line in ["", "}", "\"", "\"a\\", "'", "b\"a", "f\"", "f\"{", "f\"{ x // }", "f\"{ \"", "f\"{ {", "f\"{f\"{x} ", "f\"{f\"{} // "] {
        for end in ["\n", "\r", "\r\n"] {
            let (alone, both) = (cut(line), format!("{line}{end}}} \"a\""));
            assert_eq!(cut(&both), [alone, next.clone()].concat(), "{both:?}");
        }
    }
}

#[test]
fn patterns_and_rest_updates() {
    let out = canonical("
        record Child extends Base, Limit(n) as bound { k: Nat }
        fn head(x: T) -> T {
            let { fst, snd := (a, b), .. } <- pair;
            match x {
                [Child { x, y := Some(v), .. }, ..tail] => v with { x = a, .. := by solve() },
                C(.., y := v) => v,
                [] => [a, b, ..tail]
            }
        }
    ");
    for spelling in ["extends Base, Limit(n) as bound", "{ fst, snd := (a, b), .. } =>",
                     "Child { x, y := Some(v), .. }", "C(.., y := v)", ".. := by solve()"] {
        assert!(out.contains(spelling), "{out}");
    }
}

#[test]
fn proof_statements_and_equations() {
    let out = canonical("
        theorem t(by: Nat): f(by) = g(λ n => n + by, squash({ p })) {
            cases checked as left(x), right;
            suffices h: x = x by omega;
            induct up { A => p, B => q };
            all_goals { ? }
        }
        theorem u: P { ?goal }
        theorem v: P { ⟨| ⟨found |⟩⟩ }
        theorem w: f(x) = g(x) unfolding F::f { p }
    ");
    for spelling in ["cases checked as left(x), right;", "suffices h: x == x by omega;",
                     "induct up {", "all_goals {", "?goal",
                     "⟨| ⟨found |⟩⟩", "unfolding F::f"] {
        assert!(out.contains(spelling), "{out}");
    }
}

#[test]
fn methods_and_meta_code() {
    let out = canonical("
        class C<A> { spec fn size(a: A) -> Nat }
        instance C<T> { spec fn size(a: T) -> Nat { a.n } }
        meta fn make(g: Ctx) for vec.map -> Code(g |- Nat) { code { 0 } }
        meta fn count(x: T) -> Nat { let code y := x; match code y as Nat { _ => 0 } }
    ");
    for spelling in ["spec fn size(a: T) -> Nat", "for vec.map -> Code(g |- Nat)",
                     "code {", "let code y := x;", "match code y as Nat"] {
        assert!(out.contains(spelling), "{out}");
    }
}

#[test]
fn deep_control_and_bind_continuations_are_bounded() {
    canonical(&format!("fn f -> T {{ {}x{} }}", "match n { _ => ".repeat(64), " }".repeat(64)));
    canonical(&format!("fn f -> M {{ {}done }}", "let x <- step; ".repeat(98)));
    let s = format!("fn deep -> T {{ {}x{} }} axiom next: T;", "{".repeat(512), "}".repeat(512));
    let a = parse_file(&s);
    assert_eq!(a.errors[0].expected, "shallower nesting");
    assert_eq!(format_ast(&a), "axiom next: T;\n");
}

#[test]
fn malformed_extensions_roll_back() {
    for bad in ["generate plan(x, signed := );", "laid(endian := ) struct T {}",
                "runtime(levels := 2) struct T {}", "fn f -> T { x += ; }",
                "fn f -> T { v with { .. := } }", "fn f -> T { cases x as ; }",
                "fn f -> T { match x { [a, ..] => a } }"] {
        let src = format!("{bad}\naxiom next: T;");
        let a = parse_file(&src);
        assert!(!a.errors.is_empty(), "{bad}");
        assert!(a.syntax.is_empty(), "{bad}");
        // Recovery may also keep the struct following a broken prefix.
        assert!(format_ast(&a).ends_with("axiom next: T;\n"), "{bad}");
        assert!(parse_decl(bad).is_err(), "{bad}");
    }
}

#[test]
fn qualified_headers_keep_prefixes_by_occurrence() {
    let src = "struct A :: B :: C { x: Nat } struct D::C { y: Nat } struct C {}";
    let ast = parse_file(src);
    assert!(ast.errors.is_empty());
    let heather_syntax_v2::Item::Struct(h, ..) = &ast[ast.roots[0]].kind.item else { panic!() };
    assert_eq!(ast[h.name.kind], "C");
    assert_eq!(&src[h.name.span], "C");
    let Surface::Qualifier(name, prefix) = &ast.syntax[0] else { panic!() };
    assert_eq!(*name, h.name);
    assert_eq!(prefix.iter().map(|n| ast[n.kind]).collect::<Vec<_>>(), ["A", "B"]);
    let out = canonical(src);
    assert!(out.starts_with("struct A::B::C "));
    assert!(out.contains("struct D::C "));
    assert!(out.contains("struct C "));
    let alias = canonical("fn A::f(self as +: T) -> T { self }");
    assert!(alias.contains("(self as +: T)"));
    for bad in ["fn ::f() {}", "theorem A::::b: T { p }", "struct A::B:: {}"] {
        assert!(parse_decl(bad).is_err(), "{bad}");
    }
}

/// Every file of the library.
fn files() -> Vec<(PathBuf, String)> {
    let (mut dirs, mut files) = (vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib")], vec![]);
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|ext| ext == "hthr") {
                let text = fs::read_to_string(&path).unwrap();
                files.push((path, text));
            }
        }
    }
    files
}

#[test]
fn promoted_library_round_trips() {
    let files = files();
    assert!(files.len() >= 89);
    for (path, text) in files {
        eprintln!("{}", path.display());
        canonical(&text);
    }
}

#[test]
fn equality_in_while_guard() {
    let out = canonical("fn forever() { while True = True { n := n + 1 } }");
    assert!(out.contains("while True == True {"));
}

/// `exprs_of` finds the parts of a declaration by a binary search. So the order
/// that it counts on has to hold for all sugar, and for what is added later.
#[test]
fn expressions_of_a_declaration_are_together() {
    let mut rules = 0;
    for (path, text) in files() {
        let mut ast = parse_file(&text);
        let parsed = ast.exprs.len();
        ast.add_rules();
        rules += usize::from(ast.exprs.len() > parsed);
        for d in ast.decls.iter().filter(|d| !matches!(d.kind.item, Item::Import(..))) {
            let found = ast.exprs_of(d.span);
            let all = ast.exprs[..parsed].iter().filter(|x| d.span.start <= x.span.start && x.span.end <= d.span.end).count();
            assert!(found.len() == all && found.iter().all(|x| d.span.start <= x.span.start && x.span.end <= d.span.end),
                "{}: {:?}", path.display(), &text[d.span.start as usize..d.span.end as usize]);
        }
    }
    assert!(rules > 0, "no file with a `rule theorem`");
}

/// What a letter is doesn't depend on the version of Rust that Heather is built with.
#[test]
fn letters_are_those_of_unicode_17() {
    use heather_syntax_v2::{Kind, lex, unicode_17::{is_letter, is_numeral, is_white}};
    // U+0558 has no meaning in Unicode 17. In the next version it is a letter, and Rust 1.101 has that one, but not 1.97.
    let kinds = |text: &str| lex(text).iter().map(|t| (t.kind, t.span.start, t.span.end)).collect::<Vec<_>>();
    assert_eq!(kinds("a\u{558}")[..2], [(Kind::Ident, 0, 1), (Kind::Invalid, 1, 3)]);
    // The one before it is a letter in both.
    assert_eq!(kinds("a\u{556}")[0], (Kind::Ident, 0, 3));
    // Built with a Rust that has Unicode 17 too, all characters have to be the same.
    if char::UNICODE_VERSION.0 == 17 {
        for c in (0..=0x10ffff).filter_map(char::from_u32) {
            assert_eq!((is_letter(c), is_letter(c) || is_numeral(c), is_white(c)), (c.is_alphabetic(), c.is_alphanumeric(), c.is_whitespace()), "{c:?}");
        }
    }
}
