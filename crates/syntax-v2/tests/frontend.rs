use heather_syntax_v2::*;

fn clean(source: &str) -> Ast<'_> {
    let ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    ast
}

#[test]
fn optional_headers_and_motives() {
    let src = "inductive B { F, T } axiom x: B; fn f -> B { match x as λ (y: B) => B { F => T, T => F } }";
    let ast = clean(src);
    let Item::Fn(h, ..) = &ast[ast.roots[2]].kind.item else { panic!() };
    assert!(h.params.is_empty());
    let m = ast.exprs.iter().find_map(|e| match e.kind {
        Expr::Match(_,_,m,_) => m,
        _ => None,
    }).unwrap();
    assert_eq!(&src[ast[m].span],"λ (y: B) => B");
    assert!(!parse_file("fn f -> Nat { match x as }").errors.is_empty());
}

const MODULE: &str = include_str!("module.htr");

#[test]
fn independent_declarations() {
    let ast = clean(MODULE);
    assert_eq!(ast.roots.len(), 10);
    assert_eq!(ast.decls.len(), 12);
    for &root in &ast.roots {
        let src = &MODULE[ast[root].span];
        let one = parse_decl(src).unwrap();
        assert_eq!(one.roots.len(), 1);
        assert_eq!(&src[one[one.roots[0]].span], src);
    }
    let list = &ast[ast.roots[1]].kind;
    let Item::Inductive(h, Some(_), cs) = &list.item else { panic!() };
    assert_eq!(ast[h.name.kind], "List");
    assert_eq!(h.params[0].kind.mode, Mode::Implicit);
    assert_eq!(cs[1].kind.params.len(), 2);
    let Item::Mutual(members) = &ast[ast.roots[3]].kind.item else { panic!() };
    assert_eq!(members.len(), 2);
    assert!(ast.exprs.iter().any(|e| matches!(e.kind, Expr::Corec { .. })));
    assert!(ast.exprs.iter().any(|e| matches!(e.kind, Expr::Try(_))));
    assert!(ast.stmts.iter().any(|s| matches!(s.kind, Stmt::While(..))));
    assert!(ast.stmts.iter().any(|s| matches!(s.kind, Stmt::For { .. })));
    assert!(parse_decl(MODULE).is_err());
    assert!(parse_decl("").is_err());
}

#[test]
fn spans_and_interning() {
    let a = clean(MODULE);
    let check = |s: Span| {
        assert!(s.start < s.end);
        assert!(!MODULE[s].trim().is_empty());
    };
    for t in &a.tokens[..a.tokens.len()-1] { check(t.span); }
    for e in &a.exprs {
        check(e.span);
        match &e.kind {
            Expr::Call(_, args) => args.iter().for_each(|a| check(a.span)),
            Expr::Match(_, _, _, arms) => arms.iter().for_each(|a| check(a.span)),
            Expr::Corec { fields, .. } => fields.iter().for_each(|f| check(f.span)),
            Expr::Path(path) => for n in path { assert_eq!(a[n.kind], &MODULE[n.span]); },
            _ => {}
        }
    }
    for d in &a.decls {
        check(d.span);
        let h = match &d.kind.item {
            Item::Inductive(h, _, cs) => {
                for c in cs { check(c.span); }
                h
            }
            Item::Struct(h, _, fs) | Item::Coinductive(h, _, fs) => {
                for f in fs { check(f.span); }
                h
            }
            Item::Fn(h, ..) | Item::Axiom(h, ..) | Item::Theorem(h, ..) => h,
            _ => continue,
        };
        check(h.name.span);
        for p in &h.params { check(p.span); }
    }
    for s in &a.stmts { check(s.span); }
    for p in &a.patterns { check(p.span); }
    assert!(a.symbols.iter().all(|s| !s.contains('\0')));
    assert_eq!(a.symbols.iter().filter(|&&s| s == "Nat").count(), 1);
    assert!(parse_decl("axiom bad\0name(): T;").is_err());
}

#[test]
fn recovery_keeps_the_next_keyword() {
    for broken in [
        "fn bad(x: T) -> U { let y = f(x);",
        "theorem bad(): P { f(g(,) }",
        "axiom bad(): \"unterminated\n",
        "inductive Bad() { c(x: T)",
        "mutual { inductive Bad() {}",
        "fn", "pub", "☃", "axiom a(): A", "axiom x(): T; import late;",
    ] {
        let src = format!("{broken} fn ok() -> T {{ x }} axiom last(): U;");
        let a = parse_file(&src);
        assert_eq!(a.errors.len(), 1, "{src} {:?}", a.errors);
        let last = &a.roots[a.roots.len()-2..];
        assert_eq!(&src.as_str()[a[last[0]].span], "fn ok() -> T { x }");
        assert_eq!(&src.as_str()[a[last[1]].span], "axiom last(): U;");
        assert_eq!(a.roots.len(), a.decls.len());
        assert!(a.stmts.is_empty());
        assert_eq!(a.exprs.len(), 4 + usize::from(broken.contains("late")));
    }
}

fn ty(ast: &Ast<'_>) -> ExprId {
    let Item::Axiom(_, e) = ast[ast.roots[0]].kind.item else { panic!() };
    e
}

#[test]
fn precedence() {
    use Binary::*;
    let a = clean("axiom p(): -x*y+z == t ∧ a || b ↔ c → d -> e;");
    let mut e = ty(&a);
    for op in [Arrow, Iff, Or, Conj, Eq, Add, Mul] {
        let Expr::Binary(actual, left, right) = a[e].kind else { panic!() };
        assert_eq!(actual, op);
        if op == Arrow { assert!(matches!(a[right].kind, Expr::Binary(Arrow, ..))); }
        e = left;
    }
    assert!(matches!(a[e].kind, Expr::Unary(Unary::Neg, _)));
}

#[test]
fn explicit_calls_and_comparisons() {
    let kinds = |s| lex(s).into_iter().map(|t| t.kind).collect::<Vec<_>>();
    assert_eq!(kinds(">>"), vec![Kind::Gt, Kind::Gt, Kind::Eof]);
    assert_eq!(kinds("a<b>>?x"), kinds("a < b > > ? x"));
    for s in [
        "axiom x(): @f.[u,v](a<b,c>d,g(x)==h(y),T=Vec(A),?n)?.field;",
        "axiom x(): @ f . [u, v] (a < b, c > d, g (x) == h(y), T = Vec(A), ? n) ? .field;",
    ] {
        let a = clean(s);
        let Expr::Project(t, _) = a[ty(&a)].kind else { panic!() };
        let Expr::Try(call) = a[t].kind else { panic!() };
        let Expr::Call(f, args) = &a[call].kind else { panic!() };
        assert!(matches!(a[*f].kind, Expr::Universes(..)));
        for (arg, op) in args.iter().zip([Binary::Lt, Binary::Gt, Binary::Eq]) {
            assert!(matches!(a[arg.kind.value].kind, Expr::Binary(o, ..) if o == op));
        }
        assert_eq!(a[args[3].kind.name.unwrap().kind], "T");
        assert!(matches!(a[args[4].kind.value].kind, Expr::Hole(Some(_))));
    }
    // A named argument begins with one name. After anything else, `=` is an equation.
    let a = clean("axiom t: f(x.y = z);");
    let Expr::Call(_, args) = &a[ty(&a)].kind else { panic!() };
    assert!(matches!(a[args[0].kind.value].kind, Expr::Binary(Binary::Eq, ..)));
    let a = clean("fn t -> T { f(x.y = z) }");
    assert!(a.exprs.iter().any(|x| matches!(x.kind, Expr::Binary(Binary::Eq, ..))));
    // After another operator it can't name one, so it is an equation there too.
    for s in ["(p -> x = y)", "g(x) && (x = y -> x = y)", "(p && x = y)", "f(x + 1 = y)", "f((x = y))",
        "have h: x = y -> y = x := p; h", "let h: x = x && x = y := p; h"] {
        let source = format!("fn t -> T {{ {s} }}");
        let a = clean(&source);
        assert!(a.exprs.iter().any(|x| matches!(x.kind, Expr::Binary(Binary::Eq, ..))), "{s}");
    }
    for bad in ["Vec<>", "f.[]", "f(x = )", "x >>", "(x, ,)"] {
        assert!(parse_decl(&format!("axiom a(): {bad};")).is_err(), "{bad}");
    }
}

#[test]
fn deep_linear_node_counts() {
    for n in [1_000, 20_000] {
        let src = format!("fn f() -> {}T{} {{ {}x{} }}",
            "List(".repeat(n), ")".repeat(n), "(".repeat(n), ")".repeat(n));
        let a = clean(&src);
        assert_eq!(a.exprs.len(), 3*n + 3);
        let arrows = format!("axiom t(): {}x;", "T -> ".repeat(n));
        assert_eq!(clean(&arrows).exprs.len(), 2*n + 1);
    }
}

#[test]
fn excessive_control_nesting_recovers() {
    let src = format!("axiom bad(): {} x; axiom good(): T;", "if ".repeat(10000));
    let a = parse_file(&src);
    assert_eq!(a.errors.len(), 1);
    assert_eq!(a.roots.len(), 1);
}

#[test]
fn throughput() {
    use std::time::Instant;
    let src = "fn f(x: Nat) -> List(Nat) { f(a < b, c > d, g(x) == h(y)) }\n".repeat(10000);
    let start = Instant::now();
    let a = clean(&src);
    let secs = start.elapsed().as_secs_f64();
    assert_eq!(a.roots.len(), 10000);
    eprintln!("{} bytes in {:.3} s ({:.2} MB/s)", src.len(), secs, src.len() as f64 / secs / 1e6);
}

#[test]
fn every_truncation_keeps_a_following_function() {
    // Exercise partial tokens, unfinished strings and incomplete subtrees
    // at every UTF-8 boundary, including the middle of a mutual group.
    for (i, _) in MODULE.char_indices() {
        let src = format!("{}\npriv fn after() -> T {{ x }}", &MODULE[..i]);
        let a = parse_file(&src);
        let last = &a[*a.roots.last().unwrap()];
        assert!(matches!(&src.as_str()[last.span], "priv fn after() -> T { x }" | "fn after() -> T { x }"),
            "truncation at {i}: got {:?}", &src.as_str()[last.span]);
        for e in &a.errors {
            assert!(src.get(e.span.start as usize..e.span.end as usize).is_some());
        }
    }
}

#[test]
fn tokens_ignore_comments_and_retain_literal_spelling() {
    let src = "// fn bad(\raxiom α'(): (\"a\\\"b\", 123, ? x, _, (a,), (b), ());";
    let a = clean(src);
    let Expr::Tuple(es) = &a[ty(&a)].kind else { panic!() };
    let Expr::Str(s) = a[es[0]].kind else { panic!() };
    assert_eq!(a[s], r#""a\"b""#);
    assert!(matches!(a[es[1]].kind, Expr::Nat(_)));
    assert!(matches!(a[es[2]].kind, Expr::Hole(Some(_))));
    assert!(matches!(a[es[3]].kind, Expr::Hole(None)));
    assert!(matches!(&a[es[4]].kind, Expr::Tuple(xs) if xs.len() == 1));
    assert!(matches!(a[es[5]].kind, Expr::Group(_)));
    assert!(matches!(&a[es[6]].kind, Expr::Tuple(xs) if xs.is_empty()));
}

// Include every argument and grouping node so a changed parse cannot
// pass just because its formatted text looks similar.
fn shape(a: &Ast<'_>, id: ExprId) -> String {
    let sub = |e| shape(a, e);
    match &a[id].kind {
        Expr::Path(path) if path.len() == 1 => a[path[0].kind].to_owned(),
        Expr::Binary(op, l, r) => format!("{op:?}({}, {})", sub(*l), sub(*r)),
        Expr::Unary(op, e) => format!("{op:?}({})", sub(*e)),
        Expr::Group(e) => format!("Group({})", sub(*e)),
        Expr::Call(f, args) | Expr::Generic(f, args, _) => {
            let kind = match a[id].kind {
                Expr::Generic(_, _, true) => "Scoped",
                Expr::Generic(..) => "Generic",
                _ => "Call",
            };
            let values = args.iter().map(|arg| {
                assert!(arg.kind.name.is_none());
                sub(arg.kind.value)
            }).collect::<Vec<_>>();
            format!("{kind}({} [{}])", sub(*f), values.join(", "))
        }
        other => panic!("unexpected expression {other:?}"),
    }
}

#[test]
fn angle_argument_boundaries() {
    for (expr, expected) in [
        ("f(a<b, c>(d))", "Call(f [Call(Generic(a [b, c]) [d])])"),
        ("f(a < b, c > (d))", "Call(f [Lt(a, b), Gt(c, Group(d))])"),
        ("f(a::<b, c>(d))", "Call(f [Call(Scoped(a [b, c]) [d])])"),
        ("a<b, c>(d)", "Call(Generic(a [b, c]) [d])"),
        ("a<b>(c)", "Call(Generic(a [b]) [c])"),
        ("List<Option<Nat>>", "Generic(List [Generic(Option [Nat])])"),
        ("f(a<Map<K, V>>(d))", "Call(f [Call(Generic(a [Generic(Map [K, V])]) [d])])"),
        ("f(a<b(c, d)>(e))", "Call(f [Call(Generic(a [Call(b [c, d])]) [e])])"),
        ("a<b>-c", "Gt(Lt(a, b), Neg(c))"),
        ("a<b>!c", "Gt(Lt(a, b), Not(c))"),
        ("a < b && c > d", "And(Lt(a, b), Gt(c, d))"),
        ("a<b", "Lt(a, b)"),
    ] {
        let src = format!("axiom p: {expr};");
        let a = clean(&src);
        assert_eq!(shape(&a, ty(&a)), expected, "{expr}");
    }
    let a = parse_file("axiom bad: a<; axiom ok: Nat;");
    assert_eq!((a.errors.len(), a.roots.len()), (1, 1));
    assert_eq!(shape(&a, ty(&a)), "Nat");
}

#[test]
fn namespace_recovery_balances_failed_item() {
    for broken in [
        "fn broken -> Nat { ; }",
        "fn broken -> Nat { if x { ; } else { y } }",
        "fn broken( { { ; } }",
        "fn broken -> Nat { ; axiom hidden: Nat; }",
    ] {
        let src = format!("namespace N {{ {broken} axiom x: Nat; }} axiom outside: Nat;");
        let a = parse_file(&src);
        assert_eq!(a.errors.len(), 1, "{broken}");
        let &[ns, outer] = a.roots.as_slice() else { panic!("{broken}") };
        let Item::Namespace(name, members) = &a[ns].kind.item else { panic!() };
        assert_eq!(a[name.kind], "N");
        let &[inner] = members.as_slice() else { panic!("{broken}") };
        assert_eq!(&src.as_str()[a[inner].span], "axiom x: Nat;");
        assert_eq!(&src.as_str()[a[outer].span], "axiom outside: Nat;");
    }
    let src = "namespace N { fn broken -> Nat { ; axiom x: Nat;";
    let a = parse_file(src);
    let &[ns] = a.roots.as_slice() else { panic!() };
    let Item::Namespace(_, members) = &a[ns].kind.item else { panic!() };
    let &[inner] = members.as_slice() else { panic!() };
    assert_eq!(&src[a[inner].span], "axiom x: Nat;");
}

#[test]
fn theorem_equality_and_removed_legacy_proofs() {
    for rhs in [
        "x",
        "Frame { x: v }",
        "Wrap<A> { inner: Frame { x: v } }",
        "f(Frame { x: Frame { x: v } })",
        "[T; n]",
        "⟨[T; n], x⟩",
        "match x { Zero => 0, Succ(n) => Succ(n) }",
        "if x { x } else { x }",
        "corec Stream x { head => x }",
        "{ let y := x; y }",
    ] {
        let src = format!("theorem t(x: Nat): x = {rhs} {{ Refl() }}");
        let a = clean(&src);
        let Item::Theorem(_, goal, proof) = a[a.roots[0]].kind.item else { panic!() };
        let Expr::Binary(Binary::Eq, l, r) = a[goal].kind else { panic!("{src}") };
        assert_eq!(shape(&a, l), "x");
        assert_eq!(&src.as_str()[a[r].span], rhs);
        let Expr::Block(ref stmts, Some(call)) = a[proof].kind else { panic!("{src}") };
        assert!(stmts.is_empty());
        assert_eq!(shape(&a, call), "Call(Refl [])");
        // Legacy `= proof;` and `:= proof;` are refused with a clear hint.
        for bad in [
            format!("theorem t(x: Nat): x = {rhs} = Refl();"),
            format!("theorem t(x: Nat): x = {rhs} := Refl();"),
            format!("theorem t(x: Nat): P = {rhs};"),
        ] {
            let err = parse_decl(&bad).unwrap_err();
            assert!(err.expected.contains("{ proof }"), "{bad}: {err:?}");
        }
    }
    // Legacy `|x| body` pipe lambdas and `fn ... = body;` are refused with clear errors.
    for bad in [
        "fn f → Nat → Nat { |x| x }",
        "fn f → Nat → Nat { |x: Nat| x }",
        "fn f → Nat → Nat → Nat { |x: Nat, y: Nat| x + y }",
    ] {
        let err = parse_decl(bad).unwrap_err();
        assert!(err.expected.contains("λ x => body"), "{bad}: {err:?}");
    }
    assert!(parse_decl("fn f() -> Nat = 0;").is_err());
}
