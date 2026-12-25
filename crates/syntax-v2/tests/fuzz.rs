use heather_syntax_v2::*;

// Validate every span before erasing locations for structural comparisons.
fn checked<'a>(src: &str, mut a: Ast<'a>) -> Ast<'a> {
    fn node<'a, T>(src: &str, n: &'a mut Node<T>) -> &'a mut T {
        assert!(!src[n.span].is_empty());
        n.span = Span { start: 0, end: 0 };
        &mut n.kind
    }
    let name = |n: &mut Name| {
        assert_eq!(&src[n.span], a.symbols[n.kind.0 as usize]);
        node(src, n);
    };
    let params = |ps: &mut Vec<Node<Param>>| for p in ps { name(&mut node(src, p).name); };
    let fields = |fs: &mut Vec<Node<Field>>| for f in fs { name(&mut node(src, f).name); };
    for t in &a.tokens {
        let text = &src[t.span];
        if t.kind == Kind::Ident { assert!(!text.contains('\0')); }
    }
    assert!(a.symbols.iter().all(|s| s.starts_with('"') || !s.contains('\0')));
    for e in &a.errors { let _ = &src[e.span]; }
    for d in &mut a.decls {
        let h = match &mut node(src, d).item {
            Item::LinkedDesignation(n, path) | Item::Register(n, path) => {
                name(n); path.iter_mut().for_each(name); continue;
            }
            Item::Import(path) => { path.iter_mut().for_each(name); continue; }
            Item::Namespace(n, _) => { name(n); continue; }
            Item::Mutual(_) => continue,
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, _) => h,
            Item::Inductive(h, _, cs) => {
                for c in cs {
                    let c = node(src, c);
                    name(&mut c.name); params(&mut c.params);
                }
                h
            }
            Item::Struct(h, _, fs) | Item::Coinductive(h, _, fs) => { fields(fs); h }
        };
        name(&mut h.name); params(&mut h.params);
        h.universes.iter_mut().for_each(name);
    }
    // The names in `λ x y => x < y` aren't written where it is `(<)`.
    let signs: Vec<_> = a.syntax.iter().filter_map(|s| if let Surface::Sign(id) = s { Some(a[*id].span) } else { None }).collect();
    for e in &mut a.exprs {
        use Expr::*;
        // Nor are the two proofs of a test that has none.
        let made = |p: &[Name]| { let word = a.symbols[p[0].kind.0 as usize]; [COMPUTES, "Refl", "decide"].contains(&word) && word != &src[e.span] };
        let hidden = matches!(&e.kind, Path(p) if made(p));
        if hidden || signs.contains(&e.span) { *node(src, e) = Hole(None); continue }
        match node(src, e) {
            Path(path) => path.iter_mut().for_each(name),
            Hole(Some(n)) | Project(_, n) | If { capture: Some(n), .. } => name(n),
            Lambda(ps, _) => params(ps),
            Generic(_, args, _) | Call(_, args) => for arg in args {
                if let Some(n) = &mut node(src, arg).name { name(n); }
            },
            Corec { target, fields: fs, .. } => { target.iter_mut().for_each(name); fields(fs); }
            Match(_, names, _, arms) => {
                names.iter_mut().for_each(name);
                for arm in arms { node(src, arm); }
            }
            _ => {}
        }
    }
    for s in &mut a.stmts {
        match node(src, s) {
            Stmt::Bind { name: n, .. } | Stmt::For { capture: n, .. } => name(n),
            _ => {}
        }
    }
    for p in &mut a.patterns {
        if let Pattern::Path(path, _) = node(src, p) { path.iter_mut().for_each(name); }
    }
    a
}

fn round_trip(src: &str, a: Ast<'_>) {
    assert!(a.errors.is_empty(), "{src} {:?}", a.errors);
    let printed = format_ast(&a);
    let b = parse_file(&printed);
    assert!(b.errors.is_empty(), "{printed} {:?}", b.errors);
    assert_eq!(printed, format_ast(&b));
    let (a, b) = (checked(src, a), checked(&printed, b));
    assert_eq!(a.roots, b.roots);
    assert_eq!(a.symbols, b.symbols);
    assert_eq!(a.decls, b.decls);
    assert_eq!(a.exprs, b.exprs);
    assert_eq!(a.stmts, b.stmts);
    assert_eq!(a.patterns, b.patterns);
}

#[test]
fn grammar() {
    let a = parse_file("fn id() → T { // comment\n (x,) }");
    assert_eq!(format_ast(&a), "fn id() -> T {\n    (x,)\n}\n");
    for src in [include_str!("module.htr"), r#"
        namespace Foo { namespace Bar {
            fn id<A, B: Sort>({x, y: A}, a, b: B) -> List<Option<A>> { f<A>(x) }
            theorem t(x: Nat): x = x { have h: x = x := Refl(); let y := x; by simp(h) }
        } }
        // optional headers, separators and trailing commas
        pub inst axiom a(): Sort;
        inst theorem b: P = p;
        inst fn f.[u,v,](x: T,) → U {
            if x {} else { return; };
            match x as |y: T| P(y) {
                (A(), B::C(0, _), (z,)) => @m::f.[u,v,](a = ?n, ()).field?.0,
                _ => (x,),
            }
        }
        struct Pair(A: Sort) { x: A, y: A }
        fn with(generalizing: Nat) -> Nat {
            match generalizing generalizing (a, b) { Succ(Succ(k)) with (ih) => k, _ => 0 }
        }
        pub coinductive C: Sort { a: T; b: U }
        pub mutual { inductive T { a() b(x: T): T } }
        fn w<A, B: Show>(x: A, out: impl Write, ys: List<impl Show + Order>, d: impl Files<impl Read>) -> Unit { x }
        theorem w(f: impl Order → T): f = f { p }
        test f(1, 2) = 3;
        test (a, b) = c ∧ d < e;
        test (x, y: Nat, h: x < y): x = y { by simp(h) }
        test <A: Show>(x: impl Show): x = x;
        test { let y := x; f(y) = 2 }
        test x = y { p }
        axiom p: !a ∨ b ∧ -c*d/e%f+g-h == i ≠ j ≤ k ≥ l < m > n ↔ x → y -> z;
        axiom q: (x || y && z, x != y, x <= y, x >= y, |x: T| |y: T| x, a-(b-c));
    "#] { round_trip(src, parse_file(src)); }
    let deep = format!("axiom x: {}a{};", "f(".repeat(20_000), ")".repeat(20_000));
    round_trip(&deep, parse_file(&deep));
}

fn stress(src: &str) {
    let a = parse_file(src);
    assert!(a.errors.len() + a.roots.len() < a.tokens.len());
    match parse_decl(src) {
        Ok(one) => { checked(src, one); assert_eq!(a.roots.len(), 1); }
        Err(e) => { let _ = &src[e.span]; assert!(!a.errors.is_empty() || a.roots.len() != 1); }
    }
    if a.errors.is_empty() { round_trip(src, a); } else { checked(src, a); }
    // End any comment/string and force synchronization before a known root.
    let src = format!("{src}\n$\naxiom recovered: T;");
    let a = parse_file(&src);
    let mut last = *a.roots.last().unwrap();
    while let Item::Namespace(_, members) = &a[last].kind.item {
        last = *members.last().unwrap();
    }
    assert_eq!(&src.as_str()[a[last].span], "axiom recovered: T;");
    checked(&src, a);
}

#[test]
fn deterministic() {
    let mut seed = 0xace5_1257u32;
    let mut pick = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed as usize % n
    };
    let atoms = ["f<Option<Nat>>(x)", "by omega", "by rw(x)", "α", "?x", "_", "a::b", "123", "\"a\0b\"", "@f.[u](x)", "Sort(0)"];
    let junk = ['<', '>', ':', ',', '(', '}', '[', '|', '=', '"', '\0', '/', 'λ', '🦀', '\n'];
    for i in 0..2000 {
        let mut e = atoms[pick(atoms.len())].to_string();
        for _ in 0..pick(8) {
            let x = atoms[pick(atoms.len())];
            e = match pick(6) {
                0 => format!("({e},)"),
                1 => format!("g({e}, z = {x})?"),
                2 => format!("match {x} {{ _ => {e}, }}"),
                3 => format!("if {x} {{ {e} }} else {{ {x} }}"),
                4 => format!("!({e})"),
                _ => format!("{x} + {e} * {x}"),
            };
        }
        let mut src = if i % 3 == 0 {
            format!("namespace M {{ fn f{i}<A>({{a, b: A}}, x, y: Nat) -> A {{ have h: x = x := Refl(); {e} }} }}")
        } else { format!("fn f{i}(x: T) -> T {{ {e} }}") };
        assert!(parse_decl(&src).is_ok());
        stress(&src);
        let at = src.floor_char_boundary(pick(src.len()));
        stress(&src[..at]);
        src.insert(at, junk[pick(junk.len())]);
        stress(&src);
        let noise: String = (0..pick(128)).map(|_| {
            if pick(2) == 0 { junk[pick(junk.len())] }
            else { char::from_u32(pick(0x110000) as u32).unwrap_or('!') }
        }).collect();
        stress(&noise);
        let open = ["namespace N {", "a<", "by simp(", "(", "f(", "f.[", "{", "if ", "|x: ", "match x { C(", "by {"];
        stress(&format!("axiom t: {}x;", open[pick(open.len())].repeat(1 + pick(150))));
    }
}

#[test]
fn recovery_scales() {
    use std::time::{Duration, Instant};
    // Take the best of three to tolerate scheduling noise. A quadratic
    // rescan would take ~1024x as long for 32x as many broken declarations.
    let measure = |n| {
        let src = "fn bad -> T { f(\naxiom ok: T;\n".repeat(n);
        (0..3).map(|_| {
            let start = Instant::now();
            let a = parse_file(&src);
            assert_eq!((a.errors.len(), a.roots.len()), (n, n));
            start.elapsed()
        }).min().unwrap()
    };
    let small = measure(1024);
    let large = measure(32768);
    assert!(large < small * 128 + Duration::from_millis(50), "{small:?} -> {large:?}");
}

#[test]
fn adversarial_angles() {
    for s in ["a<b>c", "a<b && c<d", "a < b > (c)", "a<b>c && f<Option<Nat>>(x)",
              "List<Nat> -> Map<K, V>", "f::<A>(x)", "x < (y < z)"] {
        let src = format!("axiom t: {s};");
        round_trip(&src, parse_file(&src));
    }
    let src = format!("axiom t: {}z{};", "a < (".repeat(20_000), ")".repeat(20_000));
    round_trip(&src, parse_file(&src));
    let src = format!("axiom t: {}; axiom ok: T;", "a<".repeat(50_000));
    let ast = parse_file(&src);
    assert_eq!((ast.errors.len(),ast.roots.len()), (1,1));
}
