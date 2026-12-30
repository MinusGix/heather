#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, LevelExpr, wire};
use heather_syntax_v2::parse_file;

fn replay(src: &str) -> (Module, Vec<Decl>) {
    let mut ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    ast.join_recursions(src);
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d))
        .unwrap_or_else(|e| panic!("{e:?} at {:?}", &src[e.span]));
    let decls = m.reference_batch(0, &batch).unwrap();
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(wire::replay(&bytes, wire::Limits::default()).unwrap().len(), m.len());
    (m, decls)
}

fn univ_params(m: &Module, decls: &[Decl], name: &str) -> u16 {
    let env = wire::replay(&wire::encode(decls).unwrap(), wire::Limits::default()).unwrap();
    let id = m.lookup(name).unwrap_or_else(|| panic!("missing `{name}`"));
    env.decl(id).unwrap().univ_params
}

#[test]
fn type_plus_class_bounds_both_orders() {
    let (m, decls) = replay("
        class Eqv<A> { same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x }
        theorem kept({ α: Type }, x: α): x == x { Refl() }
        theorem left<A: Type + Eqv>(x: A): x == x { kept(x) }
        theorem right<A: Eqv + Type>(x: A): x == x { kept(x) }
        theorem use_op<A: Type + Eqv>(x: A): x ≈ x { A.refl(x) }
        theorem use_op_rev<A: Eqv + Type>(x: A): x ≈ x { A.refl(x) }
        theorem poly<A: Eqv>(x: A): x ≈ x { A.refl(x) }
        fn f_left<A: Type + Eqv>(x: A) -> A { x }
        fn f_right<A: Eqv + Type>(x: A) -> A { x }
    ");
    assert_eq!(univ_params(&m, &decls, "left"), 0);
    assert_eq!(univ_params(&m, &decls, "right"), 0);
    assert_eq!(univ_params(&m, &decls, "use_op"), 0);
    assert_eq!(univ_params(&m, &decls, "use_op_rev"), 0);
    assert_eq!(univ_params(&m, &decls, "poly"), 1);
    assert_eq!(univ_params(&m, &decls, "f_left"), 0);
    assert_eq!(univ_params(&m, &decls, "f_right"), 0);

    // `<A: Type + MissingClass>` must not misreport `Type` as an unknown class.
    let mut m = Module::default();
    let err = m.extend(&parse_file("theorem bad<A: Type + MissingClass>(x: A): x == x { Refl() }")).unwrap_err();
    assert!(!err.message.contains("`Type`"), "unexpected error: {err:?}");
    assert!(err.message.contains("MissingClass") || err.message.contains("unknown"), "unexpected error: {err:?}");

    // `<A: Type + Type>` is not a valid class bound list.
    let err = m.extend(&parse_file("theorem bad2<A: Type + Type>(x: A): x == x { Refl() }")).unwrap_err();
    assert!(!err.message.is_empty());
}

#[test]
fn polymorphic_theorem_rw_and_match_inside_proof() {
    let (m, decls) = replay("
        axiom f<A>(x: A): A;
        axiom g<A>(x: A): Nat;

        theorem symm_rw<A>(x, y: A, p: x == y): y == x { by rw(p) }

        theorem repeated_call_rw<A>(x: A, s: f(x) == x, h: g(x) == 0): g(f(x)) == 0 {
            rw(s);
            h
        }

        struct Holds<A> { val: A, count: Nat, right: count == g(val) }
        namespace Holds<A> {
            fn inner(h: Holds<A>) -> A { h.val }
            theorem count_inner(h: Holds<A>): h.count == g(h.inner()) { h.right }
            theorem two(m, n: Holds<A>, same: m.inner() == n.inner()): m.count == n.count {
                have h: m.count == n.count := by rw(m.count_inner(), n.count_inner(), same);
                h
            }
        }

        struct Wrap<F> { raw: F }
        inductive Choice<F> { Left(raw: F), Right(raw: F) }
        axiom choose<F>(w: Wrap<F>): Choice<F>;
        fn tag<F>(c: Choice<F>) -> Nat {
            match c {
                Left(_) => 0,
                Right(_) => 0,
            }
        }
        theorem match_poly<F>(x: F): tag(choose(Wrap { raw: x })) == 0 {
            match choose(Wrap { raw: x }) {
                Left(_) => Refl(),
                Right(_) => Refl(),
            }
        }
    ");
    assert_eq!(univ_params(&m, &decls, "symm_rw"), 1);
    assert_eq!(univ_params(&m, &decls, "repeated_call_rw"), 1);
    assert_eq!(univ_params(&m, &decls, "Holds::two"), 1);
    assert_eq!(univ_params(&m, &decls, "match_poly"), 1);
}

#[test]
fn polymorphic_theorem_proof_cannot_narrow_statement_universe() {
    let prelude = "
        class Eqv<A> { same as ≈: A -> A -> Sort, refl: ∀ x: A, x ≈ x }
        axiom small(T: Sort, x: T): x == x;
        theorem kept({ α: Type }, x: α): x == x { Refl() }
        fn small_id({ α: Type }, x: α) -> α { x }
    ";
    for bad in [
        "theorem bad_implicit<A>(x: A): x == x { kept(x) }",
        "theorem bad_explicit<A>(x: A): x == x { small(A, x) }",
        "theorem bad_bounded<A: Eqv>(x: A): x == x { kept(x) }",
    ] {
        let mut m = Module::default();
        m.extend(&parse_file(prelude)).unwrap();
        let err = m.extend(&parse_file(bad)).unwrap_err();
        assert_eq!(err.message, "universe mismatch", "{bad}: {err:?}");
    }

    // Explicit `Type`, `Type + Eqv`, statement-constrained universes, and functions still work.
    let (m, decls) = replay(&format!("{prelude}
        theorem ok_explicit<A: Type>(x: A): x == x {{ kept(x) }}
        theorem ok_bounded<A: Type + Eqv>(x: A): x == x {{ kept(x) }}
        theorem ok_stmt_constrained<A>(x: A): small_id(x) == x {{ kept(x) }}
        fn ok_fn<A>(x: A) -> x == x {{ kept(x) }}
    "));
    assert_eq!(univ_params(&m, &decls, "ok_explicit"), 0);
    assert_eq!(univ_params(&m, &decls, "ok_bounded"), 0);
    assert_eq!(univ_params(&m, &decls, "ok_stmt_constrained"), 0);
    assert_eq!(univ_params(&m, &decls, "ok_fn"), 0);
}

#[test]
fn unannotated_inductive_and_coinductive_infer_higher_sort() {
    let (_m, decls) = replay("
        inductive BoxType { Pack(T: Type, val: T) }
        inductive Branch { Leaf, Node(f: Type -> Branch) }
        coinductive StreamType { head: Type, tail: StreamType }
        mutual {
            inductive Even { WrapOdd(o: Odd) }
            inductive Odd { Hold(T: Type), WrapEven(e: Even) }
        }
        inductive PolyAndType<A> { Mk(T: Type, x: A) }
    ");

    let one = LevelExpr::constant(1);
    let Decl::IndBlock(box_type) = &decls[0] else { panic!("expected IndBlock") };
    assert_eq!(box_type.members[0].sort, one);

    let Decl::IndBlock(branch) = &decls[1] else { panic!("expected IndBlock") };
    assert_eq!(branch.members[0].sort, one);

    let Decl::CoInd(stream_type) = &decls[2] else { panic!("expected CoInd") };
    assert_eq!(stream_type.sort, one);

    let Decl::IndBlock(mutual) = &decls[3] else { panic!("expected mutual IndBlock") };
    assert_eq!(mutual.members[0].sort, one);
    assert_eq!(mutual.members[1].sort, one);

    let Decl::IndBlock(poly) = &decls[4] else { panic!("expected IndBlock") };
    assert_eq!(poly.univ_params, 1);
    assert_eq!(poly.members[0].sort, LevelExpr::param(0).max(&one));

    // Explicit `: Sort` annotations are still respected and rejected by K1.
    let mut m = Module::default();
    let err = m.extend(&parse_file("inductive ExplicitSmall: Sort { Pack(T: Type) }")).unwrap_err();
    assert_eq!(err.message, "K1 rejected block");
    let err = m.extend(&parse_file("coinductive ExplicitSmallCo: Sort { head: Type }")).unwrap_err();
    assert_eq!(err.message, "K1 rejected coinductive");
}

#[test]
fn decreases_polymorphic_theorem_freezes_statement_universes() {
    let prelude = "
        axiom f<A>(x: A): A;
        axiom step<A>(x: A): f(x) == x;
        axiom small(T: Sort, x: T): x == x;
        theorem kept({ α: Type }, x: α): x == x { Refl() }
    ";
    let (m, decls) = replay(&format!("{prelude}
        theorem count_rw<A>(n: Nat, x: A): f(x) == x decreases n {{
            match n {{
                0 => by rw(step(x)),
                Succ(k) => count_rw(k, x),
            }}
        }}
        theorem small_ok<A: Type>(n: Nat, x: A): x == x decreases n {{
            match n {{
                0 => kept(x),
                Succ(k) => small_ok(k, x),
            }}
        }}
        theorem even_rw<A>(n: Nat, x: A): f(x) == x decreases n {{
            match n {{
                0 => by rw(step(x)),
                Succ(k) => odd_rw(k, x),
            }}
        }}
        theorem odd_rw<A>(n: Nat, x: A): f(x) == x decreases n {{
            match n {{
                0 => by rw(step(x)),
                Succ(k) => even_rw(k, x),
            }}
        }}
    "));
    assert_eq!(univ_params(&m, &decls, "count_rw"), 1);
    assert_eq!(univ_params(&m, &decls, "small_ok"), 0);
    assert_eq!(univ_params(&m, &decls, "even_rw"), 1);
    assert_eq!(univ_params(&m, &decls, "odd_rw"), 1);

    for bad in [
        "theorem bad_dec<A>(n: Nat, x: A): x == x decreases n {
            match n { 0 => small(A, x), Succ(k) => bad_dec(k, x) }
        }",
        "theorem bad_dec_implicit<A>(n: Nat, x: A): x == x decreases n {
            match n { 0 => kept(x), Succ(k) => bad_dec_implicit(k, x) }
        }",
        "theorem bad_even<A>(n: Nat, x: A): x == x decreases n {
            match n { 0 => small(A, x), Succ(k) => bad_odd(k, x) }
        }
        theorem bad_odd<A>(n: Nat, x: A): x == x decreases n {
            match n { 0 => Refl(), Succ(k) => bad_even(k, x) }
        }",
    ] {
        let mut m = Module::default();
        m.extend(&parse_file(prelude)).unwrap();
        let mut ast = parse_file(bad);
        ast.join_recursions(bad);
        let err = m.extend(&ast).unwrap_err();
        assert_eq!(err.message, "universe mismatch", "{bad}: {err:?}");
    }
}

#[test]
fn polymorphic_bar_calls_share_first_proofs() {
    let (_m, _decls) = replay("
        axiom at<A>(x: A, h: ∥A == A∥): Nat;
        axiom f(n: Nat): Nat;
        theorem poly_bar_rw(p, q: ∥Nat == Nat∥, h: f(at(0, p)) == 1): f(at(0, q)) == 1 {
            by rw(h)
        }
    ");
}

#[test]
fn polymorphic_recursive_call_with_compound_type() {
    let (m, decls) = replay("
        struct Box2<A, B> { fst: A, snd: B }
        fn doubled<A>(n: Nat, a: A) -> Nat decreases n {
            match n {
                0 => 0,
                Succ(k) => doubled(k, Box2 { fst: a, snd: a }),
            }
        }
    ");
    assert_eq!(univ_params(&m, &decls, "doubled"), 1);
}

#[test]
fn statement_open_universe_is_refused_in_theorems() {
    let prelude = "fn discard<A>(x: Nat) -> Nat { x }";
    for bad in [
        "theorem bad_param(h: discard<Sort(_)>(0) == 0): 0 == 0 { Refl() }",
        "theorem bad_claim: discard<Sort(_)>(0) == 0 { Refl() }",
    ] {
        let mut m = Module::default();
        let err = m.extend(&parse_file(&format!("{prelude}\n{bad}"))).unwrap_err();
        assert_eq!(err.message, "unsolved universe", "{bad}: {err:?}");
    }

    // A proof-only open universe (not in the statement) is still settled.
    let (_m, _decls) = replay(&format!("{prelude}
        theorem ok: 0 == 0 {{
            have ignored: Nat := discard<Sort(_)>(0);
            Refl()
        }}
    "));
}

#[test]
fn by_rw_inside_generic_fn_links_universes() {
    let (_m, _decls) = replay("
        axiom g<A>(x: A): Nat;
        struct Boxed<A> { val: A, count: Nat, right: count == g(val) }
        fn same_count<A>(m, n: Boxed<A>, same: m.val == n.val) -> m.count == n.count {
            have h: m.count == n.count := by rw(m.right, n.right, same);
            h
        }
    ");
}


