use heather_elab_v2::{elaborate, Module};
use heather_k1::{Node::*, Kind};

fn good(src: &str) -> Module {
    elaborate(src).unwrap_or_else(|e| panic!("{} at {:?} ({:?})",&src[e.span.start as usize..e.span.end as usize], e.span,e.message))
}

#[test]
fn data() {
    let m = good(include_str!("data.hthr"));
    assert!(matches!(m.env().decl(m.lookup("appendNil").unwrap()).unwrap().kind,Kind::Opaque));
}

#[test]
fn polymorphism() {
    good(r#"
        fn id.[u](implicit A: Sort(u), x: A) -> A { x }
        fn Record() -> Sort(1) { Sigma(|A: Sort| A) }
        fn make() -> Record { (Nat, 3) }
        theorem first(): make.0 == Nat = Refl();
        theorem second(): make.1 == 3 = Refl();
        theorem named(): id(x=7, A=Nat) == @id.[0](Nat, 7) = Refl();
        theorem high(): id(Nat) == Nat = Refl();
        fn apply(f: Pi(|A: Sort| A -> A)) -> Nat { f(Nat, 4) }
        theorem beta(): apply(@id.[0]) == 4 = Refl();
        fn higher.[u,v](A: Sort(u), B: Sort(v)) -> Sort(max(u,v)) { A -> B }
    "#);
}

#[test]
fn indexed() {
    good(r#"
        inductive Vec(A: Sort): Nat -> Sort {
            VNil: Vec(A, 0),
            VCons(n: Nat, x: A, tail: Vec(A, n)): Vec(A, Succ(n))
        }
        fn size(n: Nat, v: Vec(Nat,n)) -> Nat {
            match v { VNil => 0, VCons(_, _, _, ih) => Succ(ih) }
        }
        fn singleton(x: Nat) -> Vec(Nat,1) {
            match VCons(0,x,VNil) : |n: Nat, v: Vec(Nat,n)| Vec(Nat,n) {
                VNil => VNil, VCons(k,y,_,ih) => VCons(k,y,ih)
            }
        }
        theorem index(): size(1,VCons(0,2,VNil)) == 1 = Refl();
        fn rebuild(n: Nat, v: Vec(Nat,n)) -> Vec(Nat,n) {
            match v { VNil => VNil, VCons(k,x,_,ih) => VCons(k,x,ih) }
        }
    "#);
}

#[test]
fn mutual() {
    good(r#"
        mutual {
            inductive Expr() { Lit, Seq(s: Stmt) }
            inductive Stmt() { Print(e: Expr) }
        }
        fn depth(e: Expr) -> Nat {
            match e { Lit => 0, Seq(_, ih) => Succ(ih), Print(_, ih) => Succ(ih) }
        }
        fn copy(e: Expr) -> Expr {
            match e : (|x: Expr| Expr, |s: Stmt| Stmt) {
                Lit => Lit, Seq(_, ih) => Seq(ih), Print(_, ih) => Print(ih)
            }
        }
        theorem nested(): depth(Seq(Print(Lit))) == 2 = Refl();
    "#);
}

#[test]
fn ergonomics() {
    good(r#"
        theorem same(n: Nat): Succ(n) == Succ(n) {
            match Succ(n) : |k: Nat| k == k { Zero => Refl(), Succ(k) => Refl() }
        }
        coinductive Tick(A: Sort): Nat -> Sort { value: A, next: Tick(A, 1) }
        fn ticks(A: Sort, x: A) -> Tick(A, 0) {
            corec Tick x { value => |i: Nat, s: A| s, next => |i: Nat, s: A| s }
        }
        fn later -> Tick(Nat, 1) { ticks(Nat, 7).next }
        theorem observe: later.value == 7 = Refl();
    "#);
    bad("fn f -> Nat { match 0 : |n: Nat| Unit { Zero => (), Succ(k) => () } }","mismatch");
    bad("coinductive T: Nat -> Sort { x: Nat } fn f -> T(0) { corec T 0 { x => |s: Nat| s } }","mismatch");
}

#[test]
fn stream() {
    let m = good(r#"
        coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
        fn from(n: Nat) -> Stream(Nat) {
            corec Stream n { tail => |k: Nat| Succ(k), head => |k: Nat| k }
        }
        fn observe(n: Nat) -> Nat { from(n).tail.tail.head }
        theorem open(n: Nat): observe(n) == Succ(Succ(n)) = Refl();
    "#);
    let f = Const(m.lookup("observe").unwrap(),vec![]).expr();
    assert!(m.env().def_eq(0,&f.app(NatLit(5).expr()),&NatLit(7).expr(),1000000).unwrap());
}

#[test]
fn instances() {
    good(r#"
        inductive Default(A: Sort) { Mk(x: A) }
        inductive Box(A: Sort) { Wrap(x: A) }
        inst fn natDefault() -> Default(Nat) { Mk(9) }
        inst fn boxed(implicit A: Sort, inst d: Default(A)) -> Default(Box(A)) {
            match d { Mk(x) => Mk(Wrap(x)) }
        }
        inst axiom cycle(inst d: Default(Nat)): Default(Nat);
        fn get(implicit A: Sort, inst d: Default(A)) -> A { match d { Mk(x) => x } }
        fn nine() -> Nat { get() }
        theorem chosen(): nine == 9 = Refl();
        fn boxedNat() -> Box(Nat) { get() }
        theorem wrapped(): boxedNat == Wrap(9) = Refl();
        fn local(inst d: Default(Nat)) -> Nat { get() }
        theorem override(): local(d=Mk(3)) == 3 = Refl();
    "#);
}

#[test]
fn k0_lookup() {
    // K0-style de Bruijn environments with holes. Recurse into the tail
    // before supplying the smaller index to the induction hypothesis.
    good(r#"
        inductive Slot() { Hole, Bound(level: Nat) }
        inductive Ctx() { Nil, Push(x: Slot, xs: Ctx) }
        fn lookup(env: Ctx) -> Nat -> Slot {
            match env {
                Nil => |i: Nat| Hole,
                Push(x, _, ih) => |i: Nat| match i { Zero => x, Succ(j) => ih(j) },
            }
        }
        theorem weaken(env: Ctx, x: Slot, i: Nat):
            lookup(Push(x, env), Succ(i)) == lookup(env, i) = Refl();
        theorem skip(): lookup(Push(Hole, Push(Bound(4), Nil)), 1) == Bound(4) = Refl();
    "#);
}

#[test]
fn strict_and_squash() {
    good(r#"
        theorem strict(n: Nat): SEq(Nat,n,n) = SRefl(n);
        fn packed(n: Nat) -> Squash(Nat) { MkSquash(n) }
        fn mapSq(x: Squash(Nat)) -> Squash(Nat) {
            ElimSquash(|z: Squash(Nat)| Nat, |k: Nat| MkSquash(Succ(k)), x)
        }
        fn absurd(x: Empty) -> Unit { ElimEmpty(|e: Empty| Unit, x) }
        fn unpack(x: Squash(Empty)) -> Empty { UnsquashEmpty(x) }
    "#);
}

fn bad(src: &str, why: &str) {
    let e = elaborate(src).unwrap_err();
    assert!(e.span.end > e.span.start && e.message.contains(why),"{src}: {e:?}");
}

#[test]
fn refusals() {
    bad("fn wrong() -> Nat { () }","mismatch");
    bad("fn missing() -> Nat { _ }","unsolved hole");
    bad("axiom missing(): Sort(_);","unsolved universe");
    bad("inductive Bad() { mk(f: Bad -> Nat) }","InvalidBlock");
    bad("inductive I(): Nat -> Sort { bad: I(()) }","mismatch");
    bad("fn loop(n: Nat) -> Nat { loop(n) }","direct child");
    bad("coinductive S() { tail: S } fn bad(n: Nat) -> S { corec S n { tail => |k: Nat| () } }","mismatch");
    bad("theorem K(x: Nat, p: x == x): p == Refl(x) = Refl();","mismatch");
    bad("theorem K(x: Nat, p: x == x): p == Refl(x) = J(|y: Nat, q: x == x| q == Refl(x), Refl(), p);","mismatch");
}

#[test]
fn failure_is_atomic() {
    let mut m = good("axiom a(): Nat;");
    let ast = heather_syntax_v2::parse_file("inductive Bad() { mk(f: Bad -> Nat) }");
    assert!(m.extend(&ast).is_err());
    assert_eq!(m.env().len(),1);
    assert_eq!(m.lookup("mk"),None);
    m.extend(&heather_syntax_v2::parse_file("fn mk() -> Nat { a }")).unwrap();
    assert_eq!(m.lookup("mk"),Some(1));
}

#[test]
fn open_corec_stops_at_the_constructor() {
    let m = good(r#"
        coinductive Tick() { next: Tick }
        axiom start(): Nat;
        fn ticks() -> Tick { corec Tick start { next => |n: Nat| Succ(n) } }
        fn later() -> Tick { ticks.next.next }
    "#);
    let later = Const(m.lookup("later").unwrap(),vec![]).expr();
    let result = m.env().whnf(0,&later,100000).unwrap();
    let (head,args) = result.spine();
    let Const(id,_) = **head else { panic!("expected neutral corecursor") };
    assert!(matches!(m.env().decl(id).unwrap().kind,Kind::Corec { .. }));
    assert_eq!(args.len(),3);
    assert!(matches!(&**args.last().unwrap(),App(..) | Succ(_)));
}

#[test]
fn premise_growth_and_incomplete_candidates_backtrack() {
    good(r#"
        inductive D(A: Sort) { Mk(x: A) }
        inductive Box(A: Sort) { Wrap(x: A) }
        inst fn base() -> D(Nat) { Mk(0) }
        inst axiom growing(implicit A: Sort, inst d: D(Box(A))): D(A);
        inst axiom incomplete(implicit A: Sort): D(Nat);
        fn read(inst d: D(Nat)) -> Nat { match d { Mk(x) => x } }
        theorem fallback(): read() == 0 = Refl();
    "#);
}

#[test]
fn diagnostics_and_opacity() {
    for (src,token,message) in [
        ("fn α(x: Nat) -> Nat { _ }","_","unsolved hole, expected Nat"),
        ("fn α -> Nat { missing(1) }","missing","unknown name `missing`"),
        ("fn α -> Nat { Succ() }","Succ","wrong number of arguments for `Succ`"),
        ("fn α -> Nat { Succ(()) }","()","type mismatch: expected Nat, found Unit"),
        ("inductive B { C } fn α -> B { 0 }","0","type mismatch: expected B, found Nat"),
        ("axiom f(implicit A: Sort, n: Nat): Nat; fn α -> Nat { f(1) }","f","unsolved hole for `A`, expected Sort"),
    ] {
        let e = elaborate(src).unwrap_err();
        assert_eq!(&src[e.span],token);
        assert_eq!(e.message,message);
    }
    bad("theorem hidden(): Nat = 0; theorem leak(): hidden == 0 = Refl();","mismatch");
    bad("fn id(implicit A: Sort, x: A) -> A { x } fn bad() -> Unit { id(1) }","mismatch");
    bad("inductive X() { C } fn f() -> X { Y::C }","unknown qualified");
    bad("fn f(n: Nat) -> Nat { match n { Zero => 0 } }","missing arm");
}

#[test]
fn dependent_pairs_and_universes() {
    good(r#"
        fn fst.[u](A: Sort(u), p: Sigma(|x: A| x == x)) -> A { p.fst }
        fn pack(n: Nat) -> Sigma(|x: Nat| x == x) { (n, Refl()) }
        theorem proj(n: Nat): fst(Nat, pack(n)) == n = Refl();
        theorem snd(n: Nat): pack(n).snd == Refl(n) = Refl();
        fn constant.[u](implicit A: Sort(u), x: A, y: Nat) -> A { x }
        theorem same(): constant(1,2) == constant(1,3) = Refl();
        fn annotation(x: _) -> Nat { x }
    "#);
}

#[test]
fn computed_function_type_under_a_binder() {
    good(r#"
        fn Select(A: Sort, n: Nat) -> Sort {
            match n { Zero => A -> A, Succ(_) => A }
        }
        fn useIt(A: Sort, f: Select(A, 0), x: A) -> A { f(x) }
        fn ignoreLevel.[u]() -> Nat { 0 }
        theorem independent(): ignoreLevel.[0] == ignoreLevel.[1] = Refl();
    "#);
}

#[test]
fn recursive_calls_require_the_defining_fold() {
    bad("fn f(n: Nat) -> Nat { Succ(match n { Zero => 0, Succ(k) => f(k) }) }","direct child");
    bad("fn f(n: Nat, p: n == 0) -> Nat { match n { Zero => 0, Succ(k) => f(k,p) } }","mismatch");
    good(r#"
        fn f(n: Nat) -> Nat { Succ(match n { Zero => 0, Succ(k,ih) => Succ(ih) }) }
        theorem nested: f(2) == 3 = Refl();
    "#);
}

#[test]
fn exponential_conversion_is_bounded() {
    let mut src = String::from("fn d0(A: Sort) -> Sort { A }\n");
    for i in 0..30 {
        src.push_str(&format!("fn d{}(A: Sort) -> Sort {{ d{i}(d{i}(A)) }}\n",i+1));
    }
    src.push_str("fn result() -> d30(Nat) { 0 }");
    bad(&src,"Depth");
}

#[test]
fn squash_uses_typed_conversion() {
    good("theorem sq: MkSquash(0) == MkSquash(1) = Refl();");
}

#[test]
fn reverse_level_orientation() {
    good(r#"
        axiom high.[u](): Sort(u+1);
        axiom need.[v](A: Sort(v), B: Sort(v)): Nat;
        fn ok() -> Nat { need(high(), Sort(1)) }
    "#);
}

#[test]
fn local_instance_value_backtracks() {
    good(r#"
        axiom D(): Sort;
        axiom Indexed(d: D): Sort;
        axiom read(inst d: D): Indexed(d);
        fn older(inst a: D, inst b: D) -> Indexed(a) { read() }
    "#);
}

#[test]
fn open_reduction_ignores_unrelated_holes() {
    good(r#"
        fn Select(A: Sort, n: Nat) -> Sort {
            match n { Zero => A -> A, Succ(_) => A }
        }
        fn useIt(A: Sort, f: Select(A, 0), x: _) -> A { f(x) }
    "#);
}

#[test]
fn rigid_and_fallback_instances_merge_newest_first() {
    good(r#"
        inductive D(n: Nat) { Mk(x: Nat) }
        inst fn exact() -> D(0) { Mk(1) }
        inst fn generic(implicit n: Nat) -> D(n) { Mk(2) }
        fn read(inst d: D(0)) -> Nat { match d { Mk(x) => x } }
        fn first() -> Nat { read() }
        theorem fallback: first == 2 = Refl();
        inst fn newer() -> D(0) { Mk(3) }
        fn second() -> Nat { read() }
        theorem rigid: second == 3 = Refl();
    "#);
}

#[test]
fn rigid_nat_indices() {
    good(r#"
        inductive V: Nat -> Sort { Z: V(0), S(n: Nat, v: V(n)): V(Succ(n)) }
        fn at_zero(v: V(0)) -> Sort { match v { Z => Nat } }
        theorem reduces: at_zero(Z) == Nat = Refl();
    "#);
    bad(r#"
        inductive T: Nat -> Sort { Any(n: Nat): T(n), One: T(1) }
        fn partial(t: T(1)) -> Unit { match t { One => () } }
    "#,"missing arm Any");
}

#[test]
fn varied_parameters_use_local_levels() {
    good(r#"
        fn swap(a: Nat, n: Nat, b: Nat) -> Nat {
            match n { Zero => a, Succ(k) => swap(b,k,a) }
        }
        theorem swapped: swap(2,3,7) == 7 = Refl();
        fn shadow(n: Nat, a: Nat) -> Nat {
            match n { Zero => a, Succ(a) => shadow(a,Succ(a)) }
        }
        theorem result: shadow(2,7) == 1 = Refl();
    "#);
    bad("fn f(n: Nat, a: Nat) -> Nat { match n { Zero => a, Succ(k) => f(a,k) } }","direct child");
}

#[test]
fn recursive_folds_cannot_capture_the_parent() {
    bad("fn f(n: Nat, a: Nat) -> Nat { match n { Zero => a, Succ(k) => f(k,n) } }","captures parent");
    bad("fn f(n: Nat, a: Nat) -> Nat { match n { Zero => n, Succ(k) => f(k,Succ(a)) } }","captures parent");
    good(r#"
        fn count(n: Nat, a: Nat) -> Nat { match n { Zero => a, Succ(k) => count(k,Succ(a)) } }
        theorem ok: count(3,4) == 7 = Refl();
    "#);
    bad("fn f(n: Nat) -> Nat { match n { Zero => n, Succ(k) => f(k) } }","captures parent");
    bad(r#"
        fn g(n: Nat) -> Nat {
            match n { Zero => 0, Succ(k) => match k { Zero => n, Succ(j) => g(k) } }
        }
    "#,"captures parent");
    bad(r#"
        mutual {
            inductive Expr() { Lit, Seq(s: Stmt) }
            inductive Stmt() { Print(e: Expr) }
        }
        fn copy(e: Expr) -> Expr {
            match e { Lit => Lit, Seq(_) => e, Print(x) => copy(x) }
        }
    "#,"captures parent");
    good(r#"
        fn f(n: Nat) -> Nat {
            match n { Zero => 0, Succ(n) => match n { Zero => 1, Succ(_) => Succ(f(n)) } }
        }
        theorem shadow: f(2) == 2 = Refl();
        fn ordinary(n: Nat) -> Nat { match n { Zero => n, Succ(k) => n } }
    "#);
}

#[test]
fn delayed_squash_witness() {
    good(r#"
        axiom p(): MkSquash(0) == MkSquash(0);
        axiom consume(implicit n: Nat, h: MkSquash(n) == MkSquash(1), eq: n == 2): Nat;
        fn test() -> Nat { consume(p(), Refl()) }
    "#);
    bad("theorem missing: MkSquash(Nat, _) == MkSquash(0) = Refl();","unsolved hole");
}

#[test]
fn exports_only_committed_roots() {
    let mut m = Module::default();
    let ast = heather_syntax_v2::parse_file(
        "theorem hidden: Nat = 0; theorem leak: hidden == 0 = Refl();");
    let mut decls = vec![];
    assert!(m.extend_with(&ast, |d| decls.push(d)).is_err());
    assert!(matches!(&decls[..], [heather_k1::Decl::Def { reducible: false, .. }]));
    assert!(matches!(m.env().decl(0).unwrap().kind, Kind::Opaque));
    assert_eq!(m.lookup("leak"), None);
}

#[test]
fn unresolved_slots_report_their_origin() {
    for (src, token, name) in [
        ("axiom f(implicit A: Sort): A; fn bad -> Nat { match f() { Zero => 0, Succ(n) => n } }",
            "f", "unsolved hole for `A`, expected Sort"),
        ("fn bad -> Nat { ?value }", "?value", "unsolved hole for `?value`, expected Nat"),
        ("axiom bad: Sort(?u);", "?u", "unsolved universe hole `?u`, expected level"),
    ] {
        let e = elaborate(src).unwrap_err();
        assert_eq!(&src[e.span], token);
        assert_eq!(e.message, name);
    }
}

#[test]
fn instance_waits_for_later_argument() {
    let prefix = r#"
        inductive D(A: Sort) { Mk(x: A) }
        inst fn nat -> D(Nat) { Mk(0) }
        inst fn unit -> D(Unit) { Mk(()) }
        fn zero(implicit A: Sort, inst d: D(A)) -> A { match d { Mk(x) => x } }
        fn plus(implicit A: Sort, x: A, y: A) -> A { x }
    "#;
    good(&format!("{prefix}
        theorem later(n: Nat): plus(zero(), n) == 0 = Refl();
        theorem local(inst d: D(Nat), n: Nat): plus(zero(), n) == @zero(Nat, d) = Refl();"));
    let missing = format!("{prefix} inductive Flag {{ On }} fn missing -> Flag {{ plus(zero(), On) }}");
    let e = elaborate(&missing).unwrap_err();
    assert_eq!(&missing.as_str()[e.span], "zero()");
    assert!(e.message.contains("no instance"), "{e:?}");
    let src = format!("{prefix} theorem stuck: zero() == zero() = Refl();");
    let e = elaborate(&src).unwrap_err();
    assert_eq!(&src.as_str()[e.span], "zero");
    assert!(e.message.contains("unsolved hole for `A`"), "{e:?}");
}

#[test]
fn open_function_types_reduce_before_lambda_checking() {
    good(r#"
        fn Select(A: Sort, n: Nat) -> Sort {
            match n { Zero => A -> A, Succ(_) => A }
        }
        axiom consume(implicit A: Sort, f: Select(A, 0)): Nat;
        fn test() -> Nat { consume(|x: Nat| x) }

        inductive Choice() { Left, Right }
        fn Pick(A: Sort, c: Choice) -> Sort {
            match c { Left => A -> A, Right => A }
        }
        axiom choose(implicit A: Sort, f: Pick(A, Left)): Nat;
        fn testChoice() -> Nat { choose(|x: Nat| x) }
    "#);
}

#[test]
fn local_equations_survive_conversion() {
    good(r#"
        theorem alias(x: Nat): x == x { let y = x; Refl(y) }
        theorem chain(x: Nat): x == x {
            let y = x;
            let z = y;
            let y = Succ(z);
            let p: y == Succ(x) = Refl(y);
            Refl(z)
        }
        theorem arms(x: Nat): x == x {
            match x {
                Zero => { let y = 0; Refl(y) },
                Succ(i) => { let y = Succ(i); Refl(y) }
            }
        }
        theorem under(x: Nat): Pi(|i: Nat| x == x) {
            let y = x;
            |i: Nat| Refl(y)
        }
    "#);
    bad("theorem wrong(x: Nat): x == x { let y = Succ(x); Refl(y) }", "mismatch");
}

#[test]
fn match_lets_check_and_synthesize() {
    good(r#"
        fn pred(x: Nat) -> Nat {
            let y = match x { Zero => 0, Succ(i) => i };
            y
        }
        fn step(x: Nat) -> Nat {
            let y = match x { Zero => 0, Succ(i) => i };
            Succ(y)
        }
        theorem compute: pred(3) == step(2) = Refl();
        theorem expected(x: Nat): x == x {
            let y = match x { Zero => Refl(), Succ(i) => Refl() };
            y
        }
    "#);
    bad("fn wrong(x: Nat) -> Nat { let y = match x { Zero => 0, Succ(i) => () }; Succ(y) }", "mismatch");
}

#[test]
fn recursive_header_then_result_arguments() {
    good(r#"
        fn Regs(W: Sort) -> Sort { Nat -> W }
        fn shift(implicit W: Sort, r: Regs(W)) -> Regs(W) { |j: Nat| r(Succ(j)) }
        fn write(implicit W: Sort, d: Nat, r: Regs(W), v: W) -> Regs(W) {
            match d {
                Zero => |j: Nat| match j { Zero => v, Succ(i) => r(Succ(i)) },
                Succ(k) => |j: Nat| match j {
                    Zero => r(0),
                    Succ(i) => write(k, shift(r), v, i)
                }
            }
        }
        theorem read: write(2, |j: Nat| j, 7, 2) == 7 = Refl();
        fn repeat(n: Nat) -> Nat -> Nat -> Nat {
            match n { Zero => |a: Nat, b: Nat| a, Succ(i) => |a: Nat, b: Nat| repeat(i,b,a) }
        }
        theorem swapped: repeat(3,4,5) == 5 = Refl();
    "#);
    let src = "fn f(n: Nat) -> Nat { match n { Zero => 0, Succ(i) => f(f(i)) } }";
    let e = elaborate(src).unwrap_err();
    assert_eq!(&src[e.span], "f(f(i))");
    assert!(e.message.contains("direct child") && e.message.contains("recursive telescope f(n)"));
    bad("fn f(n: Nat) -> Nat -> Nat { match n { Zero => |x: Nat| x, Succ(i) => |x: Nat| f(n,x) } }", "direct child");
}

#[test]
fn instance_trie_merges_across_positions_and_backtracks() {
    good(r#"
        inductive D(a: Nat, b: Nat) { Mk(x: Nat) }
        axiom Missing(): Sort;
        inst fn exact() -> D(1,2) { Mk(1) }
        inst fn last(implicit b: Nat) -> D(1,b) { Mk(2) }
        inst fn first(implicit a: Nat) -> D(a,2) { Mk(3) }
        inst axiom blocked(inst m: Missing): D(1,2);
        fn read(inst d: D(1,2)) -> Nat { match d { Mk(x) => x } }
        fn before() -> Nat { read() }
        theorem newest: before == 3 = Refl();
        inst fn newer() -> D(1,2) { Mk(4) }
        fn two() -> Nat { 2 }
        fn via_alias(inst d: D(1,two)) -> Nat { match d { Mk(x) => x } }
        fn after() -> Nat { via_alias() }
        theorem precise: after == 4 = Refl();
    "#);
}
