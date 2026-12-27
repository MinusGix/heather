#![forbid(unsafe_code)]

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Kind, wire};
use heather_syntax_v2::parse_file;

fn check(src: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let mut module = Module::default();
    let mut batch = vec![];
    module
        .extend_with(&ast, |d| batch.push(d))
        .unwrap_or_else(|e| panic!("{e:?} at {}", &src[e.span]));
    let mut env = Env::default();
    for d in module.reference_batch(0, &batch).unwrap() {
        assert!(!matches!(d, Decl::Axiom { .. }));
        env.add(&d, wire::Limits::default().fuel).unwrap();
    }
    assert_eq!(module.len(), env.len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
}

fn reject(src: &str, message: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let e = Module::default().extend(&ast).unwrap_err();
    assert!(e.message.contains(message), "{e:?}");
}

#[test]
fn records() {
    check(
        r#"
        struct Point { x: Nat, y: Nat, z: Nat := x }
        struct Box<A> { val: A }
        namespace A { struct Foo { p: Box<Point> } }
        fn point(y: Nat) -> Point { Point { x: 1, y } }
        fn nest -> A::Foo { A::Foo::mk(Box { val: Point { y: 2, x: 3 } }) }
        theorem deflt: nest.p.val.z == 3 { Refl() }
        theorem old: point(2) == Point::mk(1,2,1) { Refl() }
        theorem generic: Box<Nat> { val: 3 }.val == Box::mk(3).val { Refl() }
        theorem update: (point(2) with { y = 4 }).y == 4 { Refl() }
    "#,
    );
}

#[test]
fn bad_records() {
    for (args, msg) in [
        ("x: 0", "missing required field"),
        ("x: 0, x: 1", "duplicate field"),
        ("z: 3", "unknown field"),
    ] {
        reject(
            &format!("struct P {{ x: Nat, y: Nat }} fn p -> P {{ P {{ {args} }} }}"),
            msg,
        );
    }
}

const BOOL: &str = r#"
    inductive Bool { False, True }
    namespace Bool {
        fn neg(x: Bool) -> Bool { match x { True => False, False => True } }
        fn xor(x, y: Bool) -> Bool { match x { False => y, True => y.neg() } }
        fn and(x, y: Bool) -> Bool { match x { False => False, True => y } }
        fn or(x, y: Bool) -> Bool { match x { False => y, True => True } }
    }
"#;

#[test]
fn truth_tables() {
    check(&format!(
        "{BOOL}{}",
        r#"
        theorem invol(a,b: Bool): a.xor(b).xor(b) == a { by decide }
        theorem comm(a,b: Bool): a.xor(b) == b.xor(a) { by decide }
        theorem assoc(a,b,c: Bool): a.xor(b).xor(c) == a.xor(b.xor(c)) { by decide }
        theorem morgan(a,b: Bool): a.and(b).neg() == a.neg().or(b.neg()) { by decide }
        theorem opposite(x: Bool): x != x.neg() { by decide }
        theorem conditioned(x: Bool,h: x == True): x.neg() == False { by decide }
        theorem different: true != false { by decide }
        theorem contradiction(h: True == False): Empty { by decide }
        theorem nums: 1 != 2 { by decide }
        theorem forall_bool: (b: Bool) -> b.xor(b) == False { by decide }
        theorem sum: 2 + 3 == 5 { by decide }
    "#
    ));
}

#[test]
fn more_domains() {
    check(&format!(
        "{BOOL}{}",
        r#"
        inductive Color { Red, Blue, Green }
        fn swap(x: Color) -> Color { match x { Red => Blue, Blue => Red, Green => Green } }
        theorem colors(c: Color): swap(swap(c)) == c { by decide }
        inductive Option<A> { None, Some(val: A) }
        fn flip(x: Option<Bool>) -> Option<Bool> {
            match x { None => None, Some(b) => Some(b.neg()) }
        }
        theorem distinct: None<Bool> != Some(True) { by decide }
        theorem options(x: Option<Bool>): flip(flip(x)) == x { by decide }
        struct Bits { x: Bool, y: Bool }
        theorem pair(p: Bits): p.x.xor(p.y) == p.y.xor(p.x) { by decide }
    "#
    ));
}

#[test]
fn false_goals() {
    for goal in ["1 == 2", "true != True", "x == False", "x.xor(x) == True"] {
        reject(
            &format!("{BOOL} theorem bad(x: Bool): {goal} {{ by decide }}"),
            "decide failed",
        );
    }
}

#[test]
fn methods() {
    check(
        r#"
        inductive List<A> { Nil, Cons(x: A, xs: List<A>) }
        fn List::len<A>(xs: List<A>) -> Nat { match xs { Nil => 0, Cons(_, t) => Succ(len(t)) } }
        struct Mapper { apply: Nat -> Nat }
        fn Mapper::zero(m: Mapper,n: Nat) -> Nat { 0 }
        theorem field: Mapper { apply: λ (n: Nat) => n }.apply(7) == 7 { Refl() }
        theorem method: Mapper { apply: λ (n: Nat) => n }.zero(7) == 0 { Refl() }
        fn size<A>(xs: List<A>) -> Nat { xs.len() }
        fn Alias -> Type { Nat }
        fn Nat::next(x: Nat) -> Nat { Succ(x) }
        theorem next_alias(n: Alias): n.next == Succ(n) { Refl() }
    "#,
    );
}

#[test]
fn filter_and_table() {
    check(&format!(
        "{BOOL}{}",
        r#"
        struct XorFilter { a: Bool, b: Bool, c: Bool }
        fn XorFilter::read(t: XorFilter) -> Bool { t.a.xor(t.b.xor(t.c)) }
        theorem xor_solve_a(fp,b,c: Bool): fp.xor(b.xor(c)).xor(b.xor(c)) == fp { by decide }
        theorem xor_read(fp,b,c: Bool):
            XorFilter { a: fp.xor(b.xor(c)), b, c }.read() == fp { by grind }
        struct CtrlWord { full: Bool, key: Nat }
        struct SwissTable { ctrl: CtrlWord, value: Nat }
        fn SwissTable::insert(t: SwissTable, k,v: Nat) -> SwissTable {
            SwissTable { ctrl: CtrlWord { key: k, full: True }, value: v }
        }
        fn SwissTable::has(t: SwissTable) -> Bool { t.ctrl.full }
        fn view(t: SwissTable) -> Nat { if t.has() { t.value } else { 0 } }
        theorem view_hit(t: SwissTable, k,v: Nat): view(t.insert(k,v)) == v { by grind }
        theorem view_miss(k,v: Nat):
            view(SwissTable { value: v, ctrl: CtrlWord { key: k, full: False } }) == 0 { by grind }
        theorem chain(t: SwissTable, k,v: Nat): t.insert(k,v).has() == True { by grind }
        theorem ctrl(k: Nat,b: Bool): CtrlWord { key: k, full: b }.key == k { by grind }
        theorem split(b: Bool): b.xor(b) == False { by grind }
    "#
    ));
}

const NAT_RULE: &str = r#"
    fn rebuild(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Succ(k) } }
    theorem rebuild_id(n: Nat): rebuild(n) == n {
        match n { Zero => Refl(), Succ(k) => Refl() }
    }
"#;

#[test]
fn file_boundary() {
    let goal = "theorem under_succ(n: Nat): Succ(rebuild(n)) == Succ(n) { by grind }";
    check(&format!("{NAT_RULE} {goal}"));
    let mut m = Module::default();
    m.extend(&parse_file(NAT_RULE)).unwrap();
    assert!(m.extend(&parse_file(goal)).is_err());
    m.extend(&parse_file(
        &goal.replace("by grind", "by grind(rebuild_id)"),
    ))
    .unwrap();
}

#[test]
fn indexed_rules() {
    check(&format!(
        "{BOOL}{}",
        r#"
        fn pick(b: Bool,n: Nat) -> Nat { if b { n } else { n } }
        theorem pick_same(b: Bool,n: Nat): pick(b,n) == n { by decide }
        theorem nested(b: Bool,n: Nat): Succ(pick(b,n)) == Succ(n) { by grind }
        fn choose(b: Bool,x,y: Nat) -> Nat { if b { x } else { y } }
        theorem choice(b: Bool,x,y: Nat,h: x == y): choose(b,x,y) == y {
            rw(h);
            pick_same(b,y)
        }
        theorem implied(b: Bool,x,y: Nat,h: x == y): choose(b,x,y) == y { by grind }
        theorem explicit(b: Bool,n: Nat): pick(b,pick(b,n)) == n { by grind(pick_same,choice) }
        theorem transitive(x,y,z: Nat,h: y == x,k: y == z): Succ(x) == Succ(z) { by grind }
        theorem local(x,y: Nat,h: x == y): Succ(x) == Succ(y) { by grind }
    "#
    ));
}

#[test]
fn lazy_method_demand() {
    use heather_elab_v2_arena::{Access, BlockForm, Form, Imports};
    // The key takes the first three slots.
    struct Offer;
    impl Imports for Offer {
        fn named(&self, name: &str, found: &mut dyn FnMut(u32)) { if name == "Key::read" { found(3) } }
        fn instances(&self, _: &[String], _: &mut dyn FnMut(u32)) {}
        fn access(&self, _: u32) -> Access { Access::Open }
    }
    let key = parse_file("struct Key { n: Nat }");
    let (mut base, mut found) = (Module::default(), vec![]);
    for ast in [&key, &parse_file("fn Key::read(k: Key) -> Nat { k.n }")] { base.extend_with(ast, |d| found.push(d)).unwrap(); }
    let rows = base.reference_batch(0, &found).unwrap();

    let mut m = Module::default();
    m.expect("client", vec![(0, "base".into())], 4, std::sync::Arc::new(Offer));
    m.import_block(0, &BlockForm::of(&key, "", key.roots[0]), &rows[0], |_| None, &mut Ok).unwrap();
    m.begin();
    let client = parse_file("fn get(k: Key) -> Nat { k.read() }");
    assert!(m.extend(&client).is_err());
    assert_eq!((m.len(), m.take_wanted().into_iter().collect::<Vec<_>>()), (4, vec![3]));
    m.import_term(3, "Key::read", &Form::default(), None, &wire::encode(&rows[1..]).unwrap(), &mut Ok).unwrap();
    m.extend(&client).unwrap();
    assert_eq!(m.len(), 5);
}
