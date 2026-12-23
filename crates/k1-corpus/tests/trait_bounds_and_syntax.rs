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
fn bounds_and_instances() {
    check(r#"
        class Default<A> { default: A }
        class Cmp<A> { le: A → A → Sort }
        class Both<A> extends Default<A> as base { other: A }
        inductive Option<A> { None, Some(x: A) }
        instance Default<Nat> { default := 0 }
        instance Both<Nat> { other := 1 }
        instance<A: Default> Default<Option<A>> { default := Some(A.default) }
        fn fallback<A: Default>(x: A) → A { A.default }
        fn Default::second<A>(d: Default<A>, x: A) → A { d.default }
        fn method<A: Default>(x: A) → A { A.second(x) }
        theorem second: method(1) == 0 = Refl();
        fn inherited<A: Both>(x: A) → A { A.default }
        instance Cmp<Nat> { le := |x, y: Nat| x == y }
        fn compare<A: Cmp + Default, n: Nat>(x: A) → Sort { A.le(x, A.default) }
        theorem compared: compare<Nat, 2>(0) = Refl();
        theorem opt: fallback(Some(2)) == Some(0) = Refl();
        theorem parent: inherited(2) == 0 = Refl();
    "#);
    reject("class C<A> { v: A } class D<A> { v: A } fn bad<A: C + D> → A { A.v }", "ambiguous");
}

#[test]
fn requirements() {
    check(r#"
        class Convert<A, B> { convert: A → B }
        class Default<A> { default: A }
        instance Convert<Nat, Nat> { convert := |x: Nat| x }
        instance Default<Nat> requires Convert<Nat, Nat> { default := 0 }
        struct Box<A> requires Default<A> { val: A }
        fn get<A> requires Default<A> → A { A.default }
        fn wrap<A: Default>(x: A) → Box<A> { Box { val: x } }
        theorem zero: get<Nat>() == 0 = Refl();
        theorem box_val: wrap(1).val == 1 = Refl();
        fn cast<A, B> requires Convert<A, B>(x: A) → B { A.convert(x) }
        fn convert<A: Convert(A)>(x: A) → A { A.convert(x) }
        fn other<A: Convert<A>>(x: A) → A { A.convert(x) }
        fn use_default<A: Default>(x: A) → A { A.default }
        theorem cast_id: cast<Nat, Nat>(3) == 3 = Refl();
        theorem req: use_default(1) == 0 = Refl();
    "#);
}

#[test]
fn composition() {
    check(r#"
        class Comp<A> { then: A → A → A, compose: A → A → A }
        designation ≫ := Comp::then;
        designation ∘ := Comp::compose;
        instance Comp<Nat> { then := |x, y: Nat| y, compose := |x, y: Nat| x }
        theorem forward: 1 ≫ 2 == 2 = Refl();
        theorem backward: 1 ∘ 2 == 1 = Refl();
    "#);
}

#[test]
fn lowercase() {
    check(r#"
        inductive Bool { false, true }
        fn bit(b: Bool) → Nat { if b { 1 } else { 0 } }
        theorem yes: bit(true) == 1 = Refl();
        theorem no: bit(false) == 0 = Refl();
        theorem bad(h: true == false): False = by decide;
        theorem bad2(h: true == false): ⊥ = by decide;
        theorem congr(b: Bool, h: b == true): bit(b) == bit(true) = by grind;
        fn Not(P: Sort) → Sort { P → False }
        fn neq() → Sort { ¬(true == false) }
        struct Exists<A>(p: A → Sort) { witness: A, proof: p(witness) }
        fn some() → Sort { ∃ x: Nat, x == 0 }
    "#);
}

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/scopes.rs"]
mod scopes;

use std::{fs, path::Path, time::Instant};

fn replay(module: &mut Module, env: &mut Env, scopes: &mut scopes::Scopes, name: &str, text: &str, imports: &[String]) {
    let mut ast = parse_file(text);
    assert!(ast.errors.is_empty(), "{name}: {:?}", ast.errors.first());
    scopes.enter(module, name, imports, &mut ast);
    let start = module.len();
    let mut batch = Vec::new();
    module
        .extend_with(&ast, |decl| batch.push(decl))
        .unwrap_or_else(|e| panic!("{}", files::diagnostic(name, text, e.span, &e.message)));
    for decl in module.reference_batch(start, &batch).unwrap() {
        assert!(!matches!(decl, Decl::Axiom { .. }), "{name}");
        env.add(&decl, wire::Limits::default().fuel)
            .unwrap_or_else(|e| panic!("{name} at declaration {}: {e:?}", env.len()));
    }
    assert_eq!(module.len(), env.len());
}

#[test]
fn algebra_bounds() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std/algebra.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    assert!(sources.iter().any(|f| f.name == "std::algebra::classes"));
    let mut module = Module::with_interning(true);
    let mut env = Env::default();
    let mut scopes = scopes::Scopes::default();
    for f in &sources { replay(&mut module, &mut env, &mut scopes, &f.name, &f.text, &f.imports) }
    // The examples use the classes over kernel equality.
    let imports = ["std::algebra::classes".to_owned()];
    let start = Instant::now();
    replay(
        &mut module,
        &mut env,
        &mut scopes,
        "algebra examples",
        r#"
        theorem ring_sq<A: CommRing>(x, y: A):
            (x + y) * (x - y) == x * x - y * y = by ring;
        theorem commute<A: CommRing>(x, y: A): x + y == y + x = by abel;
    "#, &imports);
    eprintln!("both kernels checked algebra in {:?}", start.elapsed());
}

#[test]
fn lazy_bound_signature_and_registry() {
    use heather_elab_v2_arena::{Access, Form, Imports, RegistryDelta};
    // The class takes the first three slots, then the instance.
    struct Offer;
    impl Imports for Offer {
        fn named(&self, _: &str, _: &mut dyn FnMut(u32)) {}
        fn instances(&self, key: &[String], found: &mut dyn FnMut(u32)) { if key[0] == "Default" { found(3) } }
        fn access(&self, _: u32) -> Access { Access::Open }
    }
    let base = "class Default<A> { default: A }";
    let instance = "instance Default<Nat> { default := 0 }";
    let function = "fn fallback<A: Default>(x: A) → A { A.default }";
    let mut original = Module::default();
    let mut batch = Vec::new();
    original.extend_with(&parse_file(&format!("{base} {instance} {function}")), |d| batch.push(d)).unwrap();
    let rows = original.reference_batch(0, &batch).unwrap();
    let bytes = original.registry_delta().encode().unwrap();
    let registry = RegistryDelta::decode(&bytes).unwrap();
    assert_eq!(registry.instances.len(), 1);
    assert_eq!(registry.instances[0].class_sym, "Default");

    // Mirror K1DB's compact import path. The class is replayed from source.
    // The function has its original header labels. The instance comes later.
    let mut client = Module::default();
    client.expect("client", vec![(0, "base".into())], 5, std::sync::Arc::new(Offer));
    client.import_source(0, "base", |_| Access::Open, &mut parse_file(base), drop).unwrap();
    let ast = parse_file(function);
    let heather_syntax_v2::Item::Fn(h, ..) = &ast[ast.roots[0]].kind.item else { panic!() };
    let params: Vec<_> = h.params.iter().map(|p| (p.kind.mode, ast[p.kind.name.kind].into())).collect();
    let term = |client: &mut Module, slot, name: &str, d: &Decl, form: Form| {
        let Decl::Def { univ_params, ty, body, .. } = d else { panic!() };
        client.import_term(slot, name, &form, |db| Ok((*univ_params, k1_arena::check::Decl::Def(db.import(ty)?, db.import(body)?)))).unwrap();
    };
    term(&mut client, 4, "fallback", &rows[2], Form { params, ..Form::default() });
    client.begin();
    let theorem = "theorem imported: fallback(2) == 0 = Refl();";
    let start = client.len();
    let mut proof = vec![];
    assert!(client.extend_with(&parse_file(theorem), drop).is_err());
    assert_eq!((client.len(), client.take_wanted().into_iter().collect::<Vec<_>>()), (start, vec![3]));
    term(&mut client, 3, "$instance3", &rows[1], Form { instance: true, ..Form::default() });
    client.extend_with(&parse_file(theorem), |d| proof.push(d)).unwrap();
    let mut env = Env::default();
    for d in rows.into_iter().chain(client.reference_batch(start, &proof).unwrap()) {
        assert!(!matches!(d, Decl::Axiom { .. }));
        env.add(&d, wire::Limits::default().fuel).unwrap();
    }
    assert_eq!(env.len(), client.len());
}
