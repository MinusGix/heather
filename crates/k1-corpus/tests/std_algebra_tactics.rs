#![forbid(unsafe_code)]

use heather_k1_modules::files;
#[path = "support/scopes.rs"]
mod scopes;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Env, Kind, wire};
use heather_syntax_v2::parse_file;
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

fn check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std/algebra.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    assert!(sources.iter().any(|f| f.name == "std::algebra::ordered_ring"));
    let mut module = Module::with_interning(true);
    let mut env = Env::default();
    let mut scopes = scopes::Scopes::default();
    for f in &sources { replay(&mut module, &mut env, &mut scopes, &f.name, &f.text, &f.imports) }
    let imports = ["std::algebra::ordered_ring", "std::num::int::ring", "std::num::rat::field"].map(str::to_owned);
    let start = Instant::now();
    replay(
        &mut module,
        &mut env,
        &mut scopes,
        "algebra examples",
        r#"
        theorem ld_ring<R: CommRing>(x, y, z: R): (x + y) * (x - y) + z ≈ z + x * x - y * y { by ring }
        theorem ld_order<R: OrderedRing>(x, y, z: R, h: x <= y, k: y < z): x < z { by linarith }
        theorem ld_nat(x, y: Nat): x + y == y + x { by abel }
        theorem ld_int(x, y: Int): (x + y) - y == x { by ring }
        theorem ld_int_mul(x, y: Int): x * y == y * x { by ring }
        theorem ld_rat(x, y: Rat): Rat::Same(radd(x, y), radd(y, x)) { by abel }
        theorem ld_rat_mul(x, y: Rat): Rat::Same(rmul(x, y), rmul(y, x)) { by ring }
        theorem ld_nat_order(x, y, z: Nat, h: x <= y, k: y < z): x < z { by linarith }
        theorem ld_int_order(x, y, z: Int, h: x <= y, k: y < z): x < z { linarith() }
        theorem ld_rat_order(x, y, z: Rat, h: Rat::Le(x, y), k: Rat::Lt(y, z)): Rat::Lt(x, z) { by linarith }
        theorem ld_rat_bound(x, y, z: Rat, p: Rat::Le(x, y)): Rat::Le(rsub(z, y), rsub(z, x)) { by linarith }
        theorem ld_int_bound(x, y, z: Int, p: x <= y): z - y <= z - x { by linarith }
    "#,
        &imports,
    );
    eprintln!(
        "algebra examples checked by both kernels in {:?}",
        start.elapsed()
    );
    for bad in [
        "theorem ld_false(x, y: Int): x * y == x + y { by ring }",
        "theorem ld_false(x, y: Rat): Rat::Same(radd(x, y), x) { by abel }",
        "theorem ld_false(x, y: Int, h: x <= y): y < x { by linarith }",
    ] {
        let ast = parse_file(bad);
        assert!(ast.errors.is_empty());
        let error = module.extend(&ast).unwrap_err();
        assert!(!error.is_resource_error(), "{bad}: {error:?}");
        assert!(module.lookup("ld_false").is_none());
    }
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
}

#[test]
fn algebra_without_axioms() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(check)
        .unwrap()
        .join()
        .unwrap();
}
