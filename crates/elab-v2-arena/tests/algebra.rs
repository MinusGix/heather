#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;

fn hierarchy() -> Module {
    let (_, classes) = include_str!("../../../lib/std/algebra/classes.hthr")
        .split_once("namespace Algebra {")
        .unwrap();
    let (classes, _) = classes.split_once("instance CommSemiring<Nat>").unwrap();
    let mut module = Module::default();
    let src = format!("namespace Algebra {{{classes}}}");
    let ast = parse_file(&src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    module.extend(&ast).unwrap();
    module
}

#[test]
fn explicit_and_implicit_dictionaries() {
    let mut module = hierarchy();
    for theorem in [
        "theorem shuffle<A>(d: Algebra::AddCommMonoid<A>, x, y, z: A):
            x + (y + z) == z + x + y { by abel }",
        "theorem cancel<A>(inst d: Algebra::AddCommGroup<A>, x, y: A):
            (x + y) - x == y { abel() }",
        "theorem polynomial<A>(d: Algebra::CommSemiring<A>, x, y: A):
            (x + y) * x == x * y + x * x { ring() }",
        "theorem squares<A>(d: Algebra::CommRing<A>, x, y: A):
            (x + y) * (x - y) == x * x - y * y { by ring }",
    ] {
        let ast = parse_file(theorem);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        module
            .extend(&ast)
            .unwrap_or_else(|e| panic!("{theorem}: {e:?}"));
    }
}

#[test]
fn mismatched_normal_forms_fail() {
    let mut module = hierarchy();
    for theorem in [
        "theorem wrong<A>(d: Algebra::CommRing<A>, x, y: A):
            x + y == x - y { by abel }",
        "theorem wrong<A>(d: Algebra::CommRing<A>, x, y: A):
            (x + y) * (x + y) == x * x + y * y { ring() }",
    ] {
        let ast = parse_file(theorem);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        let error = module.extend(&ast).unwrap_err();
        assert!(!error.is_resource_error(), "{error:?}");
        assert!(module.lookup("wrong").is_none());
    }
}

#[test]
fn nat_abel_needs_no_imports() {
    let mut module = Module::default();
    module
        .extend(&parse_file(
            "theorem commute(x, y: Nat): x + (y + 0) == y + x { by abel }",
        ))
        .unwrap();
    // Multiplication is opaque to the additive normalizer.
    module
        .extend(&parse_file(
            "theorem product(x, y: Nat): x * y == y * x { by abel }",
        ))
        .unwrap_err();
}

#[test]
fn abstract_ordered_addition() {
    let mut module = hierarchy();
    for theorem in [
        "theorem increasing<A>(d: Algebra::OrderedCommRing<A>, x, y, z: A, p: x <= y, q: y < z):
            x < z { by linarith }",
        "theorem sum<A>(inst d: Algebra::OrderedAddCommGroup<A>, x, y, a, b: A, h: a < b, k: x <= y):
            a + x < b + y = linarith();",
        "theorem translate<A>(d: Algebra::OrderedCommRing<A>, x, y, z: A, p: x <= y):
            z - y <= z - x { by linarith }",
        "theorem cancel_bound<A>(d: Algebra::OrderedAddCommGroup<A>, x, y, z: A, p: x + z <= y + z):
            x <= y { by linarith }",
        "theorem antisymmetric<A>(d: Algebra::OrderedCommRing<A>, x, y: A, p: x <= y, q: y <= x):
            x == y { by linarith }",
        "theorem double<A>(d: Algebra::OrderedAddCommGroup<A>, x, y: A, p: x < y):
            x + x <= y + y { by linarith }",
    ] {
        let ast = parse_file(theorem);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        module.extend(&ast).unwrap_or_else(|e| panic!("{theorem}: {e:?}"));
    }
}

#[test]
fn abstract_order_rejects_unproved_bounds() {
    let mut module = hierarchy();
    for target in ["y <= x", "x < y", "x == y"] {
        let source = format!(
            "theorem wrong<A>(d: Algebra::OrderedCommRing<A>, x, y: A, p: x <= y):
                {target} {{ by linarith }}"
        );
        let ast = parse_file(&source);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        let error = module.extend(&ast).unwrap_err();
        assert!(error.message.contains("linarith failed"), "{error:?}");
        assert!(module.lookup("wrong").is_none());
    }
}
