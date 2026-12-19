use heather_elab_v2::{Module, elaborate};
use heather_k1::wire;
use heather_syntax_v2::parse_file;

#[test]
fn rewriting_a_function_preserves_the_local_argument() {
    let src = "
        axiom f: Nat -> Nat;
        axiom g: Nat -> Nat;
        theorem pointwise(p: f == g, x: Nat): f(x) == g(x) = by { simp(p) };
    ";
    let mut decls = vec![];
    Module::default()
        .extend_with(&parse_file(src), |d| decls.push(d))
        .unwrap();
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        3
    );
}

#[test]
fn failures_locate_the_call_or_rule_and_preserve_the_prefix() {
    let mut m =
        elaborate("axiom a: Nat; axiom b: Nat; axiom ab: a == b; axiom ba: b == a;").unwrap();
    for (call, span, reason) in [
        ("by { simp() }", "by { simp() }", "could not prove"),
        ("by { simp(a) }", "a", "equality rewrite rule"),
        ("by { simp(ab, ba) }", "by { simp(ab, ba) }", "budget"),
        ("by { simp(nope) }", "nope", "unknown"),
    ] {
        let src = format!("theorem result: a == b = {call};");
        let e = m.extend(&parse_file(&src)).unwrap_err();
        assert_eq!(&src.as_str()[e.span], span, "{e:?}");
        assert!(e.message.contains(reason), "{e:?}");
        assert_eq!(e.is_resource_error(), reason == "budget");
        assert!(m.lookup("result").is_none());
    }
    m.extend(&parse_file("theorem result: a == b = by { simp(ab) };"))
        .unwrap();
}
