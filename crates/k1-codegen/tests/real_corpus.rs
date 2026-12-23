#![forbid(unsafe_code)]

mod support;
#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{
    Decl, Expr,
    Node::{Const, Lam},
};
use heather_k1_codegen::{Value, erase};
use heather_syntax_v2::parse_file;
use support::oracle;

fn module(src: &str, calls: &str) -> Module {
    let mut m = Module::default();
    m.extend(&parse_file(src)).unwrap();
    m.extend(&parse_file(calls)).unwrap();
    m
}

fn root(m: &Module, name: &str) -> Expr {
    Const(m.lookup(name).unwrap(), vec![]).expr()
}

#[test]
fn nat_arith() {
    // Theorems become opaque in Env. Capture the actual checked proof
    // at commit time without weakening codegen's opaque dependency audit.
    let ast = parse_file(include_str!("../../k1-corpus/corpus/nat_arith.hthr"));
    let mut m = Module::default();
    let mut roots = ast.roots.iter();
    let mut proof = None;
    m.extend_with(&ast, |decl| {
        let id = *roots.next().unwrap();
        if let heather_syntax_v2::Item::Theorem(h, ..) = &ast[id].kind.item
            && ast[h.name.kind] == "saturates"
            && let Decl::Def { ty, body, .. } = decl
        {
            proof = Some((ty, body));
        }
    })
    .unwrap();
    m.extend(&parse_file(
        "fn result -> Nat { sub(mul(3, 4), add(1, 2)) }",
    ))
    .unwrap();
    let result = root(&m, "result");
    let (ty, body) = proof.unwrap();
    let certified = Lam(ty, result.clone()).expr().app(body);
    assert_eq!(
        erase(m.env(), &result).unwrap().c99(),
        erase(m.env(), &certified).unwrap().c99()
    );
    oracle(m.env(), certified, "9");
}

#[test]
fn list_option() {
    let m = module(
        include_str!("../../k1-corpus/corpus/list_option.hthr"),
        "fn result -> Option(Pair(Nat, List(Nat))) { uncons(reverse(Cons(1, Cons(2, Nil)))) }",
    );
    oracle(m.env(), root(&m, "result"), "3[3[2,3[1,2[]]]]");
}

#[test]
fn ripple() {
    let m = module(
        include_str!("../../k1-corpus/corpus/ripple.hthr"),
        "fn result -> BitVec(2) { add(repeat_bit(2, True), Cons(1, True, repeat_bit(1, False))) }
         fn borrow -> BitVec(2) { sub(repeat_bit(2, False), Cons(1, True, repeat_bit(1, False))) }",
    );
    oracle(m.env(), root(&m, "result"), "2[1,1[],2[0,1[],1[]]]");
    oracle(m.env(), root(&m, "borrow"), "2[1,2[],2[0,2[],1[]]]");
}

#[test]
fn isort() {
    let m = module(
        include_str!("../../k1-corpus/corpus/isort.hthr"),
        "fn result -> List { isort(sample) }",
    );
    oracle(m.env(), root(&m, "result"), "2[0,2[1,2[2,2[3,2[3,1[]]]]]]");
}

#[test]
fn binary() {
    let m = module(
        include_str!("../../k1-corpus/corpus/binary.hthr"),
        "fn certified -> Code(13) { Code::mk(sum(count(5), count(8)), Refl()) }
         fn result -> Nat { value(certified.bits) }",
    );
    // encode reaches opaque equality theorems via digitStep. Exercise the
    // independent counting implementation without bypassing the audit.
    assert_eq!(
        erase(m.env(), &root(&m, "encode")).unwrap_err(),
        heather_k1_codegen::Error::Opaque(m.lookup("doubleEq").unwrap())
    );
    let code = erase(m.env(), &root(&m, "certified")).unwrap();
    let v = code.run(support::FUEL).unwrap();
    assert!(matches!(&v, Value::Data(_, xs, _) if xs.len() == 1), "{v:?}");
    oracle(m.env(), root(&m, "result"), "13");
}
