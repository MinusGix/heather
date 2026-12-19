#![forbid(unsafe_code)]

#[allow(dead_code)]
mod support;
#[path = "support/timing.rs"]
mod timing;

use heather_elab_v2::Module;
use heather_k1::Node::Const;
use heather_k1_codegen::{Value, erase_decls};
use heather_syntax_v2::parse_file;

macro_rules! corpus {
    ($name:ident) => {
        include_str!(concat!("../../k1-corpus/corpus/", stringify!($name), ".hthr"))
    };
}

const CASES: &[(&str, &str, &str, u64)] = &[
    ("control", corpus!(control), "observe(run(optimize(program), 3, initial), 1)", 3),
    ("binary", corpus!(binary), "value(encode(13))", 13),
    ("rose", corpus!(rose), "fold(Nat, Nat, |n, a: Nat| Succ(a), 0, |a, b: Nat| match a { Zero => b, Succ(_, ih) => Succ(ih) }).0(fast(plug(middle, leaf(9))))", 6),
    ("deque", corpus!(deque), "match model(run(edits, empty(Nat))) { Nil => 0, Cons(x, _) => x }", 3),
    ("tail", "fn go(n: Nat) -> Nat -> Nat {
        match n { Zero => |x: Nat| x, Succ(_, ih) => |x: Nat| ih(Succ(x)) }
    }", "go(96, 0)", 96),
    ("list", concat!(corpus!(deque), "
        fn build(n: Nat) -> List(Nat) {
            match n { Zero => Nil, Succ(k, ih) => Cons(k, ih) }
        }
        fn length(xs: List(Nat)) -> Nat -> Nat {
            match xs {
                Nil => |x: Nat| x,
                Cons(_, _) with (ih) => |x: Nat| ih(Succ(x))
            }
        }"), "length(build(80), 0)", 80),
];

fn check(i: usize, bench: bool) {
    let (name, src, call, expected) = CASES[i];
    let mut m = Module::default();
    let mut decls = vec![];
    let source = format!("{src}\nfn answer -> Nat {{ {call} }}");
    let ast = parse_file(&source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend_with(&ast, |d| decls.push(d)).unwrap();
    let e = Const(m.lookup("answer").unwrap(), vec![]).expr();
    let p = erase_decls(&decls, &e).unwrap();
    assert_eq!(support::kernel(m.env(), &e), expected.to_string());
    assert!(matches!(p.run(support::FUEL).unwrap(), Value::Nat(n) if n == expected));
    if bench {
        let dir = std::env::temp_dir().join(format!("k1-big-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let stats = timing::runtime(&dir, m.env(), &e, &p, &p.c99(), expected);
        eprintln!("{name} {stats:?}");
        std::fs::remove_dir_all(dir).unwrap();
    } else {
        support::compiled_with("gcc", p.c99(), 8192, &expected.to_string());
    }
}

#[test]
fn control() { check(0, false); }
#[test]
fn binary() { check(1, false); }
#[test]
fn rose() { check(2, false); }
#[test]
fn deque() { check(3, false); }
#[test]
fn tail() { check(4, false); }

#[test]
fn list() { check(5, false); }

#[test]
#[ignore = "release benchmark"]
fn benchmark() {
    for i in 0..CASES.len() { check(i, true); }
}
