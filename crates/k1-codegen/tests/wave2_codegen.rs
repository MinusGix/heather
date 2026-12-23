#![forbid(unsafe_code)]

mod support;
#[path = "support/timing.rs"]
mod timing;

#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, Expr, Node::Const};
use heather_k1_codegen::{Error, Value, erase, erase_decls};
use heather_syntax_v2::parse_file;

macro_rules! wave2 {
    ($($name:ident),*) => {
        const SOURCES: &[(&str, &str)] = &[$((
            stringify!($name),
            include_str!(concat!("../../k1-corpus/wave2/", stringify!($name), ".hthr")),
        )),*];

        $(
            #[test]
            fn $name() {
                check(CASES.iter().find(|c| c.name == stringify!($name)).unwrap());
            }
        )*
    };
}

// Use the corpus replay order. Each case includes the prefix through its module.
wave2!(
    bool,
    nat,
    option,
    list,
    result,
    set_ops,
    tree,
    galois,
    nucleus,
    parser_core,
    parser_combinators,
    parser_primitives,
    bit_tree
);

struct Case {
    name: &'static str,
    calls: &'static str,
    expected: &'static str,
}

const CASES: &[Case] = &[
    Case {
        name: "bool",
        calls: "fn answer -> Nat { Bool::select(Bool::xor(True, False), 7, 9) }",
        expected: "7",
    },
    Case {
        name: "nat",
        calls: "fn answer -> Nat { Nat::of_bit(True) + 19 + Nat::of_bit(False) }
                fn keep(a: 0 + 4 = 4, b: Succ(2) = Succ(2), c: 3 = 3) -> Nat { answer }
                fn certified -> Nat {
                    keep(Nat::add_left_zero(4), Nat::cong(|x: Nat| Succ(x), 2, 2, Refl()), Refl())
                }",
        expected: "20",
    },
    Case {
        name: "option",
        calls: "fn answer -> Nat { Option::unwrap_or(Option::map(Some(6), |x: Nat| Succ(x)), 9) }",
        expected: "7",
    },
    Case {
        name: "list",
        calls: "fn answer -> Nat { List::len(List::drop(List::range(8), 3)) }",
        expected: "5",
    },
    Case {
        name: "result",
        calls: "fn answer -> Nat { Result::fold(Err<Nat, Nat>(8), |x: Nat| x, |x: Nat| Succ(x)) }",
        expected: "9",
    },
    Case {
        name: "set_ops",
        calls: "fn entry -> SetBitEntry { SetBitEntry::mk(String::mk([]), String::mk([]), True, 4) }
                fn answer -> Nat { Bool::select(entry.negated, entry.implicits, 0) }",
        expected: "4",
    },
    Case {
        name: "tree",
        calls: "fn answer -> Nat {
            tree_fold(TreeAlg::mk<Nat, Nat>(|x: Nat| Succ(x), |x, y: Nat| x + y),
                      Node(Node(Leaf(2), Leaf(3)), Leaf(5)))
        }",
        expected: "13",
    },
    Case {
        name: "galois",
        calls: "fn answer -> Nat { iterate(6, |x: Nat| Succ(x), 2) }",
        expected: "8",
    },
    Case {
        name: "nucleus",
        calls: "struct Open: Sort(1) { label: Nat }
                fn rel(x, y: Open) -> Sort { Nat }
                fn meet(x, y: Open) -> Open { x }
                fn close(x: Open) -> Open { Open::mk(Succ(x.label)) }
                fn laws -> Nucleus<Open>(rel, meet, close) {
                    Nucleus::mk<Open>(|x, y: Open, h: Nat| h, |x: Open| Succ(x.label),
                              |x: Open| x.label, |x, y: Open| x.label)
                }
                fn witness(x: Open) -> NucleusLe<Open>(rel, close, x, x) { laws.infl(x) }
                fn answer -> Nat { witness(Open::mk(7)) }",
        expected: "8",
    },
    Case {
        name: "parser_core",
        calls: "fn input -> List<Nat> { [2, 4, 6] }
                theorem room: 0 <= List::len(input) { Nat::nonneg(List::len(input)) }
                fn pos -> Cursor<Nat>(input) { Cursor::mk(Refl(), 0, room) }
                fn answer -> Nat { List::len(cache(input, pos).suffix) }",
        expected: "3",
    },
    Case {
        name: "parser_combinators",
        calls: "fn input -> List<Nat> { [2, 4] }
                theorem room: 0 <= List::len(input) { Nat::nonneg(List::len(input)) }
                fn pos -> Cursor<Nat>(input) { Cursor::mk(Refl(), 0, room) }
                fn failure -> Failure<Nat>(input) { Failure::mk(pos, [8, 9], Retryable) }
                fn report(e: Failure<Nat>(input)) -> Nat {
                    match e.retry { Retryable => 0, Committed => e.at.offset + List::len(e.expected) }
                }
                fn answer -> Nat { report(committed(input, failure)) }",
        expected: "2",
    },
    Case {
        name: "parser_primitives",
        calls: "fn input -> List<Nat> { [2, 4] }
                theorem room: 0 <= List::len(input) { Nat::nonneg(List::len(input)) }
                fn pos -> Cursor<Nat>(input) { Cursor::mk(Refl(), 0, room) }
                fn answer -> Nat {
                    match fail_at<Nat, Nat>(input, pos, [7]) {
                        Ok(s) => s.value, Err(e) => List::len(e.expected)
                    }
                }
                fn complete_token -> Nat {
                    Result::unwrap_or(Parser::run_start(complete(token<Nat>(7), 8), [3]), 9)
                }",
        expected: "1",
    },
    // The module exports only theorems. Compute 2*64 + 3 by addition
    // because K1 seals multiplication. The real packing bound is erased.
    Case {
        name: "bit_tree",
        calls: "theorem small: 2 < 64 { by omega }
                theorem other: 3 < 64 { by omega }
                fn packed -> Nat { 64 + 64 + 3 }
                fn checked(p: Squash(2 * 64 + 3 < 4096)) -> Nat { packed }
                fn answer -> Nat { checked(Squash::mk(pack_lt_4096(2, 3, small, other))) }",
        expected: "131",
    },
];

fn extend(m: &mut Module, source: &str, decls: &mut Vec<Decl>) {
    let ast = parse_file(source);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend_with(&ast, |d| decls.push(d)).unwrap();
}

fn root(m: &Module, name: &str) -> Expr {
    Const(m.lookup(name).unwrap(), vec![]).expr()
}

fn load(case: &Case) -> (Module, Vec<Decl>) {
    let mut m = Module::default();
    let mut decls = vec![];
    if case.name == "certified_lookup" {
        extend(
            &mut m,
            include_str!("../../k1-corpus/wave1/certified_lookup.hthr"),
            &mut decls,
        );
    } else {
        for &(name, src) in SOURCES {
            extend(&mut m, src, &mut decls);
            if name == case.name {
                break;
            }
        }
    }
    extend(&mut m, case.calls, &mut decls);
    (m, decls)
}

fn check(case: &Case) {
    eprintln!("checking {}", case.name);
    let (m, decls) = load(case);
    let e = root(&m, "answer");
    if case.name == "nat" {
        let proof = root(&m, "certified");
        let p = erase_decls(&decls, &proof).unwrap();
        let plain = erase(m.env(), &e).unwrap();
        assert_eq!(p.ir(), plain.ir());
        assert_eq!(p.c99(), plain.c99());
    }
    if case.name == "bit_tree" || case.name.starts_with("parser") {
        assert!(matches!(erase(m.env(), &e), Err(Error::Opaque(_))));
        let p = erase_decls(&decls, &e).unwrap();
        if case.name == "bit_tree" {
            let plain = erase(m.env(), &root(&m, "packed")).unwrap();
            assert_eq!(p.ir(), plain.ir());
            assert_eq!(p.c99(), plain.c99());
        }
        assert_eq!(support::kernel(m.env(), &e), case.expected);
        let expected = case.expected.parse::<u64>().unwrap();
        assert!(matches!(p.run(support::FUEL).unwrap(), Value::Nat(n) if n == expected));
        support::compiled(p.c99(), 8192, case.expected);
        if case.name == "parser_primitives" {
            let token = root(&m, "complete_token");
            assert_eq!(support::kernel(m.env(), &token), "3");
            assert!(matches!(erase(m.env(), &token), Err(Error::Opaque(_))));
            let p = erase_decls(&decls, &token).unwrap();
            assert!(matches!(p.run(support::FUEL).unwrap(), Value::Nat(3)));
            support::compiled_with("gcc", p.c99(), 8192, "3");
        }
    } else {
        support::oracle(m.env(), e, case.expected);
    }
}

#[path = "support/benchmark.rs"]
mod benchmark;

#[test]
fn replay_audits_hidden_axioms_and_rejects_live_opaque_calls() {
    use heather_k1::Node::*;
    let opaque = |ty, body| Decl::Def {
        univ_params: 0,
        ty,
        body,
        reducible: false,
    };
    let live = opaque(Nat.expr(), Zero.expr());
    assert_eq!(
        erase_decls(&[live], &Const(0, vec![]).expr()).unwrap_err(),
        Error::Opaque(0)
    );
    // A contradiction does not license unfolding an opaque function.
    let empty = Empty(heather_k1::LevelExpr::zero()).expr();
    let id = opaque(
        Pi(empty.clone(), empty.clone()).expr(),
        Lam(empty.clone(), Var(0).expr()).expr(),
    );
    let motive = Lam(empty.clone(), Nat.expr()).expr();
    let evidence = Const(0, vec![]).expr().app(Var(0).expr());
    let absurd = Lam(empty, ElimEmpty(motive, evidence).expr()).expr();
    assert_eq!(erase_decls(&[id], &absurd).unwrap_err(), Error::Opaque(0));

    let eq = Id(Nat.expr(), Zero.expr(), Zero.expr()).expr();
    let axiom = Decl::Axiom {
        univ_params: 0,
        ty: eq.clone(),
    };
    let proof = opaque(eq, Const(0, vec![]).expr());
    assert_eq!(
        erase_decls(&[axiom, proof], &Const(1, vec![]).expr()).unwrap_err(),
        Error::Axiom(0)
    );
}
