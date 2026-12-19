#![forbid(unsafe_code)]
use heather_k1::{
    CtorDecl, Decl, Env, Expr, FieldDecl::*, IndBlock, IndDecl, Kind, LevelExpr as L, Node::*,
};
use heather_k1_codegen::{Error, Value, erase};
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

const FUEL: u64 = 50_000_000;
fn n(i: u64) -> Expr {
    NatLit(i).expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn rec(i: u32) -> Expr {
    Const(i, vec![L::zero()]).expr()
}
fn lam(t: Expr, b: Expr) -> Expr {
    Lam(t, b).expr()
}
fn fun(b: Expr) -> Expr {
    lam(Nat.expr(), b)
}
fn succ(x: Expr) -> Expr {
    Succ(x).expr()
}
fn iter(b: Expr, s: Expr, x: Expr) -> Expr {
    ElimNat(fun(Nat.expr()), b, fun(fun(s)), x).expr()
}

fn define(env: &mut Env, body: Expr) -> Expr {
    let ty = env.infer(0, &body, FUEL).unwrap();
    c(env
        .add(
            &Decl::Def {
                univ_params: 0,
                ty,
                body,
                reducible: true,
            },
            FUEL,
        )
        .unwrap()
        .start)
}

// Observe only after WHNF at each demanded node. Fixtures use Nat fields,
// direct recursive children and evidence. Infer closed field arguments
// independently of the lowering pass, including instantiated parameters.
fn kernel(env: &Env, e: &Expr) -> String {
    let w = env.whnf(0, e, FUEL).unwrap();
    match &*w {
        NatLit(i) => i.to_string(),
        Zero => "0".into(),
        Succ(x) => (kernel(env, x).parse::<u64>().unwrap() + 1).to_string(),
        Triv(_) => "()".into(),
        Pair(_, x, y) => format!("({},{})", kernel(env, x), kernel(env, y)),
        _ => {
            let (h, args) = w.spine();
            let Const(i, _) = **h else { panic!("{w:?}") };
            let Kind::Ctor {
                minor, ref fields, ..
            } = env.decl(i).unwrap().kind
            else {
                panic!()
            };
            let xs = fields
                .iter()
                .zip(&args[args.len() - fields.len()..])
                .filter(|(_, x)| {
                    let ty = env.infer(0, x, FUEL).unwrap();
                    !matches!(
                        *env.whnf(0, &ty, FUEL).unwrap(),
                        Id(..) | SEq(..) | Squash(_)
                    )
                })
                .map(|(_, x)| kernel(env, x))
                .collect::<Vec<_>>();
            format!("{minor}[{}]", xs.join(","))
        }
    }
}

fn observe(x: &Value<'_>) -> String {
    match x {
        Value::Unit => "()".into(),
        Value::Pair(xs) => format!("({},{})", observe(&xs[0]), observe(&xs[1])),
        Value::Nat(i) => i.to_string(),
        Value::Data(tag, xs, _) => format!(
            "{tag}[{}]",
            xs.iter().map(observe).collect::<Vec<_>>().join(",")
        ),
        _ => panic!("{x:?}"),
    }
}

const DRIVER: &str = r#"
#include "runtime.h"
Value k1_run(Arena *);
#include <stdio.h>
#include <inttypes.h>
static void show(Value x) {
    if (x.kind == UNIT) printf("()");
    else if (x.kind == NAT) printf("%" PRIu64, x.number);
    else if (x.kind == PAIR) {
        putchar('('); show(x.items[0].value); putchar(','); show(x.items[1].value); putchar(')');
    } else if (x.kind == DATA) {
        printf("%" PRIu64 "[", x.number);
        for (size_t i = 0; i < x.length; ++i) {
            if (i) putchar(',');
            show(x.items[i].value);
        }
        putchar(']');
    } else printf("unexpected");
}
int main(void) {
    static Slot slots[8192];
    Arena arena = {slots, CAPACITY, OK};
    Value result = k1_run(&arena);
    if (arena.fault) printf("fault %d", arena.fault);
    else show(result);
    return 0;
}
"#;

fn compiled(src: String, capacity: usize, expected: &str) {
    let Some(cc) = ["cc", "gcc", "clang"]
        .into_iter()
        .find(|cc| Command::new(cc).arg("--version").output().is_ok())
    else {
        eprintln!("no C compiler, skipping C oracle");
        return;
    };
    static ID: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "k1-{}-{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("test.c"), DRIVER).unwrap();
    fs::write(dir.join("runtime.h"), include_str!("../src/runtime.h")).unwrap();
    fs::write(dir.join("program.c"), src).unwrap();
    assert!(
        Command::new(cc)
            .current_dir(&dir)
            .args([
                "-std=c99",
                "-ffreestanding",
                "-fno-builtin",
                "-nostdlib",
                "-c",
                "-Wall",
                "-Wextra",
                "-Werror",
                "program.c"
            ])
            .status()
            .unwrap()
            .success()
    );
    match Command::new("nm")
        .current_dir(&dir)
        .args(["-g", "program.o"])
        .output()
    {
        Ok(out) => {
            assert!(out.status.success());
            let symbols = String::from_utf8(out.stdout).unwrap();
            assert_eq!(
                symbols.split_whitespace().skip(1).collect::<Vec<_>>(),
                ["T", "k1_run"],
                "{symbols}"
            );
            eprintln!("nm -g program.o: {}", symbols.trim());
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => eprintln!("nm unavailable"),
        Err(e) => panic!("{e}"),
    }
    let mut hosted = Command::new(cc);
    hosted
        .current_dir(&dir)
        .args(["-std=c99", "-Wall", "-Wextra", "-Werror", "test.c"]);
    let sanitize = std::env::var_os("K1_SANITIZE").is_some();
    if sanitize {
        // Instrument both translation units. Keep the freestanding object check above.
        hosted.args([
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-no-pie",
            "program.c",
        ]);
    } else {
        hosted.arg("program.o");
    }
    assert!(
        hosted
            .args(["-o", "test"])
            .arg(format!("-DCAPACITY={capacity}"))
            .status()
            .unwrap()
            .success()
    );
    let out = Command::new(dir.join("test")).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    if sanitize {
        assert!(
            out.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}

fn oracle(env: &Env, e: Expr, expected: &str) {
    assert_eq!(kernel(env, &e), expected);
    let p = erase(env, &e).unwrap();
    assert_eq!(observe(&p.run(FUEL).unwrap()), expected);
    compiled(p.c99(), 8192, expected);
}

#[test]
fn arithmetic() {
    let env = &mut Env::default();
    let add = define(env, fun(fun(iter(v(1), succ(v(0)), v(0)))));
    let mul = define(env, fun(fun(iter(n(0), add.apps([v(3), v(0)]), v(0)))));
    let sub = define(env, fun(fun(iter(v(1), iter(n(0), v(1), v(0)), v(0)))));
    let fact = define(env, fun(iter(n(1), mul.apps([v(0), succ(v(1))]), v(0))));
    for (f, a, b, out) in [
        (&add, 4, 3, "7"),
        (&mul, 3, 4, "12"),
        (&sub, 5, 2, "3"),
        (&sub, 2, 4, "0"),
    ] {
        oracle(env, f.apps([n(a), n(b)]), out);
    }
    for (i, out) in [(0, "1"), (3, "6"), (4, "24")] {
        oracle(env, fact.app(n(i)), out)
    }
    let arrow = Pi(Nat.expr(), Nat.expr()).expr();
    oracle(env, lam(arrow, v(0).app(n(7))).app(add.app(n(2))), "9");
}

fn block(params: Vec<Expr>, ctors: Vec<Vec<heather_k1::FieldDecl>>) -> Env {
    let mut env = Env::default();
    add_block(&mut env, params, ctors);
    env
}

fn add_block(env: &mut Env, params: Vec<Expr>, ctors: Vec<Vec<heather_k1::FieldDecl>>) {
    let ctors = ctors
        .into_iter()
        .map(|fields| CtorDecl {
            fields,
            result_indices: vec![],
        })
        .collect();
    env.add(
        &Decl::IndBlock(IndBlock {
            univ_params: 0,
            params,
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors,
            }],
        }),
        FUEL,
    )
    .unwrap();
}
fn generic() -> Vec<Expr> {
    vec![Sort(L::zero()).expr()]
}

#[test]
fn option_and_bool() {
    let env = block(generic(), vec![vec![], vec![Plain(v(0))]]);
    let opt = c(0).app(Nat.expr());
    let get = lam(
        opt.clone(),
        rec(3).apps([
            Nat.expr(),
            lam(opt, Nat.expr()),
            n(42),
            fun(succ(v(0))),
            v(0),
        ]),
    );
    oracle(&env, get.app(c(1).app(Nat.expr())), "42");
    oracle(&env, get.app(c(2).apps([Nat.expr(), n(6)])), "7");

    let env = block(vec![], vec![vec![], vec![]]);
    let not = lam(c(0), rec(3).apps([lam(c(0), c(0)), c(2), c(1), v(0)]));
    let and = lam(
        c(0),
        lam(c(0), rec(3).apps([lam(c(0), c(0)), c(1), v(0), v(1)])),
    );
    for a in 1..=2 {
        for b in 1..=2 {
            oracle(
                &env,
                not.app(and.apps([c(a), c(b)])),
                if a == 2 && b == 2 { "1[]" } else { "2[]" },
            );
        }
    }
}

fn list() -> Expr {
    c(0).app(Nat.expr())
}
fn cons(x: Expr, xs: Expr) -> Expr {
    c(2).apps([Nat.expr(), x, xs])
}
fn nil() -> Expr {
    c(1).app(Nat.expr())
}
fn fold(t: Expr, base: Expr, step: Expr, xs: Expr) -> Expr {
    rec(3).apps([
        Nat.expr(),
        lam(list(), t.clone()),
        base,
        fun(lam(list(), lam(t, step))),
        xs,
    ])
}

// Build deep values with a shallow term so the guard is exercised at run time.
fn chain(ty: Expr, base: Expr, next: Expr, count: u64) -> Expr {
    ElimNat(fun(ty.clone()), base, fun(lam(ty, next)), n(count)).expr()
}

fn depth_fault(env: &Env, e: Expr) {
    let p = erase(env, &e).unwrap();
    assert!(matches!(p.run(FUEL), Err(Error::DepthLimit)));
    compiled(p.c99(), 8192, "fault 4");
}

#[test]
fn closure_depth() {
    let env = Env::default();
    let run = |count| {
        chain(
            Pi(Nat.expr(), Nat.expr()).expr(),
            fun(v(0)),
            fun(succ(v(1).app(v(0)))),
            count,
        )
        .app(n(0))
    };
    oracle(&env, run(16), "16");
    depth_fault(&env, run(512));
    // Destroying the captured environments after a fault must also be bounded.
    assert!(matches!(
        erase(&env, &run(50_000)).unwrap().run(FUEL),
        Err(Error::DepthLimit)
    ));
}

#[test]
fn fold_depth() {
    let env = block(
        generic(),
        vec![
            vec![],
            vec![
                Plain(v(0)),
                Rec {
                    member: 0,
                    tele: vec![],
                    indices: vec![],
                },
            ],
        ],
    );
    let length = |count| {
        fold(
            Nat.expr(),
            n(0),
            succ(v(0)),
            chain(list(), nil(), cons(v(1), v(0)), count),
        )
    };
    oracle(&env, length(16), "16");
    depth_fault(&env, length(512));
}

#[test]
fn lists() {
    let env = &mut block(
        generic(),
        vec![
            vec![],
            vec![
                Plain(v(0)),
                Rec {
                    member: 0,
                    tele: vec![],
                    indices: vec![],
                },
            ],
        ],
    );
    let length = define(
        env,
        lam(list(), fold(Nat.expr(), Zero.expr(), succ(v(0)), v(0))),
    );
    let append = define(
        env,
        lam(
            list(),
            lam(list(), fold(list(), v(0), cons(v(2), v(0)), v(1))),
        ),
    );
    let snoc = append.apps([v(0), cons(v(2), nil())]);
    let reverse = define(env, lam(list(), fold(list(), nil(), snoc, v(0))));
    let xs = cons(n(1), cons(n(2), nil()));
    let ys = cons(n(3), nil());
    let zs = append.apps([xs, ys]);
    oracle(env, length.app(zs.clone()), "3");
    oracle(env, zs.clone(), "3[1,3[2,3[3,2[]]]]");
    oracle(env, reverse.app(zs), "3[3,3[2,3[1,2[]]]]");
    oracle(env, reverse.app(nil()), "2[]");
}

#[test]
fn evidence_and_pairs() {
    let path = Id(Nat.expr(), n(0), n(0)).expr();
    let proof = Refl(Nat.expr(), n(0)).expr();
    let env = block(vec![], vec![vec![Plain(path.clone()), Plain(Nat.expr())]]);
    let pack = c(1).apps([proof.clone(), n(8)]);
    oracle(&env, pack.clone(), "1[8]");
    let step = lam(path.clone(), fun(succ(v(0))));
    oracle(&env, rec(2).apps([lam(c(0), Nat.expr()), step, pack]), "9");
    let pair = Pair(Sigma(path.clone(), Nat.expr()).expr(), proof.clone(), n(7)).expr();
    oracle(&env, Snd(pair).expr(), "7");
    let pair = Pair(Sigma(Nat.expr(), Nat.expr()).expr(), n(5), n(6)).expr();
    oracle(&env, Fst(pair).expr(), "5");
    let motive = fun(lam(Id(Nat.expr(), n(0), v(0)).expr(), Nat.expr()));
    oracle(&env, J(motive.clone(), n(3), proof).expr(), "3");
    let open = lam(path, J(motive, n(3), v(0)).expr());
    assert!(matches!(
        erase(&env, &open),
        Err(Error::Unsupported("open J"))
    ));
    oracle(&env, Triv(L::zero()).expr(), "()");
    let id = lam(Sort(L::zero()).expr(), lam(v(0), v(0)));
    oracle(&env, id.apps([Nat.expr(), n(11)]), "11");
}

#[test]
fn interleaved_evidence() {
    let env = &mut Env::default();
    let id = define(env, Id(Nat.expr(), n(0), n(0)).expr());
    let eq = define(env, SEq(Nat.expr(), n(1), n(1)).expr());
    let sq = define(env, Squash(Nat.expr()).expr());
    let refl = Refl(Nat.expr(), n(0)).expr();
    let strict = SRefl(Nat.expr(), n(1)).expr();
    let witness = MkSquash(Nat.expr(), n(9)).expr();
    add_block(
        env,
        vec![],
        vec![
            vec![],
            vec![
                Plain(Nat.expr()),
                Plain(id.clone()),
                Plain(Nat.expr()),
                Plain(eq.clone()),
                Plain(sq.clone()),
                Rec {
                    member: 0,
                    tele: vec![],
                    indices: vec![],
                },
            ],
        ],
    );
    let node = |x, y, t| c(5).apps([n(x), refl.clone(), n(y), strict.clone(), witness.clone(), t]);
    let tree = node(2, 3, node(5, 7, c(4)));
    oracle(env, tree.clone(), "2[2,3,2[5,7,1[]]]");
    let add = define(env, fun(fun(iter(v(1), succ(v(0)), v(0)))));
    // x, id, y, eq, squash, tail, ih. The recursive child moves from slot 5 to 2.
    let sum = add.apps([v(6), add.apps([v(4), v(0)])]);
    let step = fun(lam(
        id.clone(),
        fun(lam(eq.clone(), lam(sq.clone(), lam(c(3), fun(sum))))),
    ));
    oracle(
        env,
        rec(6).apps([lam(c(3), Nat.expr()), n(0), step, tree]),
        "17",
    );

    // Return two closures across erased binders and distinguish all three live locals.
    let pair = |a, b| Pair(Sigma(Nat.expr(), Nat.expr()).expr(), a, b).expr();
    let body = pair(v(5), add.apps([v(3), v(0)]));
    let capture = fun(lam(id, fun(lam(eq, lam(sq, fun(body))))));
    oracle(
        env,
        capture.apps([n(11), refl, n(20), strict, witness, n(3)]),
        "(11,23)",
    );
}

#[test]
fn faults() {
    let mut env = Env::default();
    assert!(matches!(
        erase(&env, &v(0)),
        Err(Error::Kernel(heather_k1::Error::Unbound(0)))
    ));
    env.add(
        &Decl::Axiom {
            univ_params: 0,
            ty: Nat.expr(),
        },
        FUEL,
    )
    .unwrap();
    assert_eq!(
        erase(&env, &MkSquash(Nat.expr(), c(0)).expr()).unwrap_err(),
        Error::Axiom(0)
    );
    let p = erase(&env, &succ(n(u64::MAX))).unwrap();
    assert!(matches!(p.run(FUEL), Err(Error::Overflow)));
    compiled(p.c99(), 8192, "fault 2");
    compiled(
        erase(&env, &fun(v(0)).app(n(1))).unwrap().c99(),
        0,
        "fault 1",
    );
}

// Even = Z | ES Odd; Odd = OS Even. All three minors share a table.
#[test]
fn mutual() {
    let mut env = Env::default();
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let child = |member| Rec {
        member,
        tele: vec![],
        indices: vec![],
    };
    let member = |ctors| IndDecl {
        indices: vec![],
        sort: L::zero(),
        ctors,
    };
    env.add(
        &Decl::IndBlock(IndBlock {
            univ_params: 0,
            params: vec![],
            members: vec![
                member(vec![ctor(vec![]), ctor(vec![child(1)])]),
                member(vec![ctor(vec![child(0)])]),
            ],
        }),
        FUEL,
    )
    .unwrap();
    let even = c(3).app(c(4).app(c(2)));
    let depth = rec(5).apps([
        lam(c(0), Nat.expr()),
        lam(c(1), Nat.expr()),
        n(0),
        lam(c(1), fun(succ(v(0)))),
        lam(c(0), fun(succ(v(0)))),
        even,
    ]);
    oracle(&env, depth, "2");
}

#[test]
fn static_arguments() {
    let mut env = Env::default();
    let sq = Squash(Nat.expr()).expr();
    let wrap = |x| MkSquash(Nat.expr(), x).expr();
    let witness = ElimSquash(
        lam(sq.clone(), Nat.expr()),
        fun(wrap(v(0))),
        wrap(succ(n(u64::MAX))),
    )
    .expr();
    let f = lam(sq, fun(succ(v(0))));
    oracle(&env, f.apps([witness, n(6)]), "7");

    let body = lam(Sort(L::param(0)).expr(), lam(v(0), v(0)));
    env.add(
        &Decl::Def {
            ty: env.infer(1, &body, FUEL).unwrap(),
            univ_params: 1,
            body,
            reducible: true,
        },
        FUEL,
    )
    .unwrap();
    oracle(
        &env,
        Const(0, vec![L::zero()]).expr().apps([Nat.expr(), n(42)]),
        "42",
    );
}

#[test]
fn unsupported() {
    let mut env = Env::default();
    env.add(
        &Decl::Def {
            univ_params: 0,
            ty: Nat.expr(),
            body: n(0),
            reducible: false,
        },
        FUEL,
    )
    .unwrap();
    assert_eq!(erase(&env, &c(0)).unwrap_err(), Error::Opaque(0));
    env.add(
        &Decl::CoInd(heather_k1::CoIndDecl {
            univ_params: 0,
            params: vec![],
            indices: vec![],
            sort: L::zero(),
            fields: vec![Plain(Nat.expr())],
        }),
        FUEL,
    )
    .unwrap();
    assert!(matches!(
        erase(&env, &c(1)).unwrap().ir(),
        heather_k1_codegen::Ir::Unit
    ));

    let env = block(vec![], vec![vec![], vec![]]);
    let dynamic = Const(3, vec![L::constant(1)]).expr().apps([
        lam(c(0), Sort(L::zero()).expr()),
        Nat.expr(),
        Squash(Nat.expr()).expr(),
        v(0),
    ]);
    let f = lam(c(0), lam(dynamic, v(0)));
    assert_eq!(
        erase(&env, &f).unwrap_err(),
        Error::Unsupported("dynamic type")
    );
}

// Indexed n has a constructor (k : Nat) (p : k = k) : Indexed (Succ k).
#[test]
fn indexed() {
    let mut env = Env::default();
    let path = Id(Nat.expr(), v(0), v(0)).expr();
    let ctor = CtorDecl {
        fields: vec![Plain(Nat.expr()), Plain(path.clone())],
        result_indices: vec![succ(v(1))],
    };
    let family = IndDecl {
        indices: vec![Nat.expr()],
        sort: L::zero(),
        ctors: vec![ctor],
    };
    env.add(
        &Decl::IndBlock(IndBlock {
            params: vec![],
            members: vec![family],
            univ_params: 0,
        }),
        FUEL,
    )
    .unwrap();
    let motive = fun(lam(c(0).app(v(0)), Nat.expr()));
    let step = fun(lam(path, succ(v(1))));
    let k = succ(n(4));
    let target = c(1).apps([k.clone(), Refl(Nat.expr(), k.clone()).expr()]);
    oracle(&env, rec(2).apps([motive, step, succ(k), target]), "6");
}

#[test]
fn streams() {
    let env = &mut Env::default();
    env.add(
        &Decl::CoInd(heather_k1::CoIndDecl {
            univ_params: 0,
            params: generic(),
            indices: vec![],
            sort: L::zero(),
            fields: vec![
                Plain(v(0)),
                Rec {
                    member: 0,
                    tele: vec![],
                    indices: vec![],
                },
            ],
        }),
        FUEL,
    )
    .unwrap();
    let stream = c(0).app(Nat.expr());
    let head = c(1).app(Nat.expr());
    let tail = c(2).app(Nat.expr());
    let build = rec(3).app(Nat.expr());
    let nats = define(
        env,
        fun(build.apps([Nat.expr(), fun(v(0)), fun(succ(v(0))), v(0)])),
    );
    let nth = define(
        env,
        fun(lam(
            stream.clone(),
            head.app(
                ElimNat(
                    fun(stream.clone()),
                    v(0),
                    fun(lam(stream.clone(), tail.app(v(0)))),
                    v(1),
                )
                .expr(),
            ),
        )),
    );
    let map = define(
        env,
        lam(
            Pi(Nat.expr(), Nat.expr()).expr(),
            lam(
                stream.clone(),
                build.apps([
                    stream.clone(),
                    lam(stream.clone(), v(2).app(head.app(v(0)))),
                    lam(stream.clone(), tail.app(v(0))),
                    v(0),
                ]),
            ),
        ),
    );
    let xs = nats.app(n(5));
    oracle(env, head.app(xs.clone()), "5");
    oracle(env, head.app(tail.app(xs.clone())), "6");
    oracle(env, nth.apps([n(12), xs.clone()]), "17");
    oracle(
        env,
        nth.apps([n(8), map.apps([fun(succ(succ(v(0)))), xs])]),
        "15",
    );
    let mapped = |count| {
        head.app(chain(
            stream.clone(),
            nats.app(n(5)),
            map.apps([fun(succ(v(0))), v(0)]),
            count,
        ))
    };
    oracle(env, mapped(8), "13");
    depth_fault(env, mapped(512));

    // Fibonacci stream with state (a,b) and transition (b,a+b).
    let state = Sigma(Nat.expr(), Nat.expr()).expr();
    let pair = |a, b| Pair(state.clone(), a, b).expr();
    let a = Fst(v(0)).expr();
    let b = Snd(v(0)).expr();
    let next = pair(b.clone(), iter(a.clone(), succ(v(0)), b));
    let fib = build.apps([
        state.clone(),
        lam(state.clone(), a),
        lam(state.clone(), next),
        pair(n(0), n(1)),
    ]);
    oracle(env, nth.apps([n(12), fib]), "144");

    // Evaluating the expression that produces the unused tail step would overflow.
    let bad = fun(fun(v(0))).app(succ(n(u64::MAX)));
    let lazy = build.apps([Nat.expr(), fun(v(0)), bad, n(7)]);
    oracle(env, head.app(lazy.clone()), "7");
    let forced = erase(env, &tail.app(lazy)).unwrap();
    assert!(matches!(forced.run(FUEL), Err(Error::Overflow)));
    compiled(forced.c99(), 8192, "fault 2");
}

#[test]
fn indexed_branching_stream() {
    let env = &mut Env::default();
    env.add(
        &Decl::CoInd(heather_k1::CoIndDecl {
            univ_params: 0,
            params: vec![],
            indices: vec![Nat.expr()],
            sort: L::zero(),
            fields: vec![
                Plain(Nat.expr()),
                Rec {
                    member: 0,
                    tele: vec![Nat.expr()],
                    indices: vec![succ(v(1))],
                },
                Plain(Nat.expr()),
            ],
        }),
        FUEL,
    )
    .unwrap();
    let tree = rec(4).apps([
        fun(Nat.expr()),
        fun(fun(v(1))),
        fun(fun(fun(v(0)))),
        fun(fun(v(0))),
        n(4),
        n(8),
    ]);
    let (builder, args) = tree.spine();
    let partial = builder.apps(args[..args.len() - 1].iter().cloned());
    assert_eq!(
        erase(env, &partial).unwrap_err(),
        Error::Unsupported("partial corecursor")
    );
    let child = c(2).apps([n(4), tree, n(23)]);
    oracle(env, c(1).apps([n(5), child.clone()]), "5");
    oracle(env, c(3).apps([n(5), child]), "23");
}

mod corpus;
