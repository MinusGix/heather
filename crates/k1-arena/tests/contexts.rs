#![forbid(unsafe_code)]
//! The type of an open term, and the value of an open call, are remembered from the innermost variable on that they
//! mention (`docs/kernel/k1-fast-kernel-design.md`, section 6). Each test has the same
//! term in two places where its variables have different types. A claim with one of the
//! two types wrong would be accepted if the type from the other place were used. So the
//! false claims come first.
mod build;
use build::*;
use k1::{CtorDecl, Decl, Env, Error, Expr, FieldDecl::Plain, Fuel, IndBlock, IndDecl, LevelExpr as L, Node::*};
use k1_arena::Arena;

fn unit(l: L) -> Expr { Unit(l).expr() }
fn pair_of(a: &Expr, b: Expr) -> Expr { Sigma(a.clone(), b).expr() }
fn fst(p: Expr) -> Expr { Fst(p).expr() }
fn id(t: &Expr, x: Expr) -> Expr { Id(t.clone(), x.clone(), x).expr() }
fn refl(t: &Expr, x: Expr) -> Expr { Refl(t.clone(), x).expr() }
fn up(e: &Expr, n: usize) -> Expr { Fuel::new(GAS).shift(e, n, 0).unwrap() }
fn many(n: usize, bind: fn(Expr, Expr) -> Expr, e: Expr) -> Expr { (0..n).fold(e, |e, _| bind(nat(), e)) }

/// Both kernels say the same, and the fast one with and without doubts.
#[track_caller]
fn says(decls: &[Decl], accepted: bool) { k1::nesting::deep(|| compare(decls, accepted)) }
fn compare(decls: &[Decl], accepted: bool) {
    let mut small = Env::default();
    let mut dbs = [None, Some(Default::default())].map(|doubts| { let mut db = Arena::new(true); db.doubts = doubts; db });
    for (i, d) in decls.iter().enumerate() {
        let last = i + 1 == decls.len();
        let want = if last && !accepted { Some(Error::Mismatch) } else { None };
        assert_eq!(small.add(d, GAS).err(), want, "the small kernel, {i}");
        for db in &mut dbs {
            assert_eq!(insert(db, d, GAS).err(), want, "the fast kernel, {i}");
            // What an error leaves behind has no say in the next declaration.
            if want.is_some() { assert_eq!(insert(db, &def(nat(), lit(1)), GAS), Ok(small.len() as u32..small.len() as u32 + 1)); }
        }
    }
}
/// How far out: around 64, where the bits of a node end, and well past it.
const PLACES: [usize; 17] = [0, 1, 2, 31, 60, 61, 62, 63, 64, 65, 66, 100, 126, 127, 128, 129, 140];
/// Two types each, for the variable in the first place and in the second.
fn types() -> Vec<(Expr, Expr)> {
    vec![(nat(), unit(L::zero())), (unit(L::zero()), nat()),
        // Nothing but a universe.
        (unit(L::zero()), unit(L::constant(1))), (unit(L::constant(1)), unit(L::zero())),
        (Sort(L::zero()).expr(), Sort(L::constant(1)).expr())]
}
/// `(λ p: A × ℕ. λ … . at(p), λ p: B × ℕ. λ … . at(p))` with `k` more binders each, where
/// the claim says `at(p)` has the type `said`.
fn two(k: usize, [(a, said_a), (b, said_b)]: [(&Expr, &Expr); 2], at: &dyn Fn(Expr) -> Expr) -> Decl {
    let place = |t: &Expr, said: &Expr| {
        let p = pair_of(t, nat());
        (pi(p.clone(), many(k, pi, said.clone())), lam(p, many(k, lam, at(v(k as u32)))))
    };
    let ((ta, x), (tb, y)) = (place(a, said_a), place(b, said_b));
    let ty = pair_of(&ta, tb);
    def(ty.clone(), Pair(ty, x, y).expr())
}

#[test]
fn one_term_under_two_variables() {
    for (a, b) in &types() {
        for k in PLACES {
            says(&[two(k, [(a, a), (b, a)], &fst)], false);
            says(&[two(k, [(a, b), (b, b)], &fst)], false);
            says(&[two(k, [(a, a), (b, b)], &fst)], true);
        }
    }
}

/// The same where the kernel infers the type of the whole function, and with a `let`.
#[test]
fn one_term_under_two_variables_without_a_claim() {
    for (a, b) in &types() {
        for k in PLACES {
            // An equation of the function with itself asks for its type.
            let f = |t: &Expr| lam(pair_of(t, nat()), many(k, lam, fst(v(k as u32))));
            let ty = |t: &Expr, said: &Expr| pi(pair_of(t, nat()), many(k, pi, said.clone()));
            let both = |said: &Expr| {
                let (x, y) = (id(&ty(a, a), f(a)), id(&ty(b, said), f(b)));
                let all = pair_of(&x, y);
                def(all.clone(), Pair(all, refl(&ty(a, a), f(a)), refl(&ty(b, said), f(b))).expr())
            };
            says(&[both(a)], false);
            says(&[both(b)], true);
            // let p = q; λ … . fst(p), for q: A × ℕ and for q: B × ℕ.
            let part = |t: &Expr, said: &Expr| {
                let q = pair_of(t, nat());
                (pi(q.clone(), many(k, pi, said.clone())), lam(q.clone(), App(f(t), v(0)).expr()))
            };
            let lets = |said: &Expr| {
                let ((ta, x), (tb, y)) = (part(a, a), part(b, said));
                let ty = pair_of(&ta, tb);
                def(ty.clone(), Pair(ty, x, y).expr())
            };
            says(&[lets(a)], false);
            says(&[lets(b)], true);
        }
    }
}

/// `f(p)` and `f(q)`, where `f` is the same in both places, and `p` isn't. One of the
/// two variables of the term is near and the other far, in both orders.
#[test]
fn a_near_variable_and_a_far_one() {
    // λ (T: ℕ → Type) (f: Π n, T n → T n) … (x: T(0)). f 0 x, and with x: T(1).
    for k in PLACES {
        for more in [0, 1, 63, 64] {
            let family = pi(nat(), Sort(L::zero()).expr());
            let fun = pi(nat(), pi(App(v(1), v(0)).expr(), App(v(2), v(1)).expr()));
            // Inside: T, f, k numbers, x, `more` numbers.
            let t_at = |under: usize, n: u64| App(v((under + k + 1) as u32), lit(n)).expr();
            let place = |n: u64, said: u64| {
                let x = t_at(0, n);
                let body = App(App(v((more + 1 + k) as u32), lit(n)).expr(), v(more as u32)).expr();
                (pi(x.clone(), many(more, pi, t_at(1 + more, said))), lam(x, many(more, lam, body)))
            };
            let claim = |said: u64| {
                let ((ta, x), (tb, y)) = (place(0, 0), place(1, said));
                let ty = pair_of(&ta, up(&tb, 1));
                let body = Pair(ty.clone(), x, y).expr();
                def(pi(family.clone(), pi(fun.clone(), many(k, pi, ty))), lam(family.clone(), lam(fun.clone(), many(k, lam, body))))
            };
            says(&[claim(0)], false);
            says(&[claim(1)], true);
        }
    }
}

/// Each term also mentions a variable outside of both places. The near one still counts,
/// in whichever part of the term it is.
#[test]
fn one_more_variable_outside() {
    // c: ℕ, then the two places with `k` more numbers each. So `c` is `k + 1` out.
    let outside = |a: &Expr, b: &Expr, k: usize, said: [&Expr; 2], at: &dyn Fn(Expr) -> Expr| {
        let place = |t: &Expr, said: &Expr| (pi(t.clone(), many(k, pi, said.clone())), lam(t.clone(), many(k, lam, at(v(k as u32)))));
        let ((ta, x), (tb, y)) = (place(a, said[0]), place(b, said[1]));
        let ty = pair_of(&ta, tb);
        def(pi(nat(), ty.clone()), lam(nat(), Pair(ty, x, y).expr()))
    };
    for k in PLACES {
        let c = v(k as u32 + 1);
        // `(λ _. e)(c)`
        let beside = |e: Expr| App(lam(nat(), up(&e, 1)), c.clone()).expr();
        for (a, b) in &types() {
            let [p, q] = [a, b].map(|t| pair_of(t, nat()));
            for at in [&(|x: Expr| beside(fst(x))) as &dyn Fn(Expr) -> Expr, &|x| fst(beside(x))] {
                says(&[outside(&p, &q, k, [a, a], at)], false);
                says(&[outside(&p, &q, k, [b, b], at)], false);
                says(&[outside(&p, &q, k, [a, b], at)], true);
            }
        }
        // P: ℕ → Type, and base: P(0). For p: 0 = n, `J(λ y _. P(y), base, p): P(n)`.
        let given = [axiom(pi(nat(), Sort(L::zero()).expr())), axiom(App(con(0), lit(0)).expr())];
        let at = |n: u64| App(con(0), lit(n)).expr();
        let path = |n: Expr| Id(nat(), lit(0), n).expr();
        let motive = lam(nat(), lam(path(v(0)), App(con(0), v(1)).expr()));
        let j = |p: Expr| J(motive.clone(), beside(con(1)), p).expr();
        for (said, right) in [([0, 0], false), ([1, 1], false), ([0, 1], true)] {
            let d = outside(&path(lit(0)), &path(lit(1)), k, [&at(said[0]), &at(said[1])], &j);
            says(&[&given[..], &[d]].concat(), right);
        }
    }
}

/// Any two variables of type `Unit` are equal, and that is remembered by their
/// numbers. If two others got the same numbers later, they would be equal too.
#[test]
fn a_number_stands_for_one_variable() {
    // λ x y. refl : Π x y: T. x = y
    let equal = |t: &Expr, k: usize| {
        let (x, y) = (v(k as u32 + 1), v(k as u32));
        let inside = |bind: fn(Expr, Expr) -> Expr, e: Expr| bind(t.clone(), bind(t.clone(), many(k, bind, e)));
        (inside(pi, Id(t.clone(), x.clone(), y).expr()), inside(lam, refl(t, x)))
    };
    let both = |t: &Expr, u: &Expr, k: usize| {
        let ((a, x), (b, y)) = (equal(t, k), equal(u, k));
        let ty = pair_of(&a, b);
        def(ty.clone(), Pair(ty, x, y).expr())
    };
    let (unit, empty) = (unit(L::zero()), Empty(L::zero()).expr());
    for k in [0, 1, 63, 64] {
        says(&[both(&unit, &empty, k)], true);
        for t in [&unit, &empty] {
            says(&[both(t, &nat(), k)], false);
            says(&[both(t, &pair_of(&nat(), unit.clone()), k)], false);
        }
    }
}

/// The context of a data type is taken back after each constructor, and the next one
/// has other fields in the same places.
#[test]
fn a_context_that_is_taken_back() {
    for (a, b) in &types() {
        for k in [0, 1, 62, 63, 64, 65] {
            // p: T × ℕ, then k numbers, then `fst(p) = fst(p)` in `said`.
            let ctor = |t: &Expr, said: &Expr| {
                let mut fields = vec![Plain(pair_of(t, nat()))];
                fields.extend((0..k).map(|_| Plain(nat())));
                fields.push(Plain(id(said, fst(v(k)))));
                CtorDecl { fields, result_indices: vec![] }
            };
            let data = |said: &Expr| Decl::IndBlock(IndBlock { eta: false, univ_params: 0, params: vec![],
                members: vec![IndDecl { indices: vec![], sort: L::constant(3), ctors: vec![ctor(a, a), ctor(b, said)] }] });
            says(&[data(a)], false);
            says(&[data(b)], true);
        }
    }
}

/// A universe that a declaration takes is another one than any it could be.
#[test]
fn universes() {
    let (u, w) = (L::param(0), L::param(1));
    for (a, b) in [(u.clone(), w), (u.clone(), u.succ().unwrap()), (u.clone(), L::zero()), (L::constant(1), u)] {
        let (a, b) = (unit(a), unit(b));
        for k in [0, 1, 63, 64, 65] {
            for (said, right) in [(&a, false), (&b, true)] {
                let Decl::Def { ty, body, reducible, .. } = two(k, [(&a, &a), (&b, said)], &fst) else { unreachable!() };
                says(&[Decl::Def { univ_params: 2, ty, body, reducible }], right);
            }
        }
    }
}

/// Holes are variables of the context. What has to agree for them is noted where a
/// term is first typed, and has to be there although the same term comes up again.
#[test]
fn holes() {
    // T: ℕ → Type, g: T(0) → ℕ, h: ℕ, x: T(h). `h` is a hole.
    let at = |t: u32, n: Expr| App(v(t), n).expr();
    let ctx = [pi(nat(), Sort(L::zero()).expr()), pi(at(0, lit(0)), nat()), nat(), at(2, v(0))];
    let call = |n: u32| App(v(2 + n), v(n)).expr();
    for (last, fits) in [(at(2, v(0)), true), (at(2, lit(1)), false)] {
        // Below two different binders and beside them.
        let side = |t: Expr| lam(t, call(1));
        let all = pair_of(&pi(nat(), nat()), pair_of(&pi(unit(L::zero()), nat()), nat()));
        let inner = pair_of(&pi(unit(L::zero()), nat()), nat());
        let x = Pair(all, side(nat()), Pair(inner, side(unit(L::zero())), call(0)).expr()).expr();
        let ctx = [&ctx[..3], &[last]].concat();
        let mut db = Arena::new(true);
        let found = db.matching(0, &ctx, &[2], (&x, &x), &mut Fuel::new(GAS));
        if fits {
            let pairs = found.unwrap().unwrap();
            assert!(!pairs.is_empty());
            for p in &pairs {
                let h = v(1 + p.under.len() as u32);
                assert!([(&h, &lit(0)), (&lit(0), &h), (&h, &Zero.expr()), (&Zero.expr(), &h)].contains(&(&p.left, &p.right)), "{p:?}");
            }
        } else {
            assert_eq!(found.err(), Some(Error::Mismatch));
        }
    }
}

// Calls are remembered in the same way, by the environment from the innermost variable
// on that they mention. Two sides with the same remembered call are equal without a look
// at it, so a wrong one proves something false.

const NEAR_AND_FAR: [usize; 9] = [0, 1, 5, 62, 63, 64, 65, 100, 130];
fn call(f: Expr, xs: impl IntoIterator<Item = Expr>) -> Expr { f.apps(xs) }
fn next() -> Expr { lam(nat(), succ(v(0))) }
/// `λ m n. m + n`
fn plus() -> Expr { lam(nat(), lam(nat(), ElimNat(lam(nat(), nat()), v(1), lam(nat(), lam(nat(), succ(v(0)))), v(0)).expr())) }
/// `g(l…) = g(r…)`, by `Refl`, for a function `g` of this many numbers.
fn equal(params: usize, body: &Expr, l: &[u64], r: &[u64]) -> Decl {
    let g = many(params, lam, body.clone());
    let at = |xs: &[u64]| call(g.clone(), xs.iter().map(|&n| lit(n)));
    theorem(Id(nat(), at(l), at(r)).expr(), refl(&nat(), at(l)))
}

/// One function called twice, with one argument changed. The call inside mentions two
/// of its variables, or one. In the first case the innermost of them can stand for the
/// same in both, and only one outside of it differs.
#[test]
fn a_call_with_another_argument() {
    for far in NEAR_AND_FAR {
        for near in NEAR_AND_FAR.into_iter().filter(|&near| near < far) {
            let params = far + 2;
            let two = succ(call(plus(), [v(far as u32), v(near as u32)]));
            let one = succ(call(next(), [v(near as u32)]));
            let below = |inner: Expr| succ(call(lam(nat(), call(plus(), [inner, v(0)])), [lit(1)]));
            let l = vec![7; params];
            for (place, matters) in [(near, [true, true]), (far, [true, false]), (far + 1, [false, false]), (near + 1, [near + 1 == far, false])] {
                let mut r = l.clone();
                r[params - 1 - place] = 8;
                for (body, matters) in [&two, &one].into_iter().zip(matters) {
                    says(&[equal(params, body, &l, &r)], !matters);
                    // The same call once more, below a variable of its own.
                    says(&[equal(params, &below(up(body, 1)), &l, &r)], !matters);
                }
            }
            says(&[equal(params, &two, &l, &l)], true);
        }
    }
}

/// `f.{u}(n) = Unit.{u} × ℕ`, with a call that gives the `Unit`. The argument is the same
/// in both universes.
#[test]
fn a_call_in_another_universe() {
    for k in [0, 1, 63, 64] {
        let body = pair_of(&call(lam(nat(), unit(L::param(0))), [v(k as u32)]), nat());
        let f = Decl::Def { univ_params: 1, ty: many(k + 1, pi, Sort(L::param(0)).expr()), body: many(k + 1, lam, body), reducible: true };
        let at = |l: u64| call(Const(0, vec![L::constant(l)]).expr(), vec![lit(3); k + 1]);
        let into = |a: Expr, b: Expr| def(pi(a.clone(), b), lam(a, v(0)));
        says(&[f.clone(), into(at(0), at(1))], false);
        says(&[f.clone(), into(at(1), at(0))], false);
        says(&[f, into(at(1), at(1))], true);
    }
}

/// Remembered types and remembered calls together. The type of `q` is an open call, and
/// so is what it turns into when `n` gets a value.
#[test]
fn a_type_that_is_a_call() {
    // P: ℕ → Type and make: Π n, P(n + 1)
    let p = |n: Expr| call(con(0), [n]);
    let given = [axiom(pi(nat(), Sort(L::zero()).expr())), axiom(pi(nat(), p(call(next(), [v(0)]))))];
    let claim = |d: Decl, right| says(&[&given[..], &[d]].concat(), right);
    for k in NEAR_AND_FAR {
        // F = λ n (q: P(n + 1)) … . q, and F(1), F(2): P(2) → … → P(2), P(3) → … → P(3)
        let f = lam(nat(), lam(p(call(next(), [v(0)])), many(k, lam, v(k as u32))));
        let part = |n: u64| pi(p(lit(n)), many(k, pi, p(lit(n))));
        let wrong = |n: u64, m: u64| pi(p(lit(n)), many(k, pi, p(lit(m))));
        let both = |a: Expr, b: Expr| {
            let ty = pair_of(&a, b);
            def(ty.clone(), Pair(ty, call(f.clone(), [lit(1)]), call(f.clone(), [lit(2)])).expr())
        };
        claim(both(part(2), part(2)), false);
        claim(both(part(2), wrong(3, 2)), false);
        claim(both(part(2), wrong(3, 3)), true);
        // λ x … y. (make(x), make(y)): P(x + 1) × P(y + 1), with the calls swapped or doubled.
        let (x, y) = (v(k as u32 + 1), v(0));
        let made = |a: &Expr, b: &Expr| {
            let at = |n: &Expr| p(call(next(), [n.clone()]));
            let ty = pair_of(&at(a), at(&up(b, 1)));
            def(many(k + 2, pi, ty.clone()), many(k + 2, lam, Pair(ty, call(con(1), [x.clone()]), call(con(1), [y.clone()])).expr()))
        };
        claim(made(&y, &x), false);
        claim(made(&x, &x), false);
        claim(made(&y, &y), false);
        claim(made(&x, &y), true);
        // The same function `λ z. make(z)` at both, so that one term gives both types.
        let g = lam(nat(), call(con(1), [v(0)]));
        let twice = |a: &Expr, b: &Expr| {
            let at = |n: &Expr| p(call(next(), [n.clone()]));
            let ty = pair_of(&at(a), at(&up(b, 1)));
            def(many(k + 2, pi, ty.clone()), many(k + 2, lam, Pair(ty, call(g.clone(), [x.clone()]), call(g.clone(), [y.clone()])).expr()))
        };
        claim(twice(&y, &x), false);
        claim(twice(&x, &x), false);
        claim(twice(&x, &y), true);
    }
}
