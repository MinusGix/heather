//! Translate small K1 fixtures into K0's closed-universe fragment.
#![forbid(unsafe_code)]

use k0::{
    Expr, Node as K,
    expr::{app, rc, var},
    subst::lift,
};
use k1::{LevelExpr, Node::*};

/// Lower a term with closed levels and one specialization per global.
/// `instances[i]` lists the universe arguments chosen for global i.
/// Panics on unsupported fixture shapes (including nonliteral Sigma
/// annotations). These are harness errors, never counted as rejections.
pub fn lower(term: &k1::Expr, instances: &[Vec<LevelExpr>]) -> Expr {
    let go = |e| lower(e, instances);
    let level = |l: &LevelExpr| {
        assert!(l.const_only());
        l.floor()
    };
    // K0 binds variables directly. Apply K1 functions under those binders
    // so both kernels still check the domains, including malformed J motives.
    let under_one = |f| app(lift(&go(f), 1, 0), var(0));
    let under_two = |f| app(app(lift(&go(f), 2, 0), var(1)), var(0));
    rc(match &**term {
        Var(i) => K::Var(*i),
        Const(i, ls) => {
            assert_eq!(ls, &instances[*i as usize]);
            K::Const(*i)
        }
        Sort(l) => K::Sort(level(l)),
        Pi(a, b) => K::Pi(go(a), go(b)),
        Lam(a, b) => K::Lam(go(a), go(b)),
        App(a, b) => K::App(go(a), go(b)),
        Sigma(a, b) => K::Sigma(go(a), go(b)),
        Pair(t, x, y) => {
            let Sigma(a, b) = &**t else {
                panic!("expected explicit Sigma")
            };
            K::Pair(go(a), go(b), go(x), go(y))
        }
        Fst(p) => K::Fst(go(p)),
        Snd(p) => K::Snd(go(p)),
        Unit(l) => K::Unit(level(l)),
        Triv(l) => K::Triv(level(l)),
        Empty(l) => K::Empty(level(l)),
        ElimEmpty(m, x) => K::ElimEmpty(under_one(m), go(x)),
        Id(t, a, b) => K::Id(go(t), go(a), go(b)),
        Refl(t, x) => K::Refl(go(t), go(x)),
        J(m, b, p) => K::J(under_two(m), go(b), go(p)),
        Nat => K::Nat,
        Zero => K::Zero,
        Succ(n) => K::Succ(go(n)),
        NatLit(n) => K::NatLit(*n),
        NatBig(_) => panic!("K0 literals are below 2^64"),
        ElimNat(m, b, s, n) => K::ElimNat(under_one(m), go(b), under_two(s), go(n)),
        SEq(t, a, b) => K::SEq(go(t), go(a), go(b)),
        SRefl(t, x) => K::SRefl(go(t), go(x)),
        SEmpty(l) => K::SEmpty(level(l)),
        ElimSEmpty(m, x) => K::ElimSEmpty(under_one(m), go(x)),
        Squash(t) => K::Squash(go(t)),
        MkSquash(t, x) => K::MkSquash(go(t), go(x)),
        ElimSquash(m, b, x) => K::ElimSquash(under_one(m), under_one(b), go(x)),
        UnsquashEmpty(x) => K::UnsquashEmpty(go(x)),
    })
}

#[cfg(test)]
mod tests;
