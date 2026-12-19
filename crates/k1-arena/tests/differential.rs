#![forbid(unsafe_code)]
use k1::{Decl, Env, Expr, LevelExpr as L, Node::*};
use k1_arena::{Arena, check::Decl as Flat};
const GAS: u64 = 10_000_000;
fn nat() -> Expr {
    Nat.expr()
}
fn zero() -> Expr {
    Zero.expr()
}
fn v(i: u32) -> Expr {
    Var(i).expr()
}
fn con(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn lam(t: Expr, b: Expr) -> Expr {
    Lam(t, b).expr()
}
fn pi(t: Expr, b: Expr) -> Expr {
    Pi(t, b).expr()
}
fn sort() -> Expr {
    Sort(L::zero()).expr()
}
fn unit() -> Expr {
    Unit(L::zero()).expr()
}
fn triv() -> Expr {
    Triv(L::zero()).expr()
}

#[derive(Default)]
struct Both(Env, Arena);
impl Both {
    #[track_caller]
    fn add(&mut self, params: u16, t: Expr, body: Option<Expr>, transparent: bool, ok: bool) {
        let ty = self.1.import(&t).unwrap();
        let (d, f) = if let Some(b) = body {
            let e = self.1.import(&b).unwrap();
            (
                Decl::Def {
                    univ_params: params,
                    ty: t,
                    body: b,
                    reducible: transparent,
                },
                if transparent {
                    Flat::Def(ty, e)
                } else {
                    Flat::Theorem(ty, e)
                },
            )
        } else {
            (
                Decl::Axiom {
                    univ_params: params,
                    ty: t,
                },
                Flat::Axiom(ty),
            )
        };
        let reference = self.0.add(&d, GAS);
        assert_eq!(reference.is_ok(), ok, "{d:?} {reference:?}");
        assert_eq!(
            self.1.add(params, f, GAS).ok(),
            reference.ok().map(|r| r.start),
            "{d:?}"
        );
    }
    #[track_caller]
    fn ax(&mut self, t: Expr) {
        self.add(0, t, None, false, true)
    }
    #[track_caller]
    fn def(&mut self, t: Expr, b: Expr, ok: bool) {
        self.add(0, t, Some(b), true, ok)
    }
    #[track_caller]
    fn eq(&mut self, t: Expr, a: Expr, b: Expr, ok: bool) {
        let x = self.1.import(&a).unwrap();
        let y = self.1.import(&b).unwrap();
        assert_eq!(self.0.def_eq(0, &a, &b, GAS), Ok(ok));
        assert_eq!(self.1.def_eq(0, x, y, GAS), Ok(ok));
        self.def(Id(t.clone(), a.clone(), b).expr(), Refl(t, a).expr(), ok)
    }
}
#[test]
fn identity_compose_and_opacity() {
    let mut k = Both::default();
    k.add(
        1,
        pi(Sort(L::param(0)).expr(), pi(v(0), v(1))),
        Some(lam(Sort(L::param(0)).expr(), lam(v(0), v(0)))),
        true,
        true,
    );
    let id = Const(0, vec![L::zero()]).expr().app(nat());
    let f = pi(nat(), nat());
    k.def(
        pi(f.clone(), pi(f.clone(), f.clone())),
        lam(f.clone(), lam(f, lam(nat(), v(2).app(v(1).app(v(0)))))),
        true,
    );
    k.eq(
        nat(),
        con(1).app(id.clone()).app(id).app(zero()),
        zero(),
        true,
    );
    k.add(0, nat(), Some(zero()), false, true);
    k.eq(nat(), con(3), zero(), false);
    k.add(0, nat(), Some(triv()), false, false);
    k.def(sort(), sort(), false);
    k.def(nat(), zero().app(zero()), false);
    k.def(nat(), triv(), false);
    k.def(nat(), v(0), false);
    k.def(nat(), con(4), false);
    k.add(0, con(0), None, false, false);
    k.add(0, Sort(L::param(0)).expr(), None, false, false);
    k.add(0, Sort(L::constant(u64::MAX)).expr(), None, false, false);
    k.ax(nat());
}
#[test]
fn eta_triangles_and_dependent_pair() {
    let sig = Sigma(pi(nat(), unit()), unit()).expr();
    let h = lam(nat(), triv());
    let pair = Pair(sig.clone(), h.clone(), triv()).expr();
    for (t, witness) in [
        (pi(nat(), unit()), h),
        (sig.clone(), pair.clone()),
        (pi(nat(), sig), lam(nat(), pair)),
    ] {
        let mut k = Both::default();
        k.ax(t.clone());
        k.ax(t.clone());
        let terms = [con(0), con(1), witness];
        for x in &terms {
            for y in &terms {
                k.eq(t.clone(), x.clone(), y.clone(), true)
            }
        }
    }
    let mut k = Both::default();
    let t = Sigma(sort(), v(0)).expr();
    k.ax(t.clone());
    k.eq(
        t.clone(),
        con(0),
        Pair(t.clone(), Fst(con(0)).expr(), Snd(con(0)).expr()).expr(),
        true,
    );
    k.eq(
        nat(),
        Snd(Pair(t, nat(), zero()).expr()).expr(),
        zero(),
        true,
    );
    k.ax(pi(unit(), nat()));
    k.ax(unit());
    k.eq(nat(), con(3).app(con(4)), con(3).app(triv()), true);
}
#[test]
fn paths_no_k_no_strict_transport() {
    let mut k = Both::default();
    let loops = Id(nat(), zero(), zero()).expr();
    let refl = Refl(nat(), zero()).expr();
    k.ax(loops.clone());
    k.ax(SEq(nat(), zero(), zero()).expr());
    let m = lam(nat(), lam(Id(nat(), zero(), v(0)).expr(), nat()));
    k.eq(
        nat(),
        J(m.clone(), zero(), refl.clone()).expr(),
        zero(),
        true,
    );
    k.eq(loops.clone(), refl.clone(), con(0), false);
    let fixed = lam(
        nat(),
        lam(loops.clone(), Id(loops.clone(), refl.clone(), v(0)).expr()),
    );
    k.def(
        Id(loops.clone(), refl.clone(), con(0)).expr(),
        J(fixed, Refl(loops, refl).expr(), con(0)).expr(),
        false,
    );
    k.def(nat(), J(m, zero(), con(1)).expr(), false);
    k.eq(
        SEq(nat(), zero(), zero()).expr(),
        con(1),
        SRefl(nat(), zero()).expr(),
        true,
    );
}
#[test]
fn squash_and_empty() {
    let mut k = Both::default();
    let empty = Empty(L::zero()).expr();
    let strict = SEmpty(L::zero()).expr();
    k.ax(empty.clone());
    k.ax(strict.clone());
    k.def(
        nat(),
        ElimEmpty(lam(empty.clone(), nat()), con(0)).expr(),
        true,
    );
    k.def(nat(), ElimSEmpty(lam(strict, nat()), con(1)).expr(), true);
    k.def(
        empty.clone(),
        UnsquashEmpty(MkSquash(empty, con(0)).expr()).expr(),
        true,
    );
    let sq = Squash(nat()).expr();
    let m = lam(sq.clone(), nat());
    let pack = MkSquash(nat(), zero()).expr();
    k.eq(
        sq,
        ElimSquash(
            m.clone(),
            lam(nat(), MkSquash(nat(), v(0)).expr()),
            pack.clone(),
        )
        .expr(),
        MkSquash(nat(), NatLit(7).expr()).expr(),
        true,
    );
    k.def(
        nat(),
        ElimSquash(m, lam(nat(), v(0)), pack.clone()).expr(),
        false,
    );
    k.def(nat(), UnsquashEmpty(pack).expr(), false);
}
#[test]
fn naturals() {
    let mut k = Both::default();
    let step = lam(nat(), lam(nat(), Succ(Succ(v(0)).expr()).expr()));
    k.eq(
        nat(),
        ElimNat(lam(nat(), nat()), zero(), step, NatLit(3).expr()).expr(),
        NatLit(6).expr(),
        true,
    );
    k.eq(
        nat(),
        Succ(NatLit(u64::MAX - 1).expr()).expr(),
        NatLit(u64::MAX).expr(),
        true,
    );
    k.eq(nat(), zero(), NatLit(1).expr(), false);
}

#[test]
fn depth_and_fuel_do_not_publish() {
    use k1_arena::Tag;
    use k1_arena::check::Decl as D;
    let mut db = Arena::new(true);
    let n = db.make(Tag::Nat, &[]).unwrap();
    let z = db.literal(0).unwrap();
    let deep = (0..200).fold(z, |x, _| db.make(Tag::Succ, &[x]).unwrap());
    assert_eq!(db.add(0, D::Def(n, deep), GAS), Err(k1::Error::Depth));
    assert_eq!(db.add(0, D::Def(n, z), 0), Err(k1::Error::Fuel));
    assert_eq!(db.add(0, D::Def(n, z), GAS), Ok(0));
}

#[test]
fn shared_open_term_depends_on_context() {
    // Both lambdas share the very same Succ(Var(0)) node. The second one
    // applies Succ to a Unit, which must fail even after a cache hit.
    let mut k = Both(Env::default(), Arena::new(true));
    let x = Succ(v(0)).expr();
    let t = Sigma(pi(nat(), nat()), pi(unit(), nat())).expr();
    let p = Pair(t.clone(), lam(nat(), x.clone()), lam(unit(), x)).expr();
    k.def(t, p, false);
}
#[test]
fn neutral_eliminators() {
    let mut k = Both::default();
    k.ax(nat());
    k.ax(nat());
    let rec = |x| ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), v(0))), x).expr();
    k.eq(nat(), rec(con(0)), rec(con(1)), false);
    k.eq(nat(), rec(con(0)), rec(con(0)), true);
    let e = SEmpty(L::zero()).expr();
    k.ax(e.clone());
    k.ax(e.clone());
    let elim = |x| ElimSEmpty(lam(e.clone(), nat()), x).expr();
    k.eq(nat(), elim(con(3)), elim(con(4)), true);
}
