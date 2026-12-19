//! A reference caller's library. All indices are absolute environment IDs.
//! Addition and multiplication recurse on the first argument, with
//! (S a)*b = b + a*b. Lt a b reduces to Le (S a) b.
use super::*;

/// Absolute IDs of closed monomorphic constants. Addition and multiplication
/// compute on their first argument: 0+y = y, S x+y = S(x+y), 0*y = 0,
/// S x*y = y+x*y. Lt x y computes to Le (S x) y.
///
/// The theorem arguments below are in application order. All letters
/// denote Nat terms, equality is Id Nat, and false is Empty 0.
///
/// ```text
/// sym x y             : x=y -> y=x
/// trans x y z         : x=y -> y=z -> x=z
/// add_cong x y u w    : x=u -> y=w -> x+y=u+w
/// mul_cong x y u w    : x=u -> y=w -> x*y=u*w
/// succ_cong x y       : x=y -> S x=S y
/// assoc y z x         : (x+y)+z=x+(y+z)
/// swap x y z          : x+(y+z)=y+(x+z)
/// add_succ y x        : x+S y=S(x+y)
/// add_zero x          : x+0=x
/// mul_comm y x        : x*y=y*x
/// nonneg x            : 0<=x
/// of_eq x y           : x=y -> x<=y
/// sum c d a b         : a<=b -> c<=d -> a+c<=b+d
/// cast x y u w        : x=u -> y=w -> u<=w -> x<=y
/// weaken x y          : x<=y -> x<=S y
/// absurd x            : S x<=x -> false
/// total x y           : (S x<=y -> false) -> y<=x
/// antisymm x y        : x<=y -> y<=x -> x=y
/// ```
#[derive(Clone, Debug)]
pub struct NatArithLemmas {
    pub add: u32,
    pub mul: u32,
    pub le: u32,
    pub lt: u32,
    pub sym: u32,
    pub trans: u32,
    pub add_cong: u32,
    pub mul_cong: u32,
    pub succ_cong: u32,
    pub assoc: u32,
    pub swap: u32,
    pub add_succ: u32,
    pub add_zero: u32,
    pub mul_comm: u32,
    pub nonneg: u32,
    pub of_eq: u32,
    pub sum: u32,
    pub cast: u32,
    pub weaken: u32,
    pub absurd: u32,
    pub total: u32,
    pub antisymm: u32,
}

fn universe() -> Expr {
    Sort(LevelExpr::zero()).expr()
}
fn triv() -> Expr {
    Triv(LevelExpr::zero()).expr()
}
fn rec(m: Expr, b: Expr, step: Expr, x: Expr) -> Expr {
    ElimNat(lam(n(), m.clone()), b, lam(n(), lam(m, step)), x).expr()
}
// J with a non-path-dependent motive, in the context of the endpoint.
fn subst(start: Expr, end: Expr, base: Expr, p: Expr) -> k1::Result<Expr> {
    let mut f = k1::Fuel::new(10000);
    let path = eq(f.shift(&start, 1, 0)?, v(0));
    Ok(J(lam(n(), lam(path, f.shift(&end, 1, 0)?)), base, p).expr())
}
fn def(env: &mut Env, ctx: &[Expr], ty: Expr, body: Expr, reducible: bool) -> k1::Result<u32> {
    Ok(env
        .add(
            &Decl::Def {
                univ_params: 0,
                ty: bind(ctx, ty, pi),
                body: bind(ctx, body, lam),
                reducible,
            },
            1_000_000,
        )?
        .start)
}
// Last argument is the induction variable, following fixed Nat parameters.
fn induction(env: &mut Env, params: usize, m: Expr, base: Expr, step: Expr) -> k1::Result<u32> {
    // Insert the scrutinee binder outside the recursor's three branches.
    let mut f = k1::Fuel::new(10000);
    let motive = lam(n(), m.clone());
    let branch = lam(n(), lam(m.clone(), step));
    def(
        env,
        &vec![n(); params + 1],
        m,
        ElimNat(
            f.shift(&motive, 1, 0)?,
            f.shift(&base, 1, 0)?,
            f.shift(&branch, 1, 0)?,
            v(0),
        )
        .expr(),
        false,
    )
}

impl NatArithLemmas {
    /// Append definitions and proofs to an environment, without assumptions.
    pub fn install(env: &mut Env) -> k1::Result<Self> {
        let two = [n(), n()];
        let three = [n(), n(), n()];
        let add = def(env, &two, n(), rec(n(), v(0), s(v(0)), v(1)), true)?;
        let a = |x, y| c(add).apps([x, y]);
        let mul = def(env, &two, n(), rec(n(), z(), a(v(2), v(0)), v(1)), true)?;
        let m = |x, y| c(mul).apps([x, y]);
        let sym = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            eq(v(1), v(2)),
            subst(v(2), eq(v(0), v(3)), refl(v(2)), v(0))?,
            false,
        )?;
        let rev = |x, y, p| c(sym).apps([x, y, p]);
        let trans = def(
            env,
            &[n(), n(), n(), eq(v(2), v(1)), eq(v(2), v(1))],
            eq(v(4), v(2)),
            subst(v(3), eq(v(5), v(0)), v(1), v(0))?,
            false,
        )?;
        let chain = |x, y, t, p, q| c(trans).apps([x, y, t, p, q]);
        let succ_cong = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            eq(s(v(2)), s(v(1))),
            subst(v(2), eq(s(v(3)), s(v(0))), refl(s(v(2))), v(0))?,
            false,
        )?;
        let sc = |x, y, p| c(succ_cong).apps([x, y, p]);
        let mut congr = |id| {
            let op = |x, y| c(id).apps([x, y]);
            let p = subst(
                v(5),
                eq(op(v(6), v(5)), op(v(0), v(5))),
                refl(op(v(5), v(4))),
                v(1),
            )?;
            def(
                env,
                &[n(), n(), n(), n(), eq(v(3), v(1)), eq(v(3), v(1))],
                eq(op(v(5), v(4)), op(v(3), v(2))),
                subst(v(4), eq(op(v(6), v(5)), op(v(4), v(0))), p, v(0))?,
                false,
            )
        };
        let add_cong = congr(add)?;
        let mul_cong = congr(mul)?;
        let right = |x: Expr, y, t, p| c(add_cong).apps([x.clone(), y, x.clone(), t, refl(x), p]);
        let add_zero = induction(
            env,
            0,
            eq(a(v(0), z()), v(0)),
            refl(z()),
            sc(a(v(1), z()), v(1), v(0)),
        )?;
        // y x -> x + S y = S (x+y)
        let add_succ = induction(
            env,
            1,
            eq(a(v(0), s(v(1))), s(a(v(0), v(1)))),
            refl(s(v(0))),
            sc(a(v(1), s(v(2))), s(a(v(1), v(2))), v(0)),
        )?;
        // y z x -> (x+y)+z = x+(y+z)
        let assoc = induction(
            env,
            2,
            eq(a(a(v(0), v(2)), v(1)), a(v(0), a(v(2), v(1)))),
            refl(a(v(1), v(0))),
            sc(a(a(v(1), v(3)), v(2)), a(v(1), a(v(3), v(2))), v(0)),
        )?;
        // y x -> x+y = y+x
        let comm = induction(
            env,
            1,
            eq(a(v(0), v(1)), a(v(1), v(0))),
            rev(a(v(0), z()), v(0), c(add_zero).app(v(0))),
            chain(
                s(a(v(1), v(2))),
                s(a(v(2), v(1))),
                a(v(2), s(v(1))),
                sc(a(v(1), v(2)), a(v(2), v(1)), v(0)),
                rev(
                    a(v(2), s(v(1))),
                    s(a(v(2), v(1))),
                    c(add_succ).apps([v(1), v(2)]),
                ),
            ),
        )?;
        let (x, y, t) = (v(2), v(1), v(0));
        let swap = def(
            env,
            &three,
            eq(
                a(x.clone(), a(y.clone(), t.clone())),
                a(v(1), a(v(2), v(0))),
            ),
            chain(
                a(v(2), a(v(1), v(0))),
                a(a(v(2), v(1)), v(0)),
                a(v(1), a(v(2), v(0))),
                rev(
                    a(a(v(2), v(1)), v(0)),
                    a(v(2), a(v(1), v(0))),
                    c(assoc).apps([v(1), v(0), v(2)]),
                ),
                chain(
                    a(a(v(2), v(1)), v(0)),
                    a(a(v(1), v(2)), v(0)),
                    a(v(1), a(v(2), v(0))),
                    c(add_cong).apps([
                        a(v(2), v(1)),
                        v(0),
                        a(v(1), v(2)),
                        v(0),
                        c(comm).apps([v(1), v(2)]),
                        refl(v(0)),
                    ]),
                    c(assoc).apps([x, t, y]),
                ),
            ),
            false,
        )?;
        let mz = induction(env, 0, eq(m(v(0), z()), z()), refl(z()), v(0))?;
        // x * S y = x + x*y
        let ms = induction(
            env,
            1,
            eq(m(v(0), s(v(1))), a(v(0), m(v(0), v(1)))),
            refl(z()),
            sc(
                a(v(2), m(v(1), s(v(2)))),
                a(v(1), a(v(2), m(v(1), v(2)))),
                chain(
                    a(v(2), m(v(1), s(v(2)))),
                    a(v(2), a(v(1), m(v(1), v(2)))),
                    a(v(1), a(v(2), m(v(1), v(2)))),
                    right(v(2), m(v(1), s(v(2))), a(v(1), m(v(1), v(2))), v(0)),
                    c(swap).apps([v(2), v(1), m(v(1), v(2))]),
                ),
            ),
        )?;
        let mul_comm = induction(
            env,
            1,
            eq(m(v(0), v(1)), m(v(1), v(0))),
            rev(m(v(0), z()), z(), c(mz).app(v(0))),
            chain(
                m(s(v(1)), v(2)),
                a(v(2), m(v(2), v(1))),
                m(v(2), s(v(1))),
                right(v(2), m(v(1), v(2)), m(v(2), v(1)), v(0)),
                rev(
                    m(v(2), s(v(1))),
                    a(v(2), m(v(2), v(1))),
                    c(ms).apps([v(1), v(2)]),
                ),
            ),
        )?;
        // Le 0 b = Unit, Le (S a) 0 = Empty, Le (S a) (S b) = Le a b.
        let le = def(
            env,
            &two,
            universe(),
            rec(
                pi(n(), universe()),
                lam(n(), Unit(LevelExpr::zero()).expr()),
                lam(n(), rec(universe(), bot(), v(3).app(v(1)), v(0))),
                v(1),
            )
            .app(v(0)),
            true,
        )?;
        let l = |x, y| c(le).apps([x, y]);
        let lt = def(env, &two, universe(), l(s(v(1)), v(0)), true)?;
        let nonneg = def(env, &[n()], l(z(), v(0)), triv(), false)?;
        let lr = induction(env, 0, l(v(0), v(0)), triv(), v(0))?;
        let of_eq = def(
            env,
            &[n(), n(), eq(v(1), v(0))],
            l(v(2), v(1)),
            subst(v(2), l(v(3), v(0)), c(lr).app(v(2)), v(0))?,
            false,
        )?;
        // x y u w (x=u) (y=w) (u<=w) -> x<=y
        let left = subst(v(4), l(v(0), v(4)), v(0), rev(v(6), v(4), v(2)))?;
        let cast = def(
            env,
            &[
                n(),
                n(),
                n(),
                n(),
                eq(v(3), v(1)),
                eq(v(3), v(1)),
                l(v(3), v(2)),
            ],
            l(v(6), v(5)),
            subst(v(3), l(v(7), v(0)), left, rev(v(5), v(3), v(1)))?,
            false,
        )?;
        let absurd = induction(env, 0, pi(l(s(v(0)), v(0)), bot()), lam(bot(), v(0)), v(0))?;
        // Simultaneous induction: handle (0,b), (S a,0), then reuse IH a b.
        let diagonal = |env: &mut Env,
                        property: &dyn Fn(Expr, Expr) -> Expr,
                        zero: Expr,
                        boundary: Expr,
                        step: Expr| {
            let motive = pi(n(), property(v(1), v(0)));
            let next = lam(n(), rec(property(s(v(3)), v(0)), boundary, step, v(0)));
            induction(env, 0, motive, zero, next)
        };
        let up = |e: &Expr, i| {
            k1::Fuel::new(100)
                .shift(e, i, 0)
                .expect("fixed law template")
        };
        let explode = |ty| ElimEmpty(lam(bot(), ty), v(0)).expr();
        let weaken = diagonal(
            env,
            &|x, y| pi(l(x.clone(), y.clone()), l(up(&x, 1), s(up(&y, 1)))),
            lam(n(), lam(l(z(), v(0)), triv())),
            lam(bot(), explode(l(v(4), z()))),
            v(3).app(v(1)),
        )?;
        let total = diagonal(
            env,
            &|x, y| {
                pi(
                    pi(l(s(x.clone()), y.clone()), bot()),
                    l(up(&y, 1), up(&x, 1)),
                )
            },
            lam(
                n(),
                rec(
                    pi(pi(l(s(z()), v(0)), bot()), l(v(1), z())),
                    lam(pi(bot(), bot()), triv()),
                    lam(
                        pi(l(z(), v(1)), bot()),
                        ElimEmpty(lam(bot(), l(s(v(3)), z())), v(0).app(triv())).expr(),
                    ),
                    v(0),
                ),
            ),
            lam(pi(bot(), bot()), triv()),
            v(3).app(v(1)),
        )?;
        let antisymm = diagonal(
            env,
            &|x, y| {
                pi(
                    l(x.clone(), y.clone()),
                    pi(l(up(&y, 1), up(&x, 1)), eq(up(&x, 2), up(&y, 2))),
                )
            },
            lam(
                n(),
                rec(
                    pi(l(z(), v(0)), pi(l(v(1), z()), eq(z(), v(2)))),
                    lam(l(z(), z()), lam(l(z(), z()), refl(z()))),
                    lam(l(z(), s(v(1))), lam(bot(), explode(eq(z(), s(v(4)))))),
                    v(0),
                ),
            ),
            lam(
                bot(),
                lam(
                    l(z(), s(v(3))),
                    ElimEmpty(lam(bot(), eq(s(v(5)), z())), v(1)).expr(),
                ),
            ),
            lam(
                l(v(4), v(1)),
                lam(l(v(2), v(5)), sc(v(6), v(3), v(5).apps([v(3), v(1), v(0)]))),
            ),
        )?;
        // Fixed c,d,h:c<=d. Induct on a, then split b.
        let pad = induction(
            env,
            2,
            pi(l(v(2), v(1)), l(v(3), a(v(1), v(2)))),
            lam(l(v(1), v(0)), v(0)),
            lam(
                l(v(3), v(2)),
                c(weaken).apps([v(4), a(v(2), v(3)), v(1).app(v(0))]),
            ),
        )?;
        let prop = |x, y| pi(l(x, y), pi(l(v(4), v(3)), l(a(v(3), v(5)), a(v(2), v(4)))));
        // telescope c d a b
        let sum = induction(
            env,
            2,
            pi(n(), prop(v(1), v(0))),
            lam(n(), lam(l(z(), v(0)), c(pad).apps([v(3), v(2), v(1)]))),
            lam(
                n(),
                rec(
                    pi(
                        l(s(v(3)), v(0)),
                        pi(l(v(6), v(5)), l(a(s(v(5)), v(7)), a(v(2), v(6)))),
                    ),
                    lam(
                        bot(),
                        lam(
                            l(v(5), v(4)),
                            ElimEmpty(lam(bot(), l(a(s(v(5)), v(7)), v(6))), v(1)).expr(),
                        ),
                    ),
                    v(3).app(v(1)),
                    v(0),
                ),
            ),
        )?;
        Ok(Self {
            add,
            mul,
            le,
            lt,
            sym,
            trans,
            add_cong,
            mul_cong,
            succ_cong,
            assoc,
            swap,
            add_succ,
            add_zero,
            mul_comm,
            nonneg,
            of_eq,
            sum,
            cast,
            weaken,
            absurd,
            total,
            antisymm,
        })
    }
}
