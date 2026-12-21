//! Arithmetic for both byte pointers and element indices.
use super::*;

// Transport a term at x along x = y. The goal binds y at index zero.
pub(super) fn transport(x: Expr, path: Expr, goal: Expr, base: Expr) -> Expr {
    let family = fun(lam(equal(up(&x, 1), v(0)), up(&goal, 1)));
    J(family, base, path).expr()
}

fn refl(x: Expr) -> Expr {
    Refl(Nat.expr(), x).expr()
}

// Given f 0 = g 0 by conversion, and both commute with successor.
fn linear(
    book: &mut Book,
    f: impl Fn(Expr, Expr) -> Expr,
    g: impl Fn(Expr, Expr) -> Expr,
) -> Check<Expr> {
    let goal = |p, n: Expr| equal(f(v(p), n.clone()), g(v(p), n));
    let arm = fun(lam(goal(2, v(0)), succ_cong(f(v(3), v(1)), v(0))));
    book.define(
        Some(pi(Nat.expr(), pi(Nat.expr(), goal(1, v(0))))),
        fun(fun(ElimNat(
            fun(goal(2, v(0))),
            refl(f(v(1), lit(0))),
            arm,
            v(0),
        )
        .expr())),
    )
}

pub(super) struct Counter {
    pub cursor: usize,
    pub limit: usize,
    stride: u64,
    reversed: bool,
    pub(super) advance: Expr,
    pub test: Expr,
    pub initial: Expr,
}

impl Counter {
    pub fn new(book: &mut Book, k: Kernel) -> Check<Self> {
        let (cursor, limit) = match k {
            CopySlice | MemcmpU64 => (AX, SI),
            DotProduct => (AX, DI),
            AxpyInplace => (DX, DI),
            FindZero => (DX, AX),
            CountZero | ZeroU64 => (DI, DX),
            ScaleInplace | CapInplace | FloorInplace => (DI, R8),
            ClampInplace | ReverseInplace => (DI, R9),
            _ => (DI, CX),
        };
        let stride = if cursor == DI { 8 } else { 1 };
        let reversed = cursor != DI || k == CountZero;
        let cmp = |p, e| {
            if reversed {
                compare(e, p, true)
            } else {
                compare(p, e, true)
            }
        };
        // (p + stride) + x = p + (stride + x)
        let assoc = linear(
            book,
            |p, x| add(add(p, lit(stride)), x),
            |p, x| add(p, add(lit(stride), x)),
        )?;
        // (p + 1) + x = (p + x) + 1
        let shift = linear(
            book,
            |p, x| add(Succ(p).expr(), x),
            |p, x| Succ(add(p, x)).expr(),
        )?;
        // cmp p (p+x) = cmp 0 (0+x). Strip one common successor.
        let goal = |p: Expr, x: Expr| {
            equal(
                cmp(p.clone(), add(p, x.clone())),
                cmp(lit(0), add(lit(0), x)),
            )
        };
        let back = transport(
            add(Succ(v(1)).expr(), v(3)),
            shift.apps([v(1), v(3)]),
            pi(
                equal(cmp(Succ(v(2)).expr(), v(0)), cmp(lit(0), add(lit(0), v(4)))),
                up(&goal(Succ(v(1)).expr(), v(3)), 2),
            ),
            lam(goal(Succ(v(1)).expr(), v(3)), v(0)),
        )
        .app(v(0));
        let cancel = book.define(
            Some(pi(Nat.expr(), pi(Nat.expr(), goal(v(0), v(1))))),
            fun(fun(ElimNat(
                fun(goal(v(0), v(2))),
                refl(cmp(lit(0), add(lit(0), v(1)))),
                fun(lam(goal(v(0), v(2)), back)),
                v(0),
            )
            .expr())),
        )?;
        let unit = left_unit(book)?;
        let delta = |n| if stride == 1 { n } else { product(lit(8), n) };
        let p = v(1);
        let n = v(0);
        let x = delta(n.clone());
        let inc = add(p.clone(), lit(stride));
        let advance = if stride == 8 {
            assoc.apps([p.clone(), x.clone()])
        } else {
            shift.apps([p.clone(), x.clone()])
        };
        let advance = book.define(
            Some(pi(
                Nat.expr(),
                pi(
                    Nat.expr(),
                    equal(
                        add(inc, x.clone()),
                        add(p.clone(), delta(Succ(n.clone()).expr())),
                    ),
                ),
            )),
            fun(fun(advance)),
        )?;
        // At zero distance the cursor equals the limit. At positive
        // distance, 8 + x is nonzero by cases on x.
        let nz = |x| equal(cmp(lit(0), add(lit(8), x)), lit(0));
        let positive = book.define(
            Some(pi(Nat.expr(), nz(v(0)))),
            fun(ElimNat(
                fun(nz(v(0))),
                refl(lit(0)),
                fun(lam(nz(v(0)), refl(lit(0)))),
                v(0),
            )
            .expr()),
        )?;
        let rhs = |n| compare(n, lit(0), true);
        let at_zero = |n: Expr| equal(cmp(lit(0), delta(n.clone())), rhs(n));
        let base = if stride == 8 {
            positive.app(product(lit(8), v(1)))
        } else {
            refl(lit(0))
        };
        let cases = ElimNat(
            fun(at_zero(v(0))),
            refl(lit(1)),
            fun(lam(at_zero(v(0)), base)),
            n.clone(),
        )
        .expr();
        let simplify = transport(
            add(lit(0), x.clone()),
            unit.app(x.clone()),
            equal(cmp(lit(0), add(lit(0), up(&x, 1))), cmp(lit(0), v(0))),
            refl(cmp(lit(0), add(lit(0), x.clone()))),
        );
        let lhs = cmp(p.clone(), add(p.clone(), x.clone()));
        let reduced = trans(
            lhs.clone(),
            cmp(lit(0), add(lit(0), x.clone())),
            cancel.apps([x.clone(), p]),
            simplify,
        );
        let test = book.define(
            Some(pi(Nat.expr(), pi(Nat.expr(), equal(lhs.clone(), rhs(n))))),
            fun(fun(trans(lhs, cmp(lit(0), x), reduced, cases))),
        )?;
        Ok(Self {
            cursor,
            limit,
            stride,
            reversed,
            advance,
            test,
            initial: unit,
        })
    }

    pub fn end(&self, p: Expr, n: Expr) -> Expr {
        add(
            p,
            if self.stride == 1 {
                n
            } else {
                product(lit(8), n)
            },
        )
    }

    // p+stride*(n+1)=e implies (p+stride)+stride*n=e and
    // the ZF after increment is exactly the zero test of n.
    pub fn trip(&self, p: Expr, n: Expr, path: Expr) -> (Expr, Expr) {
        let inc = add(p.clone(), lit(self.stride));
        let end = self.end(inc.clone(), n.clone());
        let next = trans(
            end.clone(),
            self.end(p.clone(), Succ(n.clone()).expr()),
            self.advance.apps([p, n.clone()]),
            path,
        );
        let a = up(&inc, 1);
        let cmp = if self.reversed {
            compare(v(0), a, true)
        } else {
            compare(a, v(0), true)
        };
        let flag = transport(
            end,
            next.clone(),
            equal(cmp, compare(up(&n, 1), lit(0), true)),
            self.test.apps([inc, n]),
        );
        (next, flag)
    }
}
