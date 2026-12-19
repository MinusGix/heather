use super::*;

fn nat() -> Expr {
    Nat.expr()
}
fn sort(l: L) -> Expr {
    Sort(l).expr()
}

impl Checker<'_> {
    fn inferred_head(&mut self, e: &Expr) -> Result<Expr> {
        let ty = self.infer(e)?;
        self.whnf(&ty)
    }
    pub(super) fn sort(&mut self, e: &Expr) -> Result<L> {
        match &*self.inferred_head(e)? {
            Sort(l) => Ok(l.clone()),
            _ => Err(Error::Expected("sort")),
        }
    }
    pub(super) fn check(&mut self, e: &Expr, ty: &Expr) -> Result<()> {
        let got = self.infer(e)?;
        if self.types(&got, ty)? {
            Ok(())
        } else {
            Err(Error::Mismatch)
        }
    }
    /// Check a family by applying it to a fresh variable of the exact domain.
    fn family(&mut self, m: &Expr, dom: &Expr) -> Result<()> {
        self.under(dom, |c| {
            let applied = c.f.shift(m, 1, 0)?.app(var(0));
            c.sort(&applied)?;
            Ok(())
        })
    }

    pub(super) fn infer(&mut self, e: &Expr) -> Result<Expr> {
        self.f.enter()?;
        let result = self.infer_inner(e);
        self.f.leave();
        result
    }
    fn infer_inner(&mut self, e: &Expr) -> Result<Expr> {
        self.f.tick()?;
        let level = |l: &L| l.validate(self.universes);
        Ok(match &**e {
            Var(i) => {
                let j = self
                    .ctx
                    .len()
                    .checked_sub(*i as usize)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Error::Unbound(*i))?;
                self.f.shift(&self.ctx[j], self.ctx.len() - j, 0)?
            }
            Const(i, ls) => {
                let entry = self.env.lookup(&self.pending, *i)?;
                if ls.len() != entry.univ_params as usize {
                    return Err(Error::Level);
                }
                for l in ls {
                    level(l)?
                }
                self.f.levels(&entry.ty, ls)?
            }
            Sort(l) => {
                level(l)?;
                sort(l.succ()?)
            }
            Pi(a, b) | Sigma(a, b) => {
                let l = self.sort(a)?;
                sort(l.max(&self.under(a, |c| c.sort(b))?))
            }
            Lam(a, b) => {
                self.sort(a)?;
                Pi(a.clone(), self.under(a, |c| c.infer(b))?).expr()
            }
            App(fun, arg) => {
                let ty = self.inferred_head(fun)?;
                let Pi(a, b) = &*ty else {
                    return Err(Error::Expected("Pi"));
                };
                self.check(arg, a)?;
                self.f.sub(b, arg)?
            }
            Pair(t, x, y) => {
                self.sort(t)?;
                let ty = self.whnf(t)?;
                let Sigma(a, b) = &*ty else {
                    return Err(Error::Expected("Sigma"));
                };
                self.check(x, a)?;
                let cod = self.f.sub(b, x)?;
                self.check(y, &cod)?;
                t.clone()
            }
            Fst(p) | Snd(p) => {
                let ty = self.inferred_head(p)?;
                let Sigma(a, b) = &*ty else {
                    return Err(Error::Expected("Sigma"));
                };
                if matches!(&**e, Fst(_)) {
                    a.clone()
                } else {
                    self.f.sub(b, &Fst(p.clone()).expr())?
                }
            }
            Unit(l) | Empty(l) | SEmpty(l) => {
                level(l)?;
                sort(l.clone())
            }
            Triv(l) => {
                level(l)?;
                Unit(l.clone()).expr()
            }
            ElimEmpty(m, t) | ElimSEmpty(m, t) => {
                let ty = self.inferred_head(t)?;
                if !matches!(
                    (&**e, &*ty),
                    (ElimEmpty(..), Empty(_)) | (ElimSEmpty(..), SEmpty(_))
                ) {
                    return Err(Error::Expected("matching empty type"));
                }
                self.family(m, &ty)?;
                m.app(t.clone())
            }
            Id(t, a, b) | SEq(t, a, b) => {
                let l = self.sort(t)?;
                self.check(a, t)?;
                self.check(b, t)?;
                sort(l)
            }
            Refl(t, a) | SRefl(t, a) => {
                self.sort(t)?;
                self.check(a, t)?;
                let ctor = if matches!(&**e, Refl(..)) { Id } else { SEq };
                ctor(t.clone(), a.clone(), a.clone()).expr()
            }
            J(m, b, p) => {
                let ty = self.inferred_head(p)?;
                let Id(t, x, y) = &*ty else {
                    return Err(Error::Expected("Id"));
                };
                // y and p are BOTH fresh. A family on loops alone is insufficient.
                self.under(t, |c| {
                    let path = Id(c.f.shift(t, 1, 0)?, c.f.shift(x, 1, 0)?, var(0)).expr();
                    let family = c.f.shift(m, 1, 0)?.app(var(0));
                    c.family(&family, &path)
                })?;
                self.check(b, &m.app(x.clone()).app(Refl(t.clone(), x.clone()).expr()))?;
                m.app(y.clone()).app(p.clone())
            }
            Squash(t) => sort(self.sort(t)?),
            MkSquash(t, x) => {
                self.sort(t)?;
                self.check(x, t)?;
                Squash(t.clone()).expr()
            }
            ElimSquash(m, b, p) => {
                let ty = self.inferred_head(p)?;
                let Squash(t) = &*ty else {
                    return Err(Error::Expected("Squash"));
                };
                self.family(m, &ty)?;
                let packed = MkSquash(self.f.shift(t, 1, 0)?, var(0)).expr();
                let cod = Squash(self.f.shift(m, 1, 0)?.app(packed)).expr();
                self.check(b, &Pi(t.clone(), cod).expr())?;
                Squash(m.app(p.clone())).expr()
            }
            UnsquashEmpty(p) => {
                let ty = self.inferred_head(p)?;
                let Squash(t) = &*ty else {
                    return Err(Error::Expected("Squash"));
                };
                let inner = self.whnf(t)?;
                if !matches!(&*inner, Empty(_)) {
                    return Err(Error::Expected("Empty"));
                }
                inner
            }
            Nat => sort(L::zero()),
            Zero | NatLit(_) => nat(),
            Succ(x) => {
                self.check(x, &nat())?;
                nat()
            }
            ElimNat(m, b, s, t) => {
                self.family(m, &nat())?;
                self.check(b, &m.app(Zero.expr()))?;
                let ih = self.f.shift(m, 1, 0)?.app(var(0));
                let cod = self.f.shift(m, 2, 0)?.app(Succ(var(1)).expr());
                self.check(s, &Pi(nat(), Pi(ih, cod).expr()).expr())?;
                self.check(t, &nat())?;
                m.app(t.clone())
            }
        })
    }

    pub(super) fn equal(&mut self, a: &Expr, b: &Expr, ty: &Expr) -> Result<bool> {
        self.f.enter()?;
        let result = self.equal_inner(a, b, ty);
        self.f.leave();
        result
    }
    fn equal_inner(&mut self, a: &Expr, b: &Expr, ty: &Expr) -> Result<bool> {
        self.f.tick()?;
        if std::ptr::eq(&**a, &**b) {
            return Ok(true);
        }
        match &*self.whnf(ty)? {
            Unit(_) | Empty(_) | SEq(..) | SEmpty(_) | Squash(_) => Ok(true),
            Pi(dom, cod) => {
                let x = var(0);
                let left = self.f.shift(a, 1, 0)?.app(x.clone());
                let right = self.f.shift(b, 1, 0)?.app(x);
                self.under(dom, |c| c.equal(&left, &right, cod))
            }
            Sigma(dom, cod) => {
                let fst = Fst(a.clone()).expr();
                if !self.equal(&fst, &Fst(b.clone()).expr(), dom)? {
                    return Ok(false);
                }
                let snd_ty = self.f.sub(cod, &fst)?;
                self.equal(&Snd(a.clone()).expr(), &Snd(b.clone()).expr(), &snd_ty)
            }
            _ => self.rigid_inner(a, b),
        }
    }
    fn types(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.rigid(a, b)
    }
    fn same_family(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let t = self.infer(a)?;
        let u = self.infer(b)?;
        Ok(self.types(&t, &u)? && self.equal(a, b, &t)?)
    }
    fn term(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let t = self.infer(a)?;
        self.equal(a, b, &t)
    }

    // Compare types or relevant terms. For neutral spines compare heads before
    // arguments, so the common domain is established before using irrelevance.
    fn rigid(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.f.enter()?;
        let result = self.rigid_inner(a, b);
        self.f.leave();
        result
    }
    fn rigid_inner(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.f.tick()?;
        if std::ptr::eq(&**a, &**b) {
            return Ok(true);
        }
        let x = self.whnf(a)?;
        let y = self.whnf(b)?;
        Ok(match (&*x, &*y) {
            (Var(i), Var(j)) => i == j,
            (Const(i, l), Const(j, r)) => i == j && l == r,
            (Sort(l), Sort(r))
            | (Unit(l), Unit(r))
            | (Triv(l), Triv(r))
            | (Empty(l), Empty(r))
            | (SEmpty(l), SEmpty(r)) => l == r,
            (Pi(a, b), Pi(c, d)) | (Sigma(a, b), Sigma(c, d)) => {
                self.types(a, c)? && self.under(a, |k| k.types(b, d))?
            }
            (App(..), App(..)) => {
                // WHNF already exposed both heads. Never eta-expand a neutral
                // prefix (including the operand of a stuck projection).
                let (f, xs) = x.spine();
                let (g, ys) = y.spine();
                if xs.len() != ys.len() || !self.rigid(f, g)? {
                    return Ok(false);
                }
                for (arg, other) in xs.iter().zip(&ys) {
                    if !self.term(arg, other)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Fst(a), Fst(b)) | (Snd(a), Snd(b)) | (Succ(a), Succ(b)) => self.rigid(a, b)?,
            (Squash(a), Squash(b)) => self.types(a, b)?,
            (Id(t, a, b), Id(u, c, d)) | (SEq(t, a, b), SEq(u, c, d)) => {
                self.types(t, u)? && self.equal(a, c, t)? && self.equal(b, d, t)?
            }
            (Refl(t, a), Refl(u, b)) => self.types(t, u)? && self.equal(a, b, t)?,
            (ElimEmpty(m, t), ElimEmpty(n, u)) | (ElimSEmpty(m, t), ElimSEmpty(n, u)) => {
                self.same_family(m, n)? && self.term(t, u)?
            }
            (UnsquashEmpty(_), UnsquashEmpty(_)) => true,
            (J(m, b, p), J(n, c, q)) => {
                self.same_family(m, n)? && self.term(p, q)? && self.term(b, c)?
            }
            (Nat, Nat) | (Zero, Zero) | (Zero, NatLit(0)) | (NatLit(0), Zero) => true,
            (NatLit(i), NatLit(j)) => i == j,
            (Succ(a), NatLit(n)) | (NatLit(n), Succ(a)) if *n > 0 => {
                self.rigid(a, &NatLit(n - 1).expr())?
            }
            (ElimNat(m, b, s, t), ElimNat(n, c, r, u)) => {
                self.same_family(m, n)?
                    && self.term(b, c)?
                    && self.term(s, r)?
                    && self.rigid(t, u)?
            }
            _ => false,
        })
    }
}
