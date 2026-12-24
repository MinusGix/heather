use super::*;

// Avoid unfolding shared terms and freshly allocated monomorphic atoms.
// Never use recursive Expr equality on untrusted terms.
fn same_atom(a: &Expr, b: &Expr) -> bool {
    std::ptr::eq(&**a, &**b)
        || match (&**a, &**b) {
            (Nat, Nat) | (Zero, Zero) => true,
            (Var(i), Var(j)) => i == j,
            (NatLit(i), NatLit(j)) => i == j,
            (NatBig(i), NatBig(j)) => i == j,
            (Const(i, l), Const(j, r)) => i == j && l.is_empty() && r.is_empty(),
            _ => false,
        }
}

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
        let head = self.inferred_head(e)?;
        self.f.charge(head.bulk())?;
        match &*head {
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
        self.f.charge(1 + e.bulk())?;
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
            // Each number has one spelling.
            NatBig(n) if n.len() > 1 && n.last() != Some(&0) => nat(),
            NatBig(_) => return Err(Error::Expected("a number of at least 2^64")),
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
        self.f.charge(1 + a.bulk() + b.bulk())?;
        if same_atom(a, b) {
            return Ok(true);
        }
        let ty = self.whnf(ty)?;
        match &*ty {
            Unit(_) | Empty(_) | SEq(..) | SEmpty(_) | Squash(_) => Ok(true),
            _ if self.alike(a, b)? => Ok(true),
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
            Const(..) | App(..) => {
                let (h, mut args) = ty.spine();
                if let Const(id, ls) = &**h
                    && let Kind::Struct { params, fields } = self.env.lookup(&self.pending, *id)?.kind
                {
                    if fields == 0 { return Ok(true); }
                    let ctor = self.env.lookup(&self.pending, id + 1)?;
                    let mut tail = self.f.levels(&ctor.ty, ls)?;
                    debug_assert_eq!(args.len(), params);
                    for _ in 0..params {
                        let Pi(_, rest) = &*tail else { return Err(Error::InvalidBlock) };
                        tail = rest.clone();
                    }
                    for j in 0..fields {
                        let Pi(dom, rest) = &*tail else { return Err(Error::InvalidBlock) };
                        self.f.charge(params + ls.len())?;
                        let dom = self.f.replace(dom, &args, 0, 0)?;
                        let proj = Const(id + 2 + j as u32, ls.clone()).expr()
                            .apps(args[..params].iter().cloned());
                        let left = proj.app(a.clone());
                        if !self.equal(&left, &proj.app(b.clone()), &dom)? { return Ok(false); }
                        args.push(left);
                        tail = rest.clone();
                    }
                    return Ok(true);
                }
                self.rigid_inner(a, b)
            }
            _ => self.rigid_inner(a, b),
        }
    }
    /// Calls of one constant with equal arguments are equal, and need no evaluation.
    /// A no means nothing, and comes at the latest when the attempt is out of
    /// steps. This is asked again at each level of evaluation, so two calls get
    /// only one attempt, and all that fail share `spare`.
    fn alike(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let ((f, xs), (g, ys)) = (a.spine(), b.spine());
        let (Const(i, l), Const(j, r)) = (&**f, &**g) else { return Ok(false) };
        let key = (a.structural_hash(), b.structural_hash());
        if i != j || l != r || xs.len() != ys.len() || !self.tried.insert(key) { return Ok(false); }
        let (before, spare) = (self.f.remaining, self.spare);
        self.f = self.f.portion(spare.max(300));
        let rest = before - self.f.remaining;
        let result = self.arguments(*i, l, &xs, &ys);
        self.f.remaining += rest;
        if let Ok(true) = result {
            self.tried.remove(&key);
            return result;
        }
        self.spare = spare.saturating_sub(before - self.f.remaining);
        match result {
            Err(Error::Fuel) if rest > 0 => Ok(false),
            Err(Error::Depth) => Ok(false),
            other => other,
        }
    }
    fn arguments(&mut self, i: u32, ls: &[L], xs: &[Expr], ys: &[Expr]) -> Result<bool> {
        let mut ty = self.f.levels(&self.env.lookup(&self.pending, i)?.ty, ls)?;
        for (n, (x, y)) in xs.iter().zip(ys).enumerate() {
            let Pi(dom, rest) = &*ty else { return Ok(false) };
            let dom = self.f.replace(dom, &xs[..n], 0, 0)?;
            if !self.end(x, y, &dom)? { return Ok(false); }
            ty = rest.clone();
        }
        Ok(true)
    }
    fn types(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.rigid(a, b)
    }
    fn same_family(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let t = self.infer(a)?;
        let u = self.infer(b)?;
        Ok(self.types(&t, &u)? && self.equal(a, b, &t)?)
    }
    // Hashes only reject. Confirm small argument trees exactly before
    // re-inferring them on dependent neutral spines. Limit speculative
    // work even for shared DAGs and fall back to ordinary conversion.
    fn same_argument(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let mut todo = vec![(a, b)];
        for _ in 0..32 {
            let Some((x, y)) = todo.pop() else {
                return Ok(true);
            };
            self.f.charge(1 + x.bulk() + y.bulk())?;
            if same_atom(x, y) {
                continue;
            }
            match (&**x, &**y) {
                (App(f, x), App(g, y)) | (Lam(f, x), Lam(g, y)) | (Pi(f, x), Pi(g, y)) => {
                    todo.extend([(f, g), (x, y)])
                }
                (Const(i, l), Const(j, r)) if i == j && l == r => {}
                _ => return Ok(false),
            }
        }
        Ok(todo.is_empty())
    }
    /// Ends of an identity type, whose type is known. Like arguments, equal
    /// spellings need no evaluation.
    fn end(&mut self, a: &Expr, b: &Expr, ty: &Expr) -> Result<bool> {
        Ok(a.structural_hash() == b.structural_hash() && self.same_argument(a, b)? || self.equal(a, b, ty)?)
    }
    fn term(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        if a.structural_hash() == b.structural_hash() && self.same_argument(a, b)? {
            return Ok(true);
        }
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
        // Computed successors can greatly outnumber the input syntax.
        // Charge each predecessor comparison without nesting Rust calls.
        if self.alike(a, b)? { return Ok(true); }
        let (mut left, mut right) = (a.clone(), b.clone());
        let (x, y) = loop {
            self.f.charge(1 + left.bulk() + right.bulk())?;
            if same_atom(&left, &right) {
                return Ok(true);
            }
            let x = self.whnf(&left)?;
            let y = self.whnf(&right)?;
            self.f.charge(x.bulk() + y.bulk())?;
            (left, right) = match (&*x, &*y) {
                (Succ(a), Succ(b)) => (a.clone(), b.clone()),
                (Succ(a), n) | (n, Succ(a)) => match n.pred() {
                    Some(n) => (a.clone(), n),
                    None => break (x, y),
                },
                _ => break (x, y),
            };
        };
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
                // A stuck projection target is neutral. Expanding it by eta
                // here would compare the very same projection again.
                let target = match &**f {
                    Const(id, _) => match self.env.lookup(&self.pending, *id)?.kind {
                        Kind::StructProj { params, .. } => Some(params),
                        _ => None,
                    },
                    _ => None,
                };
                for (i, (arg, other)) in xs.iter().zip(&ys).enumerate() {
                    if !(if target == Some(i) { self.rigid(arg, other)? } else { self.term(arg, other)? }) {
                        return Ok(false);
                    }
                }
                true
            }
            (Fst(a), Fst(b)) | (Snd(a), Snd(b)) => self.rigid(a, b)?,
            (Squash(a), Squash(b)) => self.types(a, b)?,
            (Id(t, a, b), Id(u, c, d)) | (SEq(t, a, b), SEq(u, c, d)) => {
                self.types(t, u)? && self.end(a, c, t)? && self.end(b, d, t)?
            }
            (Refl(t, a), Refl(u, b)) => self.types(t, u)? && self.equal(a, b, t)?,
            (ElimEmpty(m, _), ElimEmpty(n, _)) | (ElimSEmpty(m, _), ElimSEmpty(n, _)) => {
                self.same_family(m, n)?
            }
            (UnsquashEmpty(_), UnsquashEmpty(_)) => true,
            (J(m, b, p), J(n, c, q)) => {
                self.same_family(m, n)? && self.term(p, q)? && self.term(b, c)?
            }
            (Nat, Nat) | (Zero, Zero) | (Zero, NatLit(0)) | (NatLit(0), Zero) => true,
            (NatLit(i), NatLit(j)) => i == j,
            (NatBig(i), NatBig(j)) => i == j,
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
