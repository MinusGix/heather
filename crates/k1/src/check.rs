use super::*;

type HeadCall = (u32, Vec<L>, Vec<Expr>);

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
        if self.same(a, b)? {
            return Ok(true);
        }
        let ty = self.whnf(ty)?;
        match &*ty {
            Unit(_) | Empty(_) | SEq(..) | SEmpty(_) | Squash(_) => Ok(true),
            Pi(dom, cod) => {
                let Some((a, b)) = self.same_calls(a, b, true)? else { return Ok(true); };
                let x = var(0);
                let left = self.f.shift(&a, 1, 0)?.app(x.clone());
                let right = self.f.shift(&b, 1, 0)?.app(x);
                self.under(dom, |c| c.equal(&left, &right, cod))
            }
            Sigma(dom, cod) => {
                let Some((a, b)) = self.same_calls(a, b, true)? else { return Ok(true); };
                let fst = Fst(a.clone()).expr();
                if !self.equal(&fst, &Fst(b.clone()).expr(), dom)? {
                    return Ok(false);
                }
                let snd_ty = self.f.sub(cod, &fst)?;
                self.equal(&Snd(a).expr(), &Snd(b).expr(), &snd_ty)
            }
            Const(..) | App(..) => {
                let (h, mut args) = ty.spine();
                if let Const(id, ls) = &**h
                    && let Kind::Struct { params, fields } = self.env.lookup(&self.pending, *id)?.kind
                {
                    if fields == 0 { return Ok(true); }
                    let Some((a, b)) = self.same_calls(a, b, true)? else { return Ok(true); };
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
    fn types(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        self.rigid(a, b)
    }
    fn same_family(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        let t = self.infer(a)?;
        let u = self.infer(b)?;
        Ok(self.types(&t, &u)? && self.equal(a, b, &t)?)
    }
    /// Whether both are written the same. Then they are equal, and evaluating
    /// them would do the same work twice, if it ends at all. A no means nothing.
    /// Hashes only reject. Shared parts are walked again each time, so there
    /// is a limit.
    pub(super) fn same(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        if a.structural_hash() != b.structural_hash() { return Ok(false); }
        // A term without its parts, and the parts.
        let open = |e: &Expr| {
            let (mut parts, hole) = (vec![], nat());
            let rest = e.map(&mut parts, |parts, x, _| { parts.push(x.clone()); Ok(hole.clone()) }, |_, l| Ok(l.clone()))?;
            Ok((rest, parts))
        };
        let mut todo = vec![(a.clone(), b.clone())];
        for _ in 0..4096 {
            let Some((x, y)) = todo.pop() else { return Ok(true) };
            self.f.charge(1 + x.bulk() + y.bulk())?;
            if same_atom(&x, &y) { continue; }
            let ((x, xs), (y, ys)) = (open(&x)?, open(&y)?);
            if x != y { return Ok(false); }
            todo.extend(xs.into_iter().zip(ys));
        }
        Ok(todo.is_empty())
    }
    fn head_call(&mut self, mut e: Expr) -> Result<Option<HeadCall>> {
        let mut args = vec![];
        loop {
            self.f.tick()?;
            match &*e {
                App(f, a) => { args.push(a.clone()); e = f.clone(); }
                Lam(_, body) if !args.is_empty() => e = self.f.sub(body, &args.pop().unwrap())?,
                Const(id, ls) => {
                    self.f.charge(e.bulk())?;
                    args.reverse();
                    return Ok(Some((*id, ls.clone(), args)));
                }
                _ => return Ok(None),
            }
        }
    }
    fn as_made(&mut self, mut e: Expr, want_ctor: Option<u32>) -> Result<Option<HeadCall>> {
        self.f.enter()?;
        let r = (|| loop {
            let Some((id, ls, args)) = self.head_call(e)? else { return Ok(None) };
            let kind = &self.env.lookup(&self.pending, id)?.kind;
            if want_ctor == Some(id) || (want_ctor.is_none() && matches!(kind, Kind::Ctor { .. })) {
                return Ok(Some((id, ls, args)));
            }
            if let Some(next) = self.step_elim(id, &ls, &args, true)? { e = next; continue; }
            if let Some(next) = self.step_elim(id, &ls, &args, false)? { e = next; continue; }
            let Kind::Def(body) = &self.env.lookup(&self.pending, id)?.kind else { return Ok(None) };
            let body = body.clone();
            self.f.charge(args.len())?;
            e = self.f.levels(&body, &ls)?.apps(args);
        })();
        self.f.leave();
        r
    }
    fn step_elim(&mut self, id: u32, ls: &[L], args: &[Expr], unfold_proj: bool) -> Result<Option<Expr>> {
        match self.env.lookup(&self.pending, id)?.kind {
            Kind::StructProj { ctor, params, field } => {
                if args.len() <= params { return Ok(None); }
                let made = if unfold_proj {
                    let Some((_, _, made)) = self.as_made(args[params].clone(), Some(ctor))? else { return Ok(None) };
                    made
                } else {
                    let Some((cid, _, made)) = self.head_call(args[params].clone())? else { return Ok(None) };
                    if cid != ctor { return Ok(None); }
                    made
                };
                let Some(val) = made.get(params + field) else { return Ok(None) };
                self.f.charge(args.len() - params)?;
                Ok(Some(val.apps(args[params + 1..].iter().cloned())))
            }
            Kind::Rec { prefix, indices, .. } if !unfold_proj => {
                let pos = prefix + indices;
                if args.len() <= pos { return Ok(None); }
                let Some((cid, cls, cargs)) = self.as_made(args[pos].clone(), None)? else { return Ok(None) };
                let scrut = Const(cid, cls).expr().apps(cargs);
                let Some((val, used)) = self.iota(id, ls, args, &scrut)? else { return Ok(None) };
                self.f.charge(args.len() - used)?;
                Ok(Some(val.apps(args[used..].iter().cloned())))
            }
            _ => Ok(None),
        }
    }
    fn same_args(&mut self, id: u32, ls: &[L], xs: &[Expr], ys: &[Expr]) -> Result<bool> {
        let entry = self.env.lookup(&self.pending, id)?;
        if ls.len() != entry.univ_params as usize { return Ok(false); }
        let target = match entry.kind { Kind::StructProj { params, .. } => Some(params), _ => None };
        let mut ty = self.f.levels(&entry.ty.clone(), ls)?;
        for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
            let Pi(dom, cod) = &*self.whnf(&ty)? else { return Ok(false) };
            if !(if target == Some(i) { self.rigid(x, y)? } else { self.equal(x, y, dom)? }) {
                return Ok(false);
            }
            ty = self.f.sub(cod, x)?;
        }
        Ok(true)
    }
    fn try_args(&mut self, id: u32, ls: &[L], xs: &[Expr], ys: &[Expr]) -> Result<bool> {
        let cap = if self.is_proj(id) { 1 << 11 } else { 1 << 16 };
        let limit = if self.trying { self.f.remaining().min(cap) } else { (self.f.remaining() / 8).min(cap) };
        if limit == 0 { return Ok(false); }
        let portion = self.f.portion(limit);
        let mut whole = std::mem::replace(&mut self.f, portion);
        let outer = std::mem::replace(&mut self.trying, true);
        let answer = self.same_args(id, ls, xs, ys);
        self.trying = outer;
        whole.charge((limit - self.f.remaining()) as usize)?;
        self.f = whole;
        match answer {
            Err(Error::Fuel | Error::Depth | Error::Overflow) => Ok(false),
            other => other,
        }
    }
    fn is_def(&self, id: u32) -> bool {
        matches!(self.env.lookup(&self.pending, id).map(|e| &e.kind), Ok(Kind::Def(_)))
    }
    fn is_proj(&self, id: u32) -> bool {
        matches!(self.env.lookup(&self.pending, id).map(|e| &e.kind), Ok(Kind::StructProj { .. }))
    }
    fn stuck_proj(&self, id: u32, args: &[Expr]) -> bool {
        let Ok(Entry { kind: Kind::StructProj { params, .. }, .. }) = self.env.lookup(&self.pending, id) else {
            return false;
        };
        let Some(mut cur) = args.get(*params) else { return false; };
        for _ in 0..16 {
            let (mut h, mut n) = (cur, 0);
            while let App(f, _) = &**h { h = f; n += 1; }
            match &**h {
                Var(_) => return true,
                Const(cid, _) => match self.env.lookup(&self.pending, *cid) {
                    Ok(Entry { kind: Kind::Axiom | Kind::Opaque, .. }) => return true,
                    Ok(Entry { kind: Kind::StructProj { params, .. }, .. }) if n > *params => {
                        let mut e = cur;
                        for _ in 0..n - 1 - *params {
                            let App(f, _) = &**e else { return false; };
                            e = f;
                        }
                        let App(_, a) = &**e else { return false; };
                        cur = a;
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        false
    }
    /// Try congruence on matching heads after cheap β/projection/recursor and
    /// single-step δ steps, without opening structures or unfolding the matched
    /// call. Returns `None` on a match, or `Some((l, r))` with the stepped terms.
    fn same_calls(&mut self, a: &Expr, b: &Expr, before_eta: bool) -> Result<Option<(Expr, Expr)>> {
        let head_const = |mut e: &Expr| {
            while let App(f, _) = &**e { e = f; }
            match &**e { Const(id, _) => Some(*id), _ => None }
        };
        let reducible = |id: u32| self.env.lookup(&self.pending, id).is_ok_and(|e| matches!(
            e.kind, Kind::Def(_) | Kind::StructProj { .. } | Kind::Rec { .. } | Kind::Proj { .. }
        ));
        let (ha, hb) = (head_const(a), head_const(b));
        if ha.is_none() && hb.is_none() {
            return Ok(Some((a.clone(), b.clone())));
        }
        if !before_eta && ha.is_none_or(|id| !reducible(id)) && hb.is_none_or(|id| !reducible(id)) {
            return Ok(Some((a.clone(), b.clone())));
        }
        let (mut l, mut r) = (a.clone(), b.clone());
        let (mut p, mut q) = (self.head_call(l.clone())?, self.head_call(r.clone())?);
        let (mut seen_l, mut seen_r): (Vec<HeadCall>, Vec<HeadCall>) = (vec![], vec![]);
        let (mut direct_l, mut direct_r) = (false, false);
        let (mut stuck_l, mut stuck_r) = (false, false);
        let (mut changed_l, mut changed_r) = (false, false);
        for _ in 0..64 {
            // After unfolding a definition, l or r can still have a lambda
            // at its head. The spines in p and q have already taken those
            // beta steps. Identical spines need no further reduction.
            if (changed_l || changed_r)
                && let (Some((id, ls, xs)), Some((jd, rs, ys))) = (&p, &q)
                && id == jd && ls == rs && xs.len() == ys.len()
            {
                let mut same = true;
                for (x, y) in xs.iter().zip(ys) {
                    if !self.same(x, y)? {
                        same = false;
                        break;
                    }
                }
                if same { return Ok(None); }
            }
            let dl = if !direct_l && let Some((id, ls, xs)) = &p { self.step_elim(*id, ls, xs, false)? } else { None };
            let dr = if !direct_r && let Some((jd, rs, ys)) = &q { self.step_elim(*jd, rs, ys, false)? } else { None };
            if dl.is_none() { direct_l = true; }
            if dr.is_none() { direct_r = true; }
            if dl.is_some() || dr.is_some() {
                changed_l = false;
                changed_r = false;
                if let Some(t) = dl { l = t; p = self.head_call(l.clone())?; direct_l = false; stuck_l = false; changed_l = true; }
                if let Some(t) = dr { r = t; q = self.head_call(r.clone())?; direct_r = false; stuck_r = false; changed_r = true; }
                if self.same(&l, &r)? { return Ok(None); }
                continue;
            }
            if let (Some((id, ls, xs)), Some((jd, rs, ys))) = (&p, &q)
                && id == jd && ls == rs && xs.len() == ys.len()
                && (before_eta
                    || self.is_def(*id)
                    || (self.is_proj(*id) && (!self.stuck_proj(*id, xs) || !self.stuck_proj(*jd, ys))))
                && self.try_args(*id, ls, xs, ys)?
            {
                return Ok(None);
            }
            if changed_l && let Some((id, ls, xs)) = &p {
                for (jd, rs, ys) in &seen_r {
                    if id == jd && ls == rs && xs.len() == ys.len() && self.try_args(*id, ls, xs, ys)? {
                        return Ok(None);
                    }
                }
            }
            if changed_r && let Some((jd, rs, ys)) = &q {
                for (id, ls, xs) in &seen_l {
                    if id == jd && ls == rs && xs.len() == ys.len() && self.try_args(*id, ls, xs, ys)? {
                        return Ok(None);
                    }
                }
            }
            let pl = if !stuck_l && let Some((id, ls, xs)) = &p && self.is_proj(*id) && !self.stuck_proj(*id, xs) {
                self.step_elim(*id, ls, xs, true)?
            } else { None };
            let pr = if !stuck_r && let Some((jd, rs, ys)) = &q && self.is_proj(*jd) && !self.stuck_proj(*jd, ys) {
                self.step_elim(*jd, rs, ys, true)?
            } else { None };
            if pl.is_none() { stuck_l = true; }
            if pr.is_none() { stuck_r = true; }
            if pl.is_some() || pr.is_some() {
                changed_l = false;
                changed_r = false;
                if let Some(t) = pl { l = t; p = self.head_call(l.clone())?; direct_l = false; stuck_l = false; changed_l = true; }
                if let Some(t) = pr { r = t; q = self.head_call(r.clone())?; direct_r = false; stuck_r = false; changed_r = true; }
                if self.same(&l, &r)? { return Ok(None); }
                continue;
            }
            let (Some((id, ..)), Some((jd, ..))) = (&p, &q) else { break };
            let (id, jd) = (*id, *jd);
            let (dl, dr) = (self.is_def(id), self.is_def(jd));
            if !dl && !dr { break; }
            changed_l = false;
            changed_r = false;
            if dl && (!dr || id >= jd) {
                let (id, ls, xs) = p.take().unwrap();
                let Kind::Def(body) = &self.env.lookup(&self.pending, id)?.kind else { unreachable!() };
                let body = body.clone();
                self.f.charge(xs.len())?;
                l = self.f.levels(&body, &ls)?.apps(xs.iter().cloned());
                if seen_l.len() < 8 { seen_l.push((id, ls, xs)); }
                p = self.head_call(l.clone())?;
                direct_l = false;
                stuck_l = false;
                changed_l = true;
            }
            if dr && (!dl || jd >= id) {
                let (jd, rs, ys) = q.take().unwrap();
                let Kind::Def(body) = &self.env.lookup(&self.pending, jd)?.kind else { unreachable!() };
                let body = body.clone();
                self.f.charge(ys.len())?;
                r = self.f.levels(&body, &rs)?.apps(ys.iter().cloned());
                if seen_r.len() < 8 { seen_r.push((jd, rs, ys)); }
                q = self.head_call(r.clone())?;
                direct_r = false;
                stuck_r = false;
                changed_r = true;
            }
            if self.same(&l, &r)? { return Ok(None); }
        }
        Ok(Some((l, r)))
    }
    fn term(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
        if self.same(a, b)? { return Ok(true); }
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
        if self.same(a, b)? { return Ok(true); }
        let Some((mut left, mut right)) = self.same_calls(a, b, false)? else { return Ok(true); };
        // Computed successors can greatly outnumber the input syntax.
        // Charge each predecessor comparison without nesting Rust calls.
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
                self.types(t, u)? && self.equal(a, c, t)? && self.equal(b, d, t)?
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
