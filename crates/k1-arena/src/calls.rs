//! Compare calls before unfolding them. Two calls of one definition are equal
//! when their arguments are, and unfolding a program can cost far more than
//! comparing what it was given.
//!
//! Step projections and matches on known constructors first. After a failed
//! or exhausted congruence trial, ordinary evaluation still decides.
use super::*;
use value::{Call, Head, T, V};

/// The most fuel to spend on the arguments of one pair of calls. A definition
/// may ignore an argument that would take forever to evaluate.
const TRIAL: u64 = 1 << 20;

impl Checker<'_> {
    fn is_def(&self, id: u32) -> bool {
        self.db.prefix.get(id as usize).is_some_and(|e| e.body.is_some())
    }
    fn is_elim_reducible(&self, id: u32) -> bool {
        matches!(self.db.kinds.get(&id), Some(Kind::Rec { .. } | Kind::Proj { .. }))
    }
    fn is_reducible(&self, id: u32) -> bool {
        self.is_def(id) || matches!(
            self.db.kinds.get(&id),
            Some(Kind::StructProj { .. } | Kind::Rec { .. } | Kind::Proj { .. })
        )
    }

    /// Return `None` for a quick yes, or the two terms still to compare.
    /// Select a field or an arm before trying congruence. Comparing unused
    /// arguments can consume the whole trial even when the result is shared.
    pub(super) fn unlike(&mut self, x: T, y: T, before_eta: bool) -> Result<Option<(T, T)>> {
        if self.alike(x, y)? { return Ok(None); }
        let (mut l, mut r) = (x, y);
        loop {
            let (p, q) = (self.as_head(l)?, self.as_head(r)?);
            let pl = match &p {
                Some(Head::Const(p)) if self.open.is_none() || !self.written_hole(r)? => self.select(l, p)?,
                _ => None,
            };
            let pr = match &q {
                Some(Head::Const(q)) if self.open.is_none() || !self.written_hole(l)? => self.select(r, q)?,
                _ => None,
            };
            if pl.is_some() || pr.is_some() {
                if let Some(t) = pl { l = t; }
                if let Some(t) = pr { r = t; }
                if self.alike(l, r)? { return Ok(None); }
                continue;
            }
            match (&p, &q) {
                (Some(Head::Const(p)), Some(Head::Const(q)))
                    if p.id == q.id && p.ls == q.ls && p.args.len() == q.args.len()
                        && (self.is_def(p.id)
                            || (self.open.is_none()
                                && (self.is_elim_reducible(p.id)
                                    || (before_eta && self.is_reducible(p.id))))) =>
                {
                    if self.try_congruence(l, r, |k| k.same_spines(p, q))? {
                        return Ok(None);
                    }
                }
                (Some(Head::ElimNat(el, xl)), Some(Head::ElimNat(er, xr)))
                    if self.open.is_none() && xl.len() == xr.len()
                        && self.try_congruence(l, r, |k| k.same_elim_nat(*el, xl, *er, xr))? =>
                {
                    return Ok(None);
                }
                _ => {}
            }
            let (Some(p), Some(q)) = (p, q) else { break };
            if self.open.is_some() && (self.written_hole(l)? || self.written_hole(r)?) { break; }
            let (dp, dq) = (
                match &p { Head::Const(c) if self.is_def(c.id) => Some(c), _ => None },
                match &q { Head::Const(c) if self.is_def(c.id) => Some(c), _ => None },
            );
            if dp.is_none() && dq.is_none() { break; }
            let rp = matches!(&p, Head::ElimNat(..) | Head::Const(_)) && match &p {
                Head::Const(c) => self.is_reducible(c.id),
                Head::ElimNat(..) => true,
            };
            let rq = matches!(&q, Head::ElimNat(..) | Head::Const(_)) && match &q {
                Head::Const(c) => self.is_reducible(c.id),
                Head::ElimNat(..) => true,
            };
            if !rp || !rq { break; }
            // Keep a fast operation whole, so that it stays fast.
            if let Some(cp) = dp && dq.is_none_or(|cq| cp.id >= cq.id) {
                let Some(t) = self.unfold(l, cp)? else { break };
                l = t;
            }
            if let Some(cq) = dq && dp.is_none_or(|cp| cq.id >= cp.id) {
                let Some(t) = self.unfold(r, cq)? else { break };
                r = t;
            }
            if self.alike(l, r)? { return Ok(None); }
        }
        Ok(Some((l, r)))
    }

    /// Take one iota step without forcing the result. Leave hole matching
    /// alone, and let `choose` supply any induction hypotheses as usual.
    fn select(&mut self, t: T, call: &Call) -> Result<Option<T>> {
        let (params, at) = match self.db.kinds.get(&call.id) {
            Some(&Kind::Rec { params, prefix, indices, .. }) if self.open.is_none() =>
                (params, prefix + indices),
            Some(Kind::StructProj { .. }) => return self.project(t, call),
            _ => return Ok(None),
        };
        let Some(&target) = call.args.get(at) else { return Ok(None) };
        let Some(made) = self.as_applied(target)? else { return Ok(None) };
        let Some(&Kind::Ctor { rec, minor, ref fields }) = self.db.kinds.get(&made.id) else {
            return Ok(None);
        };
        if rec != call.id || made.args.len() != params + fields.len() { return Ok(None); }
        self.f.charge(fields.len())?;
        if fields.iter().any(|f| matches!(f, FieldDecl::Rec { .. })) { return Ok(None); }
        let mut arm = *call.args.get(minor).ok_or(Error::InvalidBlock)?;
        self.f.charge(call.args.len() - at)?;
        for &arg in made.args[params..].iter().chain(&call.args[at + 1..]) {
            arm = self.vm.apply(arm, arg)?;
        }
        Ok(Some(arm))
    }

    /// Step a saturated `StructProj` whose target unfolds (through `Def`s and
    /// outer `StructProj`s) to its structure constructor, without unfolding the
    /// projected field itself.
    fn project(&mut self, t: T, call: &Call) -> Result<Option<T>> {
        let Some(&Kind::StructProj { ctor, params, field }) = self.db.kinds.get(&call.id) else {
            return Ok(None);
        };
        let Some(&target) = call.args.get(params) else { return Ok(None) };
        if self.vm.stuck_proj.contains(&t) { return Ok(None); }
        if let Some(&u) = self.vm.unfolded.get(&t) { return Ok(Some(u)); }
        let Some(made) = self.as_made(target, ctor)? else {
            self.vm.stuck_proj.insert(t);
            return Ok(None);
        };
        let mut u = *made.get(params + field).ok_or(Error::InvalidBlock)?;
        self.f.charge(call.args.len() - params)?;
        for &x in &call.args[params + 1..] { u = self.vm.apply(u, x)?; }
        self.vm.unfolded.insert(t, u);
        Ok(Some(u))
    }

    /// The arguments of the constructor `ctor`, if unfolding definitions and
    /// stepping structure projections is enough to find it at the head of a term.
    pub(super) fn as_made(&mut self, mut t: T, ctor: u32) -> Result<Option<Arc<[T]>>> {
        self.f.enter()?;
        let r = (|| loop {
            let Some(c) = self.as_applied(t)? else { return Ok(None) };
            if c.id == ctor { return Ok(Some(c.args)); }
            if let Some(u) = self.project(t, &c)? { t = u; continue; }
            if self.db.prefix.get(c.id as usize).is_none_or(|e| e.body.is_none()) { return Ok(None); }
            let Some(u) = self.unfold(t, &c)? else { return Ok(None); };
            t = u;
        })();
        self.f.leave();
        r
    }

    /// Evaluate two terms, unless there is a quick yes.
    pub(super) fn unlike_values(&mut self, x: T, y: T) -> Result<Option<(V, V)>> {
        let Some((l, r)) = self.unlike(x, y, false)? else { return Ok(None) };
        let (l, r) = (self.force(l)?, self.force(r)?);
        self.vm.settle(x, l);
        self.vm.settle(y, r);
        Ok(Some((l, r)))
    }

    fn try_congruence(&mut self, l: T, r: T, check: impl FnOnce(&mut Self) -> Result<bool>) -> Result<bool> {
        let keys = (self.spell(l)?, self.spell(r)?);
        if self.vm.abandoned.contains(&keys) { return Ok(false); }
        // An attempt within an attempt shares its limits, and running out
        // ends both. Otherwise nested calls could each use up a full share.
        let noted = self.noted();
        if self.trying {
            let answer = check(self);
            if !matches!(answer, Ok(true)) { self.forget_noted(noted) }
            return answer;
        }
        let limit = (self.f.remaining() / 8).min(TRIAL);
        let portion = self.f.portion(limit);
        let mut whole = std::mem::replace(&mut self.f, portion);
        if let Some(count) = &mut self.count { count.settle(whole.remaining()); count.refill(limit); }
        self.trying = true;
        let answer = check(self);
        self.trying = false;
        if !matches!(answer, Ok(true)) { self.forget_noted(noted) }
        whole.charge((limit - self.f.remaining()) as usize)?;
        if let Some(count) = &mut self.count { count.settle(self.f.remaining()); count.refill(whole.remaining()); }
        self.f = whole;
        match answer {
            Err(Error::Fuel | Error::Depth | Error::Overflow) => {
                self.vm.abandoned.insert(keys);
                Ok(false)
            }
            answer => answer,
        }
    }
    fn same_spines(&mut self, p: &Call, q: &Call) -> Result<bool> {
        self.f.enter()?;
        let ty = self.const_ty(p.id, p.ls)?;
        let target = match self.db.kinds.get(&p.id) {
            Some(&Kind::StructProj { params, .. }) => Some(params),
            _ => None,
        };
        let ok = self.same_arguments(ty, &p.args, &q.args, target)?.is_some();
        self.f.leave();
        Ok(ok)
    }
    fn same_elim_nat(&mut self, xs: [T; 4], xl: &[T], ys: [T; 4], xr: &[T]) -> Result<bool> {
        self.f.enter()?;
        let ok = (|| -> Result<bool> {
            if !self.same_type(xs[3], ys[3])? { return Ok(false); }
            if !self.alike(xs[0], ys[0])? {
                let nat = self.nat()?;
                let n = self.vm.fresh(nat)?;
                let (l, r) = (self.vm.apply(xs[0], n)?, self.vm.apply(ys[0], n)?);
                if !self.same_type(l, r)? { return Ok(false); }
            }
            if !self.alike(xs[1], ys[1])? {
                let base = self.at_zero(xs[0])?;
                if !self.same_term(xs[1], ys[1], base)? { return Ok(false); }
            }
            if !self.alike(xs[2], ys[2])? {
                let step = self.step_ty(xs[0])?;
                if !self.same_term(xs[2], ys[2], step)? { return Ok(false); }
            }
            if xl.is_empty() { return Ok(true); }
            let ty = self.vm.apply(xs[0], xs[3])?;
            Ok(self.same_arguments(ty, xl, xr, None)?.is_some())
        })();
        self.f.leave();
        ok
    }
}
