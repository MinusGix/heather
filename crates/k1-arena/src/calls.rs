//! Compare calls before unfolding them. Two calls of one definition are equal
//! when their arguments are, and unfolding a program can cost far more than
//! comparing what it was given.
//!
//! This only finds a quick yes, by congruence. After a "no", or after running
//! out of the fuel set aside for trying, the caller evaluates both as before.
use super::*;
use value::{Call, T, V};

/// The most fuel to spend on the arguments of one pair of calls. A definition
/// may ignore an argument that would take forever to evaluate.
const TRIAL: u64 = 1 << 20;

impl Checker<'_> {
    /// Look for a quick yes, and return `None` if there is one. Otherwise
    /// return both terms with projection redexes and head definitions stepped.
    ///
    /// Same-head argument congruence runs before stepping projections or
    /// unfolding definitions. Reducible `StructProj` redexes (such as class
    /// method projections over an instance) step before unfolding any `Def`,
    /// exposing the projected field without unfolding it.
    fn is_def(&self, id: u32) -> bool {
        self.db.prefix.get(id as usize).is_some_and(|e| e.body.is_some())
    }
    fn is_reducible(&self, id: u32) -> bool {
        self.is_def(id) || matches!(
            self.db.kinds.get(&id),
            Some(Kind::StructProj { .. } | Kind::Rec { .. } | Kind::Proj { .. })
        )
    }

    pub(super) fn unlike(&mut self, x: T, y: T, before_eta: bool) -> Result<Option<(T, T)>> {
        if self.alike(x, y)? { return Ok(None); }
        let (mut l, mut r) = (x, y);
        loop {
            let (p, q) = (self.as_applied(l)?, self.as_applied(r)?);
            if let (Some(p), Some(q)) = (&p, &q)
                && p.id == q.id && p.ls == q.ls && p.args.len() == q.args.len()
                && (before_eta || self.is_reducible(p.id))
                && !self.hole_proj_vs_ctor(p, q)?
                && self.try_arguments(l, r, p, q)?
            {
                return Ok(None);
            }
            let pl = match &p {
                Some(p) if self.open.is_none() || !self.written_hole(r)? => self.project(l, p)?,
                _ => None,
            };
            let pr = match &q {
                Some(q) if self.open.is_none() || !self.written_hole(l)? => self.project(r, q)?,
                _ => None,
            };
            if pl.is_some() || pr.is_some() {
                if let Some(t) = pl { l = t; }
                if let Some(t) = pr { r = t; }
                if self.alike(l, r)? { return Ok(None); }
                continue;
            }
            let (Some(p), Some(q)) = (p, q) else { break };
            let (dp, dq) = (self.is_def(p.id), self.is_def(q.id));
            if !dp && !dq { break; }
            // Keep a fast operation whole, so that it stays fast.
            if dp && (!dq || p.id >= q.id) {
                let Some(t) = self.unfold(l, &p)? else { break };
                l = t;
            }
            if dq && (!dp || q.id >= p.id) {
                let Some(t) = self.unfold(r, &q)? else { break };
                r = t;
            }
            if self.alike(l, r)? { return Ok(None); }
        }
        Ok(Some((l, r)))
    }

    fn hole_proj_vs_ctor(&mut self, p: &Call, q: &Call) -> Result<bool> {
        if self.open.is_none() { return Ok(false); }
        let Some(&Kind::StructProj { params, .. }) = self.db.kinds.get(&p.id) else { return Ok(false) };
        let (Some(&a), Some(&b)) = (p.args.get(params), q.args.get(params)) else { return Ok(false) };
        Ok(self.written_hole(a)? != self.written_hole(b)?)
    }

    /// Step a saturated `StructProj` whose target unfolds (through `Def`s and
    /// outer `StructProj`s) to its structure constructor, without unfolding the
    /// projected field itself.
    fn project(&mut self, t: T, call: &Call) -> Result<Option<T>> {
        let Some(&Kind::StructProj { ctor, params, field }) = self.db.kinds.get(&call.id) else {
            return Ok(None);
        };
        let Some(&target) = call.args.get(params) else { return Ok(None) };
        if let Some(&u) = self.vm.unfolded.get(&t) { return Ok(Some(u)); }
        let Some(made) = self.as_made(target, ctor)? else { return Ok(None) };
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
            let Some(u) = self.unfold(t, &c)? else { return Ok(None) };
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

    fn try_arguments(&mut self, l: T, r: T, p: &Call, q: &Call) -> Result<bool> {
        let keys = (self.spell(l)?, self.spell(r)?);
        if self.vm.abandoned.contains(&keys) { return Ok(false); }
        // An attempt within an attempt shares its limits, and running out
        // ends both. Otherwise nested calls could each use up a full share.
        let noted = self.noted();
        if self.trying {
            let answer = self.same_spines(p, q);
            if !matches!(answer, Ok(true)) { self.forget_noted(noted) }
            return answer;
        }
        let limit = (self.f.remaining() / 8).min(TRIAL);
        let portion = self.f.portion(limit);
        let mut whole = std::mem::replace(&mut self.f, portion);
        if let Some(count) = &mut self.count { count.settle(whole.remaining()); count.refill(limit); }
        self.trying = true;
        let answer = self.same_spines(p, q);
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
}
