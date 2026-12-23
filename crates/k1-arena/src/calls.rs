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
    /// return both terms with the definitions at their heads unfolded.
    ///
    /// They unfold one at a time, the newest first. An older definition can't
    /// mention a newer, so this is how two sides reach a call they share.
    pub(super) fn unlike(&mut self, x: T, y: T) -> Result<Option<(T, T)>> {
        if self.alike(x, y)? { return Ok(None); }
        let (mut l, mut r) = (x, y);
        while let (Some(p), Some(q)) = (self.as_call(l)?, self.as_call(r)?) {
            let order = p.id.cmp(&q.id);
            if order.is_eq() && p.ls == q.ls && p.args.len() == q.args.len() && self.try_arguments(l, r, &p, &q)? {
                return Ok(None);
            }
            // Keep a fast operation whole, so that it stays fast.
            if order.is_ge() {
                let Some(t) = self.unfold(l, &p)? else { break };
                l = t;
            }
            if order.is_le() {
                let Some(t) = self.unfold(r, &q)? else { break };
                r = t;
            }
            if self.alike(l, r)? { return Ok(None); }
        }
        Ok(Some((l, r)))
    }

    /// The arguments of the constructor `ctor`, if unfolding definitions is
    /// enough to find it at the head of a term.
    pub(super) fn as_made(&mut self, mut t: T, ctor: u32) -> Result<Option<Arc<[T]>>> {
        loop {
            let Some(c) = self.as_applied(t)? else { return Ok(None) };
            if c.id == ctor { return Ok(Some(c.args)); }
            if self.db.prefix.get(c.id as usize).is_none_or(|c| c.body.is_none()) { return Ok(None); }
            let Some(u) = self.unfold(t, &c)? else { return Ok(None) };
            t = u;
        }
    }

    /// Evaluate two terms, unless there is a quick yes.
    pub(super) fn unlike_values(&mut self, x: T, y: T) -> Result<Option<(V, V)>> {
        let Some((l, r)) = self.unlike(x, y)? else { return Ok(None) };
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
        let ok = self.same_arguments(ty, &p.args, &q.args, None)?.is_some();
        self.f.leave();
        Ok(ok)
    }
}
