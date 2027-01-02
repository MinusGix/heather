//! Compare two terms with holes, for whoever wants to fill them. A hole is a
//! variable of the context. Where one side is a hole, or can't go on without
//! one, the two sides there are noted, and the comparison takes them as equal.
//!
//! This is a question about terms. Nothing that checks a declaration sets
//! [Checker::open], and without it every comparison is as if this file weren't here.
use super::*;
use value::{T, V, Val};

/// Two sides that agree if the holes are filled the right way.
#[derive(Clone, Debug)]
pub struct Pair {
    /// The types of the variables bound around them, after those of the context.
    pub under: Vec<k1::Expr>,
    pub left: k1::Expr,
    pub right: k1::Expr,
}
pub(super) struct Open {
    /// The holes, as variables of the evaluator.
    holes: Vec<u32>,
    /// How many variables the question came with.
    outer: usize,
    noted: Vec<(Vec<E>, E, E)>,
    /// The two numbers just compared differ whatever the holes are.
    apart: bool,
}

impl Arena {
    /// What has to agree for `a` and `b` to be equal, or `None` if they differ
    /// however the holes are filled. `holes` are positions in `ctx`.
    pub fn matching(
        &mut self, params: u16, ctx: &[k1::Expr], holes: &[usize], (a, b): (&k1::Expr, &k1::Expr), fuel: &mut Fuel,
    ) -> Result<Option<Vec<Pair>>> {
        self.transaction_metered(params, fuel, |c| {
            c.enter(ctx)?;
            let (a, b) = (c.db.import(a)?, c.db.import(b)?);
            let holes = holes.iter().map(|&i| c.vm.ctx.get(i).map(|l| l.var).ok_or(Error::Unbound(0))).collect::<Result<_>>()?;
            c.open = Some(Open { holes, outer: ctx.len(), noted: vec![], apart: false });
            if !c.same_closed(a, b)? { return Ok(None); }
            let noted = c.open.take().map_or(vec![], |o| o.noted);
            noted.into_iter().map(|(under, l, r)| Ok(Pair {
                under: under.into_iter().map(|e| c.db.export(e)).collect::<Result<_>>()?,
                left: c.db.export(l)?,
                right: c.db.export(r)?,
            })).collect::<Result<_>>().map(Some)
        })
    }
    /// Like [`Arena::matching`], constructing inputs directly as arena IDs and
    /// reading back noted `(under, left, right)` pairs before scratch rewind.
    pub fn matching_with<S, R>(
        &mut self,
        params: u16,
        holes: &[usize],
        fuel: &mut Fuel,
        state: &mut S,
        build: impl FnOnce(&mut S, &mut Arena) -> Result<(Vec<E>, E, E)>,
        read: impl FnOnce(&mut S, &Arena, &[(Vec<E>, E, E)]) -> Result<R>,
    ) -> Result<Option<R>> {
        self.transaction_metered(params, fuel, |c| {
            let (ctx, a, b) = build(state, c.db)?;
            c.db.validate_ids(&[a, b])?;
            c.enter_ids(&ctx)?;
            let holes = holes.iter().map(|&i| c.vm.ctx.get(i).map(|l| l.var).ok_or(Error::Unbound(0))).collect::<Result<_>>()?;
            c.open = Some(Open { holes, outer: ctx.len(), noted: vec![], apart: false });
            if !c.same_closed(a, b)? { return Ok(None); }
            let noted = c.open.take().map_or(vec![], |o| o.noted);
            read(state, c.db, &noted).map(Some)
        })
    }
}

impl Checker<'_> {
    pub(super) fn noted(&self) -> usize { self.open.as_ref().map_or(0, |o| o.noted.len()) }
    /// Go back to the first `n` pairs, since the others came from an attempt
    /// that failed.
    pub(super) fn forget_noted(&mut self, n: usize) {
        if let Some(open) = &mut self.open { open.noted.truncate(n) }
    }
    /// One side was zero, and the other a successor.
    pub(super) fn set_apart(&mut self) {
        if let Some(open) = &mut self.open { open.apart = true }
    }
    fn note(&mut self, x: T, y: T) -> Result<()> {
        let pair = (self.quote_delayed(x)?, self.quote_delayed(y)?);
        let Some(open) = &mut self.open else { return Ok(()) };
        let under = self.vm.ctx[open.outer..].iter().map(|l| l.term).collect();
        open.noted.push((under, pair.0, pair.1));
        Ok(())
    }

    pub(super) fn is_hole(&self, v: V) -> bool {
        let Some(open) = &self.open else { return false };
        let head = match self.vm.val(v) { Val::App { head, .. } => head, _ => v };
        matches!(self.vm.val(head), Val::Var(i) if open.holes.contains(&i))
    }
    /// Whether one of two terms is a hole, or a call of one. They are noted then.
    pub(super) fn fills(&mut self, x: T, y: T) -> Result<bool> {
        if self.open.is_none() { return Ok(false); }
        let (l, r) = (self.force(x)?, self.force(y)?);
        let found = self.is_hole(l) || self.is_hole(r);
        if found { self.note(x, y)?; }
        Ok(found)
    }
    /// The same for terms that are equal whatever they are. Their value doesn't
    /// matter, so this doesn't evaluate them.
    pub(super) fn fills_written(&mut self, x: T, y: T) -> Result<()> {
        if self.open.is_none() { return Ok(()); }
        if self.written_hole(x)? || self.written_hole(y)? { self.note(x, y)?; }
        Ok(())
    }
    /// Two terms that differ may still agree once a hole is filled that one of
    /// them waits for. In place of what was noted since `n`, note the two.
    pub(super) fn put_off(&mut self, x: T, y: T, n: usize) -> Result<bool> {
        let Some(open) = &mut self.open else { return Ok(false) };
        if std::mem::take(&mut open.apart) { return Ok(false); }
        self.forget_noted(n);
        // Inside an attempt, the calls around these are evaluated next.
        if self.trying { return Ok(false); }
        let (l, r) = (self.force(x)?, self.force(y)?);
        let found = self.waits(l)? || self.waits(r)?;
        if found { self.note(x, y)?; }
        Ok(found)
    }
    /// Whether evaluation stopped at a hole.
    fn waits(&mut self, mut v: V) -> Result<bool> {
        loop {
            self.f.tick()?;
            if self.is_hole(v) { return Ok(true); }
            let on = match self.vm.val(v) {
                Val::Node(Fst | Snd | UnsquashEmpty, xs) => xs[0],
                Val::Node(ElimEmpty | ElimSEmpty, xs) => xs[1],
                Val::Node(J | ElimSquash, xs) => xs[2],
                Val::Node(ElimNat, xs) => xs[3],
                Val::Plus(_, x) => x,
                Val::App { .. } => {
                    let (head, xs) = self.vm.spine(v);
                    let Val::Const(id, _) = self.vm.val(head) else { return Ok(false) };
                    if self.db.fast.contains_key(&id) {
                        // Any of its arguments can be what it waits for.
                        self.f.enter()?;
                        let mut found = false;
                        for x in xs {
                            let x = self.force(x)?;
                            found = found || self.waits(x)?;
                        }
                        self.f.leave();
                        return Ok(found);
                    }
                    let Some(&x) = self.target_of(id).and_then(|i| xs.get(i)) else { return Ok(false) };
                    x
                }
                _ => return Ok(false),
            };
            v = self.force(on)?;
        }
    }

    /// Compare under a binder. What is noted there mentions its variable, which
    /// then has to be one of the context.
    pub(super) fn under<R>(&mut self, dom: T, k: impl FnOnce(&mut Self, T) -> Result<R>) -> Result<R> {
        if self.open.is_none() {
            let x = self.vm.fresh(dom)?;
            return k(self, x);
        }
        let dom = self.quote_delayed(dom)?;
        let x = self.enter_local(dom)?;
        let r = k(self, x);
        self.vm.ctx.pop();
        r
    }
}
