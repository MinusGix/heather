//! A slot points at the latest immutable let for a mutable local. Branches
//! copy the indices, then return only the slots they inherited.
use super::*;
use s::Stmt;

impl Elab<'_, '_> {
    pub(super) fn check_body(&mut self, i: Index, ty: E, params: &[s::Node<s::Param>]) -> Result<E> {
        if let X::Block(ss, tail) = &self.ast[i].kind
            && !ss.is_empty() && params.iter().any(|p| p.kind.mode == Mode::Mut)
        {
            return self.local_block(ss, *tail, Some(ty), params, 1)
                .map(|r| r.0).map_err(|e| e.at(self.ast[i].span));
        }
        self.check_at(i, ty, 0, true)
    }

    pub(super) fn define(&mut self, name: SymId, value: E, ty: E) -> usize {
        let id = self.lets.len();
        self.lets.push((Some(name), self.ctx.len(), value, ty));
        id
    }

    pub(super) fn read_slot(&mut self, id: usize) -> Result<(E, E)> {
        let (_, depth, value, ty) = self.lets[id];
        let lift = (self.ctx.len() - depth) as u32;
        Ok((self.a.shift(value, lift)?, self.a.shift(ty, lift)?))
    }

    pub(super) fn visible(&self, name: SymId) -> Option<usize> {
        let id = self.lets.iter().rposition(|l| l.0 == Some(name))?;
        let depth = self.lets[id].1;
        (!self.ctx[depth..].iter().any(|x| x.0 == Some(name))).then_some(id)
    }

    fn close_block(&mut self, start: usize, x: E) -> Result<E> {
        let x = self.closed_block(start, x);
        self.lets.truncate(start);
        x
    }

    pub(super) fn closed_block(&mut self, start: usize, mut x: E) -> Result<E> {
        // Uses share the actual value. Keep even discarded versions and
        // unused proofs in the term so K1 checks deferred conversions.
        for &(_, _, v, ty) in self.lets[start..].iter().rev() {
            let body = self.a.shift(x, 1)?;
            let f = self.a.put(Lam(ty, body))?;
            x = self.a.put(App(f, v))?;
        }
        Ok(x)
    }

    pub(super) fn local_block(&mut self, ss: &[s::StmtId], tail: Option<Index>, goal: Option<E>,
        params: &[s::Node<s::Param>], d: usize) -> Result<(E, E)>
    {
        let start = self.lets.len();
        let mut slots = vec![];
        for (j, p) in params.iter().enumerate() {
            if p.kind.mode == Mode::Mut {
                let i = (self.ctx.len() - j) as u32;
                let v = self.a.put(Var(i - 1))?;
                let ty = self.a.shift(self.ctx[j].1, i)?;
                slots.push(self.define(p.kind.name.kind, v, ty));
            }
        }
        self.statements(ss, &mut slots, tail.zip(goal), d)?;
        let (x, ty) = match (tail, goal) {
            (Some(i), Some(t)) => (self.check(i, t, d)?, t),
            (Some(i), None) => self.infer(i, d)?,
            (None, _) => {
                let unit = self.a.put(Unit(0))?;
                if let Some(t) = goal { self.a.attempt(self.module, unit, t, true)?; }
                (self.a.put(Triv(0))?, unit)
            }
        };
        Ok((self.close_block(start, x)?, ty))
    }

    pub(super) fn statements(&mut self, ss: &[s::StmtId], slots: &mut Vec<usize>, tail: Option<(Index, E)>,
        d: usize) -> Result<()>
    {
        for (j, &id) in ss.iter().enumerate() {
            self.a.tick(d)?;
            let stmt = &self.ast[id];
            match stmt.kind {
                Stmt::Bind { binding, name, ty, value } => {
                    let expected = if let Some(i) = ty { Some(self.ty(i, d)?.0) }
                        else { tail.filter(|&(i, _)| j + 1 == ss.len()
                            && self.name(i) == Some(self.ast[name.kind])).map(|t| t.1) };
                    let (v, t) = if let Some(t) = expected { (self.check(value, t, d)?, t) }
                        else { self.infer(value, d)? };
                    let id = self.define(name.kind, v, t);
                    if binding == s::Binding::Var { slots.push(id); }
                }
                Stmt::Assign(lhs, rhs) => {
                    let invalid = || Box::<Error>::from("assignment requires a local var in this block")
                        .at(self.ast[lhs].span);
                    let X::Path(path) = &self.ast[lhs].kind else { return Err(invalid()) };
                    let [name] = path.as_slice() else { return Err(invalid()) };
                    let id = self.visible(name.kind).ok_or_else(invalid)?;
                    let slot = slots.iter_mut().find(|s| **s == id).ok_or_else(invalid)?;
                    let ty = self.read_slot(id)?.1;
                    let v = self.check(rhs, ty, d)?;
                    *slot = self.define(name.kind, v, ty);
                }
                Stmt::While(..) if decreases::loop_measure(self.ast,id).is_none() => return Err(Box::<Error>::from(
                    "K1 requires a bound, fuel or decreasing measure for while. Use for over Nat or List."
                ).at(stmt.span)),
                Stmt::Return(_) => return Err(Box::<Error>::from("use a block tail expression instead of return").at(stmt.span)),
                Stmt::While(cond, body) => {
                    let measure = decreases::loop_measure(self.ast, id).unwrap();
                    self.update(slots, vec![cond, body], None, |el, inner, _| el
                        .library_loop(id, loops::Head::While(cond, measure), body, inner, d + 1)
                        .map_err(|e| e.at(stmt.span)))?;
                }
                Stmt::For { iter, capture, body } => {
                    self.update(slots, vec![body], Some(capture.kind), |el, inner, _| el.counted(iter, capture.kind, d + 1)
                        .and_then(|head| el.library_loop(id, head, body, inner, d + 1))
                        .map_err(|e| e.at(stmt.span)))?;
                }
                Stmt::Eval(i) => self.if_statement(i, slots, d)?,
            }
        }
        Ok(())
    }

    /// An `if` as a statement.
    fn if_statement(&mut self, i: Index, slots: &mut [usize], d: usize) -> Result<()> {
        let span = self.ast[i].span;
        self.update(slots, vec![i], None, |el, inner, ty| el.branches(i, inner, ty, d + 1).map_err(|e| e.at(span)))
    }

    /// The last expression in the block of an `if` or a loop. It has no value
    /// to give, so an `if` there is a statement.
    pub(super) fn last(&mut self, i: Index, slots: &mut [usize], d: usize) -> Result<()> {
        if matches!(self.ast[i].kind, X::If { .. }) { return self.if_statement(i, slots, d) }
        let unit = self.a.put(Unit(0))?;
        let v = self.check(i, unit, d)?;
        self.lets.push((None, self.ctx.len(), v, unit));
        Ok(())
    }

    /// Give the variables that `inside` assigns new values, from a term for
    /// all of them together. One named `hidden` is another variable there.
    fn update(&mut self, slots: &mut [usize], inside: Vec<Index>, hidden: Option<SymId>,
        state: impl FnOnce(&mut Self, &[usize], E) -> Result<E>) -> Result<()>
    {
        let mut inner = self.assigned(inside, slots);
        inner.retain(|&id| self.visible(self.lets[id].0.unwrap()) == Some(id) && self.lets[id].0 != hidden);
        let ty = self.pack(&inner)?.1;
        let state = state(self, &inner, ty)?;
        // Even an empty state must check both branches.
        if inner.is_empty() { self.lets.push((None, self.ctx.len(), state, ty)); }
        self.unpack(state, &inner, slots)
    }

    pub(super) fn pack(&mut self, slots: &[usize]) -> Result<(E, E)> {
        let Some((&last, rest)) = slots.split_last() else {
            return Ok((self.a.put(Triv(0))?, self.a.put(Unit(0))?))
        };
        let (mut value, mut ty) = self.read_slot(last)?;
        for &slot in rest.iter().rev() {
            let (x, a) = self.read_slot(slot)?;
            let b = self.a.shift(ty, 1)?;
            ty = self.a.put(Sigma(a, b))?;
            value = self.a.put(Pair(ty, x, value))?;
        }
        Ok((value, ty))
    }

    fn unpack(&mut self, mut state: E, visible: &[usize], slots: &mut [usize]) -> Result<()> {
        let mut remaining = visible.iter().peekable();
        for slot in slots {
            if remaining.peek().copied() != Some(&*slot) { continue }
            remaining.next();
            let last = remaining.peek().is_none();
            let ty = self.read_slot(*slot)?.1;
            let value = if last { state } else { self.a.put(Fst(state))? };
            *slot = self.define(self.lets[*slot].0.unwrap(), value, ty);
            if last { break }
            state = self.a.put(Snd(state))?;
        }
        Ok(())
    }

    fn state_body(&mut self, block: Index, input: &[usize], d: usize) -> Result<E> {
        self.a.tick(d)?;
        let X::Block(ss, tail) = &self.ast[block].kind else { return Err("expected block".into()) };
        let start = self.lets.len();
        let mut slots = input.to_vec();
        self.statements(ss, &mut slots, None, d)?;
        if let Some(i) = tail { self.last(*i, &mut slots, d)?; }
        let result = self.pack(&slots[..input.len()])?.0;
        self.close_block(start, result)
    }

    fn branches(&mut self, i: Index, slots: &[usize], ty: E, d: usize) -> Result<E> {
        let X::If { cond, capture, yes, no } = self.ast[i].kind else {
            return Err(Box::<Error>::from("expected an `if` statement").at(self.ast[i].span))
        };
        let c = self.condition(cond, d)?;
        self.choose(&c, ty, [yes, no], capture.map(|n| n.kind),
            &mut |el, b, _| el.state_body(if b { yes } else { no }, slots, d), d)
    }
}
