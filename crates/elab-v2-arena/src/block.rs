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

    fn define(&mut self, name: SymId, value: E, ty: E) -> usize {
        let id = self.lets.len();
        self.lets.push((Some(name), self.ctx.len(), value, ty));
        id
    }

    fn read_slot(&mut self, id: usize) -> Result<(E, E)> {
        let (_, depth, value, ty) = self.lets[id];
        let lift = (self.ctx.len() - depth) as u32;
        Ok((self.a.shift(value, lift)?, self.a.shift(ty, lift)?))
    }

    pub(super) fn visible(&self, name: SymId) -> Option<usize> {
        let id = self.lets.iter().rposition(|l| l.0 == Some(name))?;
        let depth = self.lets[id].1;
        (!self.ctx[depth..].iter().any(|x| x.0 == Some(name))).then_some(id)
    }

    fn close_block(&mut self, start: usize, mut x: E) -> Result<E> {
        // Uses share the actual value. Keep even discarded versions and
        // unused proofs in the term so K1 checks deferred conversions.
        for (_, _, v, ty) in self.lets.drain(start..).rev() {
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

    fn statements(&mut self, ss: &[s::StmtId], slots: &mut Vec<usize>, tail: Option<(Index, E)>,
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
                Stmt::While(..) => return Err(Box::<Error>::from(
                    "K1 requires a bound, fuel or decreasing measure for while. Use for over Nat or List."
                ).at(stmt.span)),
                Stmt::Return(_) => return Err(Box::<Error>::from("use a block tail expression instead of return").at(stmt.span)),
                Stmt::For { .. } | Stmt::Eval(_) => {
                    let visible: Vec<_> = slots.iter().copied().filter(|&id| {
                        let name = self.lets[id].0.unwrap();
                        self.visible(name) == Some(id)
                            && !matches!(stmt.kind, Stmt::For { capture, .. } if name == capture.kind)
                    }).collect();
                    let initial = self.pack(&visible)?;
                    let state = match stmt.kind {
                        Stmt::For { iter, capture, body } =>
                            self.for_loop(iter, capture.kind, body, &visible, initial, d + 1),
                        Stmt::Eval(i) => self.conditional(i, &visible, initial.1, d + 1),
                        _ => unreachable!(),
                    }.map_err(|e| e.at(stmt.span))?;
                    if visible.is_empty() {
                        // Even an empty state must check both branches.
                        self.lets.push((None, self.ctx.len(), state, initial.1));
                    }
                    self.unpack(state, &visible, slots)?;
                }
            }
        }
        Ok(())
    }

    fn pack(&mut self, slots: &[usize]) -> Result<(E, E)> {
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

    fn state_body(&mut self, block: Index, input: &[usize], loop_body: bool, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let X::Block(ss, tail) = &self.ast[block].kind else { return Err("expected block".into()) };
        let start = self.lets.len();
        let mut slots = input.to_vec();
        if loop_body {
            let state = self.a.put(Var(0))?;
            self.unpack(state, input, &mut slots)?;
        }
        self.statements(ss, &mut slots, None, d)?;
        let mut result = self.pack(&slots[..input.len()])?.0;
        if let Some(i) = tail {
            let unit = self.a.put(Unit(0))?;
            let v = self.check(*i, unit, d)?;
            let body = self.a.shift(result, 1)?;
            let f = self.a.put(Lam(unit, body))?;
            result = self.a.put(App(f, v))?;
        }
        self.close_block(start, result)
    }

    fn conditional(&mut self, i: Index, slots: &[usize], ty: E, d: usize) -> Result<E> {
        let X::If { cond, capture: None, yes, no } = self.ast[i].kind else {
            return Err(Box::<Error>::from("expected if without a capture").at(self.ast[i].span))
        };
        let (x, t) = self.infer(cond, d)?;
        let t = self.a.whnf(self.module, t, d)?;
        let (elim, false_first, _, _) = self.state_elim(t, ty, false, d)
            .map_err(|e| e.at(self.ast[cond].span))?;
        let a = self.state_body(yes, slots, false, d)?;
        let b = self.state_body(no, slots, false, d)?;
        self.a.apply(elim, &if false_first { [b, a, x] } else { [a, b, x] })
    }

    fn for_loop(&mut self, iter: Index, capture: SymId, body: Index, slots: &[usize],
        (initial, ty): (E, E), d: usize) -> Result<E>
    {
        let (x, t) = self.infer(iter, d)?;
        let t = self.a.whnf(self.module, t, d)?;
        let n = self.ctx.len();
        ensure(n + 4 < 64, "telescope too long")?;
        let lifted = self.a.shift(ty, 1)?;
        if self.a.get(t) == Nat {
            let motive = self.a.put(Lam(t, lifted))?;
            self.ctx.push((Some(capture), t));
            self.ctx.push((None, lifted));
            let next = self.state_body(body, slots, true, d)?;
            let step = self.a.bind(&self.ctx[n..], next)?;
            self.ctx.truncate(n);
            return self.a.put(ElimNat(motive, initial, step, x))
        }

        // Fold into S -> S. The tail consumes the updated head state.
        let transform = self.a.put(Pi(ty, lifted))?;
        let (elim, empty_first, element, option) = self.state_elim(t, transform, true, d)
            .map_err(|e| e.at(self.ast[iter].span))?;
        let v = self.a.put(Var(0))?;
        let base = self.a.put(Lam(ty, v))?;
        self.ctx.push((Some(capture), element.unwrap()));
        if !option {
            self.ctx.push((None, self.a.shift(t, 1)?));
            self.ctx.push((None, self.a.shift(transform, 2)?));
        }
        self.ctx.push((None, self.a.shift(ty, (self.ctx.len() - n) as u32)?));
        let mut next = self.state_body(body, slots, true, d)?;
        if !option {
            let ih = self.a.put(Var(1))?;
            next = self.a.put(App(ih, next))?;
        }
        let step = self.a.bind(&self.ctx[n..], next)?;
        self.ctx.truncate(n);
        self.a.apply(elim, &if empty_first { [base, step, x, initial] } else { [step, base, x, initial] })
    }
}
