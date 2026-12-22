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
                Stmt::While(..) if decreases::loop_measure(self.ast,id).is_none() => return Err(Box::<Error>::from(
                    "K1 requires a bound, fuel or decreasing measure for while. Use for over Nat or List."
                ).at(stmt.span)),
                Stmt::Return(_) => return Err(Box::<Error>::from("use a block tail expression instead of return").at(stmt.span)),
                Stmt::While(..) | Stmt::For { .. } | Stmt::Eval(_) => {
                    let visible: Vec<_> = slots.iter().copied().filter(|&id| {
                        let name = self.lets[id].0.unwrap();
                        self.visible(name) == Some(id)
                            && !matches!(stmt.kind, Stmt::For { capture, .. } if name == capture.kind)
                    }).collect();
                    let initial = self.pack(&visible)?;
                    let state = match stmt.kind {
                        Stmt::While(cond,body) => self.while_loop(cond,body,
                            decreases::loop_measure(self.ast,id).unwrap(),&visible,initial.1,d+1),
                        Stmt::For { iter, capture, body } =>
                            self.for_loop(iter, capture.kind, body, &visible, initial, d + 1),
                        Stmt::Eval(i) => self.branches(i, &visible, initial.1, d + 1),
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

    fn fold_elim(&mut self, ty: E, result: E, sequence: bool, d: usize) -> Result<(E, bool, Option<E>, bool)> {
        let s = self.state_shape(ty, sequence)?;
        Ok((self.state_elim(ty, result, d)?, s.base_first, s.element, s.option))
    }
    fn branches(&mut self, i: Index, slots: &[usize], ty: E, d: usize) -> Result<E> {
        let X::If { cond, capture, yes, no } = self.ast[i].kind else {
            return Err(Box::<Error>::from("expected an `if` statement").at(self.ast[i].span))
        };
        let c = self.condition(cond, d)?;
        self.choose(&c, ty, [yes, no], capture.map(|n| n.kind),
            &mut |el, b, _| el.state_body(if b { yes } else { no }, slots, false, d), d)
    }

    // Nat order is propositional. Decide positivity by Nat elimination.
    // For a Bool guard, split on the measure and retain the actual guard
    // in the successor arm. The zero arm may stop only if it computes False.
    fn loop_guard(&mut self, cond: Index, old: E, d: usize) -> Result<(E,Option<(E,E)>)> {
        let zero = |i: Index| matches!(self.ast[i].kind, X::Nat(s) if self.ast[s] == "0")
            || self.unbound(i,"Zero");
        let guard = match self.ast[strip_wrappers(self.ast,cond)].kind {
            X::Binary(op @ (Binary::Gt | Binary::Ne),x,y)
                if zero(y) && self.module.designated(&op).is_none() => Some(x),
            X::Binary(op @ (Binary::Lt | Binary::Ne),y,x)
                if zero(y) && self.module.designated(&op).is_none() => Some(x),
            _ => None,
        };
        if let Some(x) = guard {
            return Ok((self.check(x,E::NAT,d)?,None))
        }
        let (test,ty) = self.infer(cond,d)?;
        let ty = self.a.whnf(self.module,ty,d)?;
        if self.a.get(ty) == Nat { return Ok((test,None)) }
        let m = self.a.shift(old,1)?;
        let (elim,false_first,_,_) = self.fold_elim(ty,E::NAT,false,d)
            .map_err(|e| e.at(self.ast[cond].span))?;
        let z = self.a.put(Zero)?;
        let one = self.a.put(Succ(z))?;
        let decision = self.a.apply(elim,&if false_first { [z,one,test] } else { [one,z,test] })?;
        let family = self.a.abstract_vars(decision,&[m])?;
        let at_zero = self.a.sub(family,z)?;
        let reduced = self.a.whnf(self.module,at_zero,d)?;
        ensure(matches!(self.a.get(reduced),Zero | Lit(0)),
            "while guard must reduce to False at measure zero").map_err(|e| e.at(self.ast[cond].span))?;
        Ok((m,Some((test,ty))))
    }

    // Close the local step over the enclosing telescope and one fresh
    // variable per visible slot. Only the slots change on a back edge.
    fn while_loop(&mut self, cond: Index, body: Index, measure: Index, slots: &[usize],
        ty: E, d: usize) -> Result<E>
    {
        let state = self.module.tactics.as_ref().filter(|s| s.dispatching)
            .ok_or("decreasing while needs arithmetic")?;
        let sup = state.decreases.ok_or("decreasing while needs Acc")?;
        let lt = state.omega.as_ref().unwrap().lt;
        let outer = self.ctx.len();
        let start = self.lets.len();
        let n = outer + slots.len();
        ensure(n + 4 < 64, "telescope too long")?;
        let mut initial = (0..outer).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
        let mut live = vec![];
        for &slot in slots {
            let (x,t) = self.read_slot(slot)?;
            initial.push(x);
            live.push((self.lets[slot].0.unwrap(),t));
        }
        let mut input = vec![];
        for (i,&(name,t)) in live.iter().enumerate() {
            let dom = self.a.shift(t,i as u32)?;
            self.ctx.push((None,dom));
            let value = self.a.put(Var(0))?;
            let lifted = self.a.shift(dom,1)?;
            input.push(self.define(name,value,lifted));
        }
        let old = self.check(measure,E::NAT,d)?;
        let result = self.a.shift(ty,slots.len() as u32)?;
        self.resolve()?;
        let kernel = |a: &mut Arena, x| {
            let x = a.zonk(x)?;
            a.kernel_expr(x,&mut Default::default(),0)
        };
        let doms = self.ctx.iter().map(|&(_,t)| kernel(self.a,t)).collect::<Result<Vec<_>>>()?;
        let level = self.carrier_level(result,d)?;
        let level = self.a.levels.tactic_level(level)?;
        let ret = kernel(self.a,result)?;
        let m = kernel(self.a,old)?;
        let callback = decreases::callback_ty(&doms,&ret,&m,lt)?;
        let rec = self.a.proof(self.module,&callback,&mut Default::default(),d)?;
        self.ctx.push((None,rec));

        let (x,condition) = self.loop_guard(cond,old,d)?;
        let unchanged = self.pack(&input)?.0;
        let v = self.a.put(Var(0))?;
        let lifted = self.a.shift(x,1)?;
        let eq = self.a.put(Id(E::NAT,lifted,v))?;
        let output = self.a.shift(result,3)?;
        let family = self.a.put(Pi(eq,output))?;
        let motive = self.a.put(Lam(E::NAT,family))?;
        let z = self.a.put(Zero)?;
        let stop = self.a.put(Id(E::NAT,x,z))?;
        let initial_state = self.a.shift(unchanged,1)?;
        let base = self.a.put(Lam(stop,initial_state))?;
        self.ctx.push((None,E::NAT));
        let succ = self.a.put(Succ(v))?;
        let hypothesis = self.a.put(Id(E::NAT,lifted,succ))?;
        self.ctx.push((None,hypothesis));
        let mut next = input.clone();
        let test = self.a.shift(x,2)?;
        for (slot,&(name,t)) in next.iter_mut().zip(&live) {
            let (value,_) = self.read_slot(*slot)?;
            if self.a.get(value) == self.a.get(test) {
                let value = self.a.shift(succ,1)?;
                let t = self.a.shift(t,(slots.len()+3) as u32)?;
                *slot = self.define(name,value,t);
            }
        }
        let X::Block(ss,tail) = &self.ast[body].kind else { return Err("expected loop block".into()) };
        let block = self.lets.len();
        self.statements(ss,&mut next,None,d+1)?;
        if let Some(i) = tail {
            let unit = self.a.put(Unit(0))?;
            let v = self.check(*i,unit,d)?;
            self.lets.push((None,self.ctx.len(),v,unit));
        }
        let values = next[..slots.len()].iter().map(|&id| self.read_slot(id)).collect::<Result<Vec<_>>>()?;
        // Body-local bindings must not shadow the measure at the back edge.
        let locals = self.lets.split_off(block);
        for (&(name,_),&(v,t)) in live.iter().zip(&values) { self.define(name,v,t); }
        let new = self.check(measure,E::NAT,d)?;
        // Expose a predecessor defined by a match or a local function.
        // Preserve the arithmetic symbols consumed by omega.
        let (head,_) = self.a.head_args(new);
        let new = if matches!(head,Global(id,_) if self.module.operations().is_some_and(|ops| ops.contains(&id))) {
            new
        } else { self.a.whnf(self.module,new,d)? };
        self.lets.truncate(block);
        self.lets.extend(locals);
        let old = self.a.shift(old,3)?;
        let op = self.a.put(Global(lt,0))?;
        let goal = self.a.apply(op,&[new,old])?;
        let proof = self.by_call("omega",&[],goal,d).map_err(|mut e| {
            e.message = format!("while decrease proof failed: {}",e.message);
            e.at(self.ast[measure].span)
        })?;
        let mut args = (slots.len()+3..n+3).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
        args.extend(values.iter().map(|v| v.0));
        args.push(proof);
        let callback = self.a.put(Var(2))?;
        let call = self.a.apply(callback,&args)?;
        let call = self.close_block(block,call)?;
        self.ctx.truncate(n+1);
        let call = if let Some((test,ty)) = condition {
            let out = self.a.shift(result,1)?;
            let (elim,false_first,_,_) = self.fold_elim(ty,out,false,d)?;
            let elim = self.a.shift(elim,2)?;
            let test = self.a.shift(test,2)?;
            let stop = self.a.shift(unchanged,2)?;
            self.a.apply(elim,&if false_first { [stop,call,test] } else { [call,stop,test] })?
        } else { call };
        let arm = self.a.put(Lam(hypothesis,call))?;
        let ih = self.a.shift(motive,1)?;
        let ih = self.a.put(App(ih,v))?;
        let arm = self.a.shift(arm,1)?;
        let arm = self.a.put(Lam(ih,arm))?;
        let step = self.a.put(Lam(E::NAT,arm))?;
        let fold = self.a.put(ElimNat(motive,base,step,x))?;
        let refl = self.a.put(Refl(E::NAT,x))?;
        let body = self.a.put(App(fold,refl))?;
        self.lets.truncate(start);
        let step = self.a.bind(self.ctx,body)?;
        let step = kernel(self.a,step)?;
        self.ctx.truncate(outer);
        let (wrapper,_) = decreases::wrapper(sup,lt,level,&doms,&ret,&m,step)?;
        let wrapper = doms.into_iter().rev().fold(wrapper,|b,a| k::Node::Lam(a,b).expr());
        let f = self.a.proof(self.module,&wrapper,&mut Default::default(),d)?;
        self.a.apply(f,&initial)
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
        let (elim, empty_first, element, option) = self.fold_elim(t, transform, true, d)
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
