use super::*;
use s::Stmt;

// Each slot holds the context level of its latest immutable definition.
// Keep shadowed slots so a branch can still return their pre-shadow values.
type Slots = Vec<usize>;

impl Elab<'_> {
    fn define(&mut self, name: Option<SymId>, value: E, ty: E) -> usize {
        let level = self.ctx.len();
        self.ctx.definitions.insert(level, LocalDef {
            value, lifted: Default::default(), used: Default::default(),
        });
        self.ctx.push(name,ty);
        level
    }

    fn close_block(&mut self, start: usize, (mut t,mut u): (E,E)) -> Result<(E,E)> {
        for level in (start..self.ctx.len()).rev() {
            let LocalDef { value: v, used, .. } = self.ctx.definitions.remove(&level).unwrap();
            // Specialize only when the body relied on the local equation.
            t = if used.get() { self.sub(&t,&v)? }
                else { Lam(self.ctx.types[level].clone(),t).expr().app(v.clone()) };
            u = self.sub(&u,&v)?;
        }
        self.ctx.pop_to(start);
        Ok((t,u))
    }

    pub(crate) fn check_body(&mut self, i: Idx, ty: &E, params: &[Node<Param>]) -> Result<E> {
        if params.iter().any(|p| p.kind.mode==Mode::Mut)
            && let X::Block(stmts,tail) = &self.ast[i].kind {
            let slots = params.iter().enumerate().filter_map(|(level,p)|
                (p.kind.mode==Mode::Mut).then_some(level)).collect();
            return self.block(stmts,*tail,Some(ty),slots)
                .map(|v|v.0).map_err(|e|e.at(self.ast[i].span))
        }
        self.check(i,ty)
    }

    pub(super) fn block(&mut self, stmts: &[s::StmtId], body: Option<Idx>, expected: Option<&E>, mut slots: Slots) -> Result<(E,E)> {
        let start = self.ctx.len();
        self.statements(stmts,&mut slots,body.zip(expected))?;
        let want = expected.map(|x|self.up(x,self.ctx.len()-start)).transpose()?;
        let result = if let Some(b) = body { self.elaborate(b,want.as_ref())? }
        else {
            let a = Unit(L::zero()).expr();
            if let Some(w) = want { self.unify(&a,&w,Span {start:0,end:0})? }
            (Triv(L::zero()).expr(),a)
        };
        self.close_block(start,result)
    }

    fn statements(&mut self, stmts: &[s::StmtId], slots: &mut Slots, tail: Option<(Idx,&E)>) -> Result<()> {
        let start = self.ctx.len();
        for (index,&id) in stmts.iter().enumerate() {
            let stmt = &self.ast[id];
            match stmt.kind {
                Stmt::Bind { binding,name,ty,value } => {
                    let (v,t) = if let Some(i) = ty {
                        let a = self.ty(i)?.0;
                        (self.check(value,&a)?,a)
                    } else if index+1==stmts.len() && let Some((b,goal)) = tail
                        && self.ident(b)==Some(self.ast[name.kind]) {
                        let a = self.up(goal,self.ctx.len()-start)?;
                        (self.check(value,&a)?,a)
                    } else { self.infer(value)? };
                    let level = self.define(Some(name.kind),v,t);
                    if binding==s::Binding::Var { slots.push(level) }
                }
                Stmt::Assign(lhs,rhs) => {
                    let invalid = || err("assignment requires a local var in this block").at(self.ast[lhs].span);
                    let X::Path(path) = &self.ast[lhs].kind else { return Err(invalid()) };
                    let [name] = path.as_slice() else { return Err(invalid()) };
                    let level = self.ctx.local(name.kind).ok_or_else(invalid)?;
                    let slot = slots.iter_mut().find(|s| **s==level).ok_or_else(invalid)?;
                    let ty = self.local(level)?.1;
                    let value = self.check(rhs,&ty)?;
                    *slot = self.define(Some(name.kind),value,ty);
                }
                Stmt::While(..) => return Err(err("K1 requires a bound, fuel or decreasing measure for while. Use for over Nat or List.").at(stmt.span)),
                Stmt::For { .. } | Stmt::Eval(_) => {
                    let visible: Vec<_> = slots.iter().copied().filter(|&l| {
                        let name = self.ctx.names[l].unwrap();
                        self.ctx.local(name)==Some(l)
                            && !matches!(stmt.kind,Stmt::For {capture,..} if name==capture.kind)
                    }).collect();
                    let (initial,ty) = self.pack(&visible)?;
                    let value = match stmt.kind {
                        Stmt::For { iter,capture,body } =>
                            self.for_loop(iter,capture.kind,body,&visible,initial,&ty),
                        Stmt::Eval(i) => self.conditional(i,&visible,&ty),
                        _ => unreachable!(),
                    }.map_err(|e|e.at(stmt.span))?;
                    let state = self.define(None,value,ty);
                    self.unpack(state,&visible,slots)?;
                }
                Stmt::Return(_) => return Err(err("use a block tail expression instead of return").at(stmt.span)),
            }
        }
        Ok(())
    }

    // Empty, singleton and larger states use Unit, the value itself and
    // right-nested nondependent Sigma pairs respectively.
    fn pack(&self, slots: &[usize]) -> Result<(E,E)> {
        let Some((&last,rest)) = slots.split_last() else {
            return Ok((Triv(L::zero()).expr(),Unit(L::zero()).expr()))
        };
        let (mut value,mut ty) = self.local(last)?;
        for &level in rest.iter().rev() {
            let (x,a) = self.local(level)?;
            ty = Sigma(a,self.up(&ty,1)?).expr();
            value = Pair(ty.clone(),x,value).expr();
        }
        Ok((value,ty))
    }

    fn unpack(&mut self, state: usize, visible: &[usize], slots: &mut [usize]) -> Result<()> {
        let mut rest = self.local(state)?.0;
        let mut remaining = visible.iter().copied().peekable();
        for slot in slots {
            if remaining.peek()!=Some(&*slot) { continue }
            remaining.next();
            let ty = self.local(*slot)?.1;
            let last = remaining.peek().is_none();
            let value = if last { rest.clone() } else { Fst(rest.clone()).expr() };
            *slot = self.define(self.ctx.names[*slot],value,ty);
            if last { break }
            rest = self.up(&Snd(rest).expr(),1)?;
        }
        Ok(())
    }

    fn state_body(&mut self, block: Idx, input: &[usize], state: Option<usize>) -> Result<E> {
        let X::Block(stmts,tail) = &self.ast[block].kind else { return Err(err("expected block")) };
        let start = self.ctx.len();
        let mut slots = input.to_vec();
        if let Some(level) = state { self.unpack(level,input,&mut slots)? }
        self.statements(stmts,&mut slots,None)?;
        if let Some(i) = tail { self.check(*i,&Unit(L::zero()).expr())?; }
        let result = self.pack(&slots[..input.len()])?;
        Ok(self.close_block(start,result)?.0)
    }

    fn conditional(&mut self, i: Idx, slots: &[usize], ty: &E) -> Result<E> {
        let X::If { cond,capture:None,yes,no } = self.ast[i].kind else {
            return Err(err("expected if without a capture").at(self.ast[i].span))
        };
        let (x,t) = self.infer(cond)?;
        let t = self.whnf(&t)?;
        let (elim,false_first,_,_) = self.state_elim(&t,ty,false).map_err(|e|e.at(self.ast[cond].span))?;
        let a = self.state_body(yes,slots,None)?;
        let b = self.state_body(no,slots,None)?;
        Ok(elim.apps(if false_first { [b,a,x] } else { [a,b,x] }))
    }

    fn for_loop(&mut self, iter: Idx, capture: SymId, body: Idx, slots: &[usize], initial: E, ty: &E) -> Result<E> {
        let (x,t) = self.infer(iter)?;
        let t = self.whnf(&t)?;
        let n = self.ctx.len();
        if matches!(*t,Nat) {
            let motive = Lam(t.clone(),self.up(ty,1)?).expr();
            self.ctx.push(Some(capture),t);
            self.ctx.push(None,self.up(ty,1)?);
            let next = self.state_body(body,slots,Some(n+1))?;
            let step = bind(&self.ctx.types[n..],next,true);
            self.ctx.pop_to(n);
            return Ok(ElimNat(motive,initial,step,x).expr())
        }

        // List induction supplies the tail result first. Give it type S -> S
        // so the head updates the state before the tail consumes it.
        let transform = Pi(ty.clone(),self.up(ty,1)?).expr();
        let (elim,nil_first,element,option) = self.state_elim(&t,&transform,true)
            .map_err(|e|e.at(self.ast[iter].span))?;
        let base = Lam(ty.clone(),var(0)).expr();
        self.ctx.push(Some(capture),element.unwrap());
        // Some runs the body once, with no tail or induction hypothesis.
        if !option {
            self.ctx.push(None,self.up(&t,1)?);
            self.ctx.push(None,self.up(&transform,2)?);
        }
        let state = self.ctx.len();
        self.ctx.push(None,self.up(ty,state-n)?);
        let next = self.state_body(body,slots,Some(state))?;
        let step = bind(&self.ctx.types[n..],if option { next } else { var(1).app(next) },true);
        self.ctx.pop_to(n);
        Ok(elim.apps(if nil_first { [base,step] } else { [step,base] }).app(x).app(initial))
    }
}
