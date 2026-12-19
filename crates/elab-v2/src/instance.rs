use super::*;

impl Elab<'_> {
    pub(super) fn solve_instance(&mut self, hole: &E, ty: &E, span: Span) -> Result<()> {
        let goal = self.beta(ty)?;
        // Repeated class heads must decrease. Exact-goal cycle detection alone
        // misses rules that grow C(A) into C(Box(A)) indefinitely.
        if let Some(parent) = self.searching.iter().rev().find(|t| constant(t) == constant(&goal))
            && size(&goal)? >= size(parent)? {
            return Err(err("non-decreasing instance search"))
        }
        self.searching.push(goal.clone());
        let result = self.search(hole,&goal,span);
        self.searching.pop();
        result
    }
    fn search(&mut self, hole: &E, goal: &E, span: Span) -> Result<()> {
        for i in (0..self.ctx.instances.len()).rev() {
            let (v,t) = self.ctx.get(self.ctx.instances[i])?;
            let m = self.metas.mark();
            if self.unify(&t,goal,span).is_ok() && !self.metas.blocked(m) {
                return self.unify(hole,&v,span)
            }
            self.metas.rollback(m);
        }
        let head = constant(goal).ok_or_else(||err("expected class head"))?;
        if let Some(bucket) = self.module.instances.get(&head) {
            for name in bucket.iter().rev() {
                let g = &self.module.names[name];
                let mark = self.metas.mark();
                if self.candidate(g,hole,goal,span).is_ok() && self.metas.complete(mark) {
                    return Ok(())
                }
                self.metas.rollback(mark);
            }
        }
        Err(err(format!("no instance for {goal:?}")))
    }
    fn candidate(&mut self, g: &Global, hole: &E, goal: &E, span: Span) -> Result<()> {
        let ls = self.arguments(self.module.env.decl(g.id)?.univ_params,None,span)?;
        let mut ty = self.signature(g.id,&ls)?;
        let mut v = Const(g.id,ls).expr();
        let mut premises = vec![];
        for p in g.params.iter() {
            let (a,b) = self.pi(&ty)?;
            let x = self.fresh(span,a.clone())?;
            if p.mode==Mode::Inst { premises.push((x.clone(),a)); }
            ty = sub(&b,&x)?;
            v = v.app(x);
        }
        let mark = self.metas.mark();
        self.unify(&ty,goal,span)?;
        if self.metas.blocked(mark) { return Err(err("blocked instance conclusion")) }
        for (x,t) in premises { self.solve_instance(&x,&t,span)? }
        self.unify(hole,&v,span)
    }
}

fn size(t: &E) -> k::Result<usize> {
    let mut n = 1usize;
    t.map(&mut n, |n, x, _| {
        *n = n.saturating_add(size(x)?);
        Ok(x.clone())
    }, |_, l| Ok(l.clone()))?;
    Ok(n)
}
