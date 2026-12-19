use super::*;

#[derive(Debug, Eq, PartialEq, Hash)]
pub(super) enum Head { Literal(u64), Nat, Nominal(u32) }

// Discriminate on the first class argument only when both heads are
// rigid. Reducible aliases, projections, variables and holes may match anything.
pub(super) fn key(env: &k::Env, goal: &E) -> Option<Head> {
    let (class,args) = goal.spine();
    let Const(id,_) = **class else { return None };
    if !matches!(env.decl(id).ok()?.kind,Kind::Axiom | Kind::Opaque | Kind::Ind | Kind::CoInd) {
        return None
    }
    match &**args.first()?.spine().0 {
        Zero => Some(Head::Literal(0)),
        NatLit(n) => Some(Head::Literal(*n)),
        Nat => Some(Head::Nat),
        Const(i,_) if matches!(env.decl(*i).ok()?.kind,Kind::Ind | Kind::CoInd | Kind::Ctor { .. })
            => Some(Head::Nominal(*i)),
        _ => None,
    }
}

#[derive(Default,Debug)]
pub(super) struct Bucket {
    names: Vec<String>,
    rigid: HashMap<Head,Vec<usize>>,
    fallback: Vec<usize>,
}
impl Bucket {
    pub(super) fn insert(&mut self, name: String, key: Option<Head>) {
        let ids = match key {
            Some(k) => self.rigid.entry(k).or_default(),
            None => &mut self.fallback,
        };
        ids.push(self.names.len());
        self.names.push(name);
    }
    fn candidates(&self, key: Option<Head>) -> impl Iterator<Item=&String> {
        let mut all = (0..self.names.len()).rev();
        let mut exact = key.as_ref().and_then(|k| self.rigid.get(k))
            .into_iter().flatten().rev().peekable();
        let mut other = self.fallback.iter().rev().peekable();
        std::iter::from_fn(move || {
            let i = if key.is_none() { all.next()? }
                else if exact.peek() > other.peek() { *exact.next()? }
                else { *other.next()? };
            Some(&self.names[i])
        })
    }
}

impl Elab<'_> {
    pub(super) fn solve_instance(&mut self, hole: &E, ty: &E, span: Span) -> Result<()> {
        self.enter().map_err(|e| e.at(span))?;
        let result = self.solve_goal(hole,ty,span);
        self.depth.set(self.depth.get()-1);
        result
    }
    fn solve_goal(&mut self, hole: &E, ty: &E, span: Span) -> Result<()> {
        let goal = self.beta(ty)?;
        if self.defer_instance(hole,&goal,span)? { return Ok(()) }
        // Repeated class heads must decrease. Exact-goal cycle detection alone
        // misses rules that grow C(A) into C(Box(A)) indefinitely.
        let head = constant(&goal);
        if let Some(parent) = self.searching.get(&head) {
            let mut walk = Walk::new(self.work.get_mut());
            if size(&goal,&mut walk)? >= size(parent,&mut walk)? {
                return Err(err("non-decreasing instance search"))
            }
        }
        let parent = self.searching.insert(head,goal.clone());
        let result = self.search(hole,&goal,head,span);
        if let Some(old) = parent { self.searching.insert(head,old); }
        else { self.searching.remove(&head); }
        result
    }
    fn search(&mut self, hole: &E, goal: &E, head: Option<u32>, span: Span) -> Result<()> {
        for i in (0..self.ctx.instances.len()).rev() {
            let (v,t) = self.local(self.ctx.instances[i])?;
            let m = self.metas.mark();
            let result = self.unify(&t,goal,span).and_then(|_| self.unify(hole,&v,span));
            if result.is_ok() && self.metas.complete(m) {
                return Ok(())
            }
            self.metas.retry(m,result)?;
        }
        let head = head.ok_or_else(||err("expected class head"))?;
        if let Some(bucket) = self.module.instances.get(&head) {
            for name in bucket.candidates(key(&self.module.env,goal)) {
                let g = &self.module.names[name];
                let mark = self.metas.mark();
                let result = self.candidate(g,hole,goal,span);
                if result.is_ok() && self.metas.complete(mark) {
                    return Ok(())
                }
                self.metas.retry(mark,result)?;
            }
        }
        Err(err(format!("no instance for {}",solve::brief(self.module,goal))))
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
            ty = self.sub(&b,&x)?;
            v = v.app(x);
        }
        let mark = self.metas.mark();
        self.unify(&ty,goal,span)?;
        if self.metas.blocked(mark) { return Err(err("blocked instance conclusion")) }
        for (x,t) in premises { self.solve_instance(&x,&t,span)? }
        self.unify(hole,&v,span)
    }
}

pub(super) fn size(t: &E, walk: &mut Walk<'_,usize>) -> k::Result<usize> {
    walk.visit(t,0,|w| {
        let mut n = 1usize;
        t.map(w, |w,x,_| {
            n = n.saturating_add(size(x,w)?);
            Ok(x.clone())
        }, |w,l| { w.fuel.charge(l.offsets().len())?; Ok(l.clone()) })?;
        Ok(n)
    })
}
