use super::*;
use std::collections::BinaryHeap;

#[derive(Debug, Eq, PartialEq, Hash)]
pub(super) enum Head { Literal(u64), Nat, Nominal(u32) }

// A missing head is a wildcard on either side. In particular, transparent
// aliases and projections can compute to any of the rigid heads.
pub(super) fn key(env: &k::Env, goal: &E) -> Vec<Option<Head>> {
    let (class,args) = goal.spine();
    if !matches!(**class, Const(id,_) if env.decl(id).is_ok_and(|d|
        matches!(d.kind,Kind::Axiom | Kind::Opaque | Kind::Ind | Kind::CoInd))) {
        return vec![]
    }
    args.iter().map(|arg| match &**arg.spine().0 {
        Zero => Some(Head::Literal(0)),
        NatLit(n) => Some(Head::Literal(*n)),
        Nat => Some(Head::Nat),
        Const(i,_) if matches!(env.decl(*i).ok()?.kind,Kind::Ind | Kind::CoInd | Kind::Ctor { .. })
            => Some(Head::Nominal(*i)),
        _ => None,
    }).collect()
}

// One trie per class. Store links as indices so long telescopes need no
// recursive traversal or recursive drop.
#[derive(Default,Debug)]
struct Branch {
    children: HashMap<Option<Head>,usize>,
    entries: Vec<usize>,
}

#[derive(Default,Debug)]
pub(super) struct Bucket {
    names: Vec<String>,
    nodes: Vec<Branch>,
}
impl Bucket {
    pub(super) fn insert(&mut self, name: String, key: Vec<Option<Head>>) {
        if self.nodes.is_empty() { self.nodes.push(Branch::default()); }
        let mut node = 0;
        for head in key {
            let next = self.nodes.len();
            node = *self.nodes[node].children.entry(head).or_insert(next);
            if node == next { self.nodes.push(Branch::default()); }
        }
        self.nodes[node].entries.push(self.names.len());
        self.names.push(name);
    }
    fn candidates(&self, key: Vec<Option<Head>>) -> impl Iterator<Item=&String> {
        let mut frontier = vec![0];
        let mut next = vec![];
        for head in key {
            for i in frontier.drain(..) {
                let children = &self.nodes[i].children;
                if head.is_some() {
                    next.extend(children.get(&head).copied());
                    next.extend(children.get(&None).copied());
                } else {
                    next.extend(children.values().copied());
                }
            }
            std::mem::swap(&mut frontier,&mut next);
        }
        // Merge the matching leaves lazily by global insertion order. A
        // successful newest candidate need not scan older entries.
        let mut newest = BinaryHeap::new();
        for node in frontier {
            let entries = &self.nodes[node].entries;
            if let Some(&id) = entries.last() {
                newest.push((id,node,entries.len()-1));
            }
        }
        std::iter::from_fn(move || {
            let (id,node,index) = newest.pop()?;
            if index > 0 {
                newest.push((self.nodes[node].entries[index-1],node,index-1));
            }
            Some(&self.names[id])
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
