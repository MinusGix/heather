use super::*;
use std::cell::RefCell;

// Open terms use a disjoint suffix of K1 IDs as temporary slots. Each term
// slot is a closed function applied to its creation telescope. Consequently
// ordinary substitution (even beneath a binder) also substitutes its context.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Key { Term(usize), Level(usize) }
struct Slot<T> {
    span: Span,
    solution: Option<T>,
    watchers: Vec<usize>,
}
impl<T> Slot<T> {
    fn new(span: Span) -> Self { Self { span, solution: None, watchers: vec![] } }
}
struct Meta {
    slot: Slot<E>,
    ty: E,
    // Both type and solution are open in these domains. Materialize
    // the closed signature only when synthesis requests the bare head.
    domains: Vec<E>,
}
struct Equation { keys: Vec<Key>, left: E, right: E, span: Span }
#[derive(Default)]
pub(super) struct MetaStore {
    terms: Vec<Meta>,
    levels: Vec<Slot<L>>,
    trail: Vec<Key>,
    queue: Vec<Option<Equation>>,
    cursor: usize,
    // Values are valid only for the current assignment generation.
    cache: RefCell<HashMap<E,E>>,
    rigid: usize,
    subst: RefCell<Vec<L>>,
}
#[derive(Clone, Copy)]
pub(super) struct Mark { terms: usize, levels: usize, trail_len: usize, queue: usize }
// Bound diagnostics even for deeply nested kernel terms.
fn brief(module: &Module, t: &E) -> String {
    use std::fmt::{self, Write};
    struct Limit(String);
    impl Write for Limit {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            if self.0.len() + s.len() > 64 { return Err(fmt::Error) }
            self.0.push_str(s);
            Ok(())
        }
    }
    match &**t {
        Const(id,_) => if let Some((name,_)) = module.names.iter().find(|(_,g)| g.id==*id) {
            return name.clone()
        },
        Unit(l) if *l==L::zero() => return "Unit".into(),
        Sort(l) if *l==L::zero() => return "Sort".into(),
        _ => {}
    }
    let mut out = Limit(String::new());
    if write!(out,"{t:?}").is_err() { out.0.push('…') }
    out.0
}

impl MetaStore {
    pub(super) fn mark(&self) -> Mark {
        Mark { terms: self.terms.len(), levels: self.levels.len(),
            trail_len: self.trail.len(), queue: self.queue.len() }
    }
    pub(super) fn rollback(&mut self, m: Mark) {
        self.cache.get_mut().clear();
        self.subst.get_mut().clear();
        while self.trail.len() > m.trail_len {
            match self.trail.pop().unwrap() {
                Key::Term(i) => self.terms[i].slot.solution = None,
                Key::Level(i) => self.levels[i].solution = None,
            }
        }
        // Undo registrations while speculative slots are still addressable.
        // Draining is only allowed outside speculative scopes.
        while self.queue.len() > m.queue {
            let eq = self.queue.pop().unwrap().unwrap();
            for key in eq.keys { self.watchers(key).pop(); }
        }
        self.terms.truncate(m.terms);
        self.levels.truncate(m.levels);
    }
    pub(super) fn blocked(&self, m: Mark) -> bool { self.queue.len() > m.queue }
    pub(super) fn complete(&self, m: Mark) -> bool {
        !self.blocked(m)
            && self.terms[m.terms..].iter().all(|t| t.slot.solution.is_some())
            && self.levels[m.levels..].iter().all(|l| l.solution.is_some())
    }
    fn watchers(&mut self, k: Key) -> &mut Vec<usize> {
        match k {
            Key::Term(i) => &mut self.terms[i].slot.watchers,
            Key::Level(i) => &mut self.levels[i].watchers,
        }
    }
    pub(super) fn finish(&self, module: &Module, work: &mut Fuel) -> Result<()> {
        for t in &self.terms {
            if t.slot.solution.is_none() {
                let expected = self.walk(&t.ty, work)?;
                return Err(err(format!("unsolved hole, expected {}",brief(module,&expected))).at(t.slot.span))
            }
        }
        for l in &self.levels {
            if l.solution.is_none() { return Err(err("unsolved universe, expected level").at(l.span)) }
        }
        if let Some(eq) = self.queue.iter().flatten().next() {
            return Err(err("blocked conversion").at(eq.span))
        }
        Ok(())
    }
    fn meta(&self, id: u32) -> Option<usize> {
        let i = (!id) as usize;
        (i < self.terms.len()).then_some(i)
    }
    fn level_id(&self, p: u16) -> Option<usize> {
        (p as usize).checked_sub(self.rigid).filter(|&i| i < self.levels.len())
    }
    fn level(&self, l: &L) -> k::Result<L> {
        self.resolve(l,0)
    }
    // Compact IDs let K1 merge all offsets in one radix substitution.
    // Start with identity and memoize each solved parameter on demand.
    fn resolve(&self, l: &L, depth: usize) -> k::Result<L> {
        if depth >= MAX_DEPTH { return Err(k::Error::Depth) }
        let mut changed = false;
        for &(p,_) in l.offsets() {
            let Some(i) = self.level_id(p) else { continue };
            let Some(sol) = &self.levels[i].solution else { continue };
            if let [(_,offset)] = l.offsets() && *offset == l.floor() {
                return self.resolve(sol,depth+1)?.add(*offset)
            }
            changed = true;
            let mut table = self.subst.borrow_mut();
            let start = table.len();
            table.extend((start..self.rigid+self.levels.len()).map(|j| L::param(j as u16)));
            if table[p as usize].offsets() == [(p,0)] {
                drop(table);
                let value = self.resolve(sol,depth+1)?;
                self.subst.borrow_mut()[p as usize] = value;
            }
        }
        if changed { l.subst(&self.subst.borrow()) } else { Ok(l.clone()) }
    }
    fn walk(&self, e: &E, fuel: &mut Fuel) -> k::Result<E> {
        if matches!(**e, Var(_) | Nat | NatLit(_) | Zero) { return Ok(e.clone()) }
        if let Some(t) = self.cache.borrow().get(e) { return Ok(t.clone()) }
        fuel.enter()?;
        let result = self.walk_inner(e,fuel);
        fuel.leave();
        result
    }
    fn walk_inner(&self, e: &E, fuel: &mut Fuel) -> k::Result<E> {
        fuel.tick()?;
        // Visit a spine once. Substituting the whole creation telescope also
        // avoids repeatedly shifting the arguments of a wide contextual hole.
        let (head, mut args) = e.spine();
        let result = if let Const(id, _) = **head && let Some(i) = self.meta(id)
            && let Some(sol) = &self.terms[i].slot.solution {
            let mut body = sol;
            let mut used = self.terms[i].domains.len();
            // Contextual holes are always created fully applied.
            if used > args.len() { return Err(k::Error::Mismatch) }
            while used < args.len() && let Lam(_, b) = &**body {
                used += 1;
                body = b;
            }
            let r = fuel.replace(body, &args[..used], 0, 0)?;
            self.walk(&r.apps(args.into_iter().skip(used)), fuel)?
        } else {
            let node = head.map(&mut (self, &mut *fuel), |(me, f), x, _| me.walk(x, f), |(me, _), l| me.level(l))?;
            let mut changed = node != **head;
            for x in &mut args {
                let v = self.walk(x, fuel)?;
                changed |= v != *x;
                *x = v;
            }
            if changed { node.expr().apps(args) } else { e.clone() }
        };
        self.cache.borrow_mut().insert(e.clone(), result.clone());
        Ok(result)
    }
}
impl Elab<'_> {
    pub(super) fn fresh_level(&mut self, span: Span) -> Result<L> {
        let i = self.metas.levels.len();
        if i + self.univs.len() >= u16::MAX as usize { return Err(err("too many levels")) }
        self.metas.rigid = self.univs.len();
        self.metas.levels.push(Slot::new(span));
        Ok(L::param((self.univs.len()+i) as u16))
    }
    pub(super) fn fresh(&mut self, span: Span, ty: E) -> Result<E> {
        let i = self.metas.terms.len();
        if i + self.module.env.len() + self.pending.signatures.len() >= u32::MAX as usize {
            return Err(err("too many metas"))
        }
        let arity = self.ctx.len();
        self.metas.terms.push(Meta { slot: Slot::new(span),
            ty, domains: self.ctx.types.clone() });
        Ok(Const(!(i as u32), vec![]).expr().apps((0..arity).rev().map(var)))
    }
    pub(super) fn zonk(&self, t: &E) -> Result<E> {
        if self.metas.trail.is_empty() { return Ok(t.clone()) }
        Ok(self.metas.walk(t, &mut self.work.borrow_mut())?)
    }
    pub(super) fn level_zonk(&self, l: &L) -> Result<L> { Ok(self.metas.level(l)?) }
    pub(super) fn signature(&self, id: u32, ls: &[L]) -> Result<E> {
        if let Some(i) = self.metas.meta(id) {
            let m = &self.metas.terms[i];
            return Ok(bind(&m.domains,m.ty.clone(),false))
        }
        if let Some(i) = (id as usize).checked_sub(self.module.env.len()) {
            return self.pending.signatures.get(i).cloned().ok_or_else(|| err("unknown family"))
        }
        Ok(self.work.borrow_mut().levels(&self.module.env.decl(id)?.ty, ls)?)
    }
    fn delta(&self, t: &E) -> Result<Option<E>> {
        let (head, args) = t.spine();
        if let Const(id, ls) = &**head && let Ok(entry) = self.module.env.decl(*id)
            && let Kind::Def(body) = &entry.kind {
            let mut work = self.work.borrow_mut();
            work.tick()?;
            return Ok(Some(work.levels(body, ls)?.apps(args)))
        }
        Ok(None)
    }
    pub(super) fn beta(&self, e: &E) -> Result<E> {
        let mut t = self.zonk(e)?;
        loop {
            let (h,args) = t.spine();
            match &**h {
                Lam(_,b) if !args.is_empty() => {
                    let mut work = self.work.borrow_mut();
                    work.tick()?;
                    t = work.sub(b,&args[0])?.apps(args.into_iter().skip(1));
                }
                Fst(p) | Snd(p) => {
                    self.enter()?;
                    let pair = self.whnf(p);
                    self.depth.set(self.depth.get()-1);
                    let pair = pair?;
                    let Pair(_,a,b) = &*pair else { break };
                    t = if matches!(&**h,Fst(_)) { a } else { b }.apps(args);
                }
                _ => break,
            }
        }
        Ok(t)
    }
    // K1 takes a fuel allowance by value. Reserve each attempt up front
    // and retry only exhaustion, so small calls leave room for later ones.
    fn kernel<T>(&self, f: impl Fn(u64) -> k::Result<T>) -> Result<T> {
        let mut allowance = 256;
        loop {
            self.work.borrow_mut().charge(allowance)?;
            match f(allowance as u64) {
                Err(k::Error::Fuel) => allowance *= 2,
                r => return Ok(r?),
            }
        }
    }
    // Keep indices stable by replacing unused assumptions with Nat. Mark
    // dependencies backwards so a used domain retains all its own locals.
    fn kernel_ctx(&self, terms: &[&E]) -> Result<Vec<E>> {
        fn mark(e: &E, used: &mut [bool], depth: u32) -> k::Result<()> {
            if e.loose_bvars() <= depth as u64 { return Ok(()) }
            if let Var(i) = **e {
                let level = used.len().checked_sub((i-depth) as usize+1).ok_or(k::Error::Unbound(i))?;
                used[level] = true;
            } else {
                e.map(&mut (), |_,t,d| { mark(t,used,depth+d)?; Ok(t.clone()) }, |_,l| Ok(l.clone()))?;
            }
            Ok(())
        }
        let mut used = vec![false;self.ctx.len()];
        for t in terms { mark(t,&mut used,0)? }
        let mut ctx = vec![Nat.expr();used.len()];
        for i in (0..used.len()).rev() {
            if used[i] {
                ctx[i] = self.zonk(&self.ctx.types[i])?;
                mark(&ctx[i],&mut used[..i],0)?;
            }
        }
        Ok(ctx)
    }
    pub(super) fn whnf(&self, e: &E) -> Result<E> {
        let mut t = self.beta(e)?;
        while let Some(next) = self.delta(&t)? { t = self.beta(&next)? }
        let (head, _) = t.spine();
        let reduces = match &**head {
            ElimNat(..) | J(..) | ElimSquash(..) | UnsquashEmpty(_) => true,
            Const(id, _) => self.module.env.decl(*id).is_ok_and(|g|
                matches!(g.kind, Kind::Rec { .. } | Kind::Proj { .. })),
            _ => false,
        };
        if reduces {
            let ctx = self.kernel_ctx(&[&t])?;
            return self.kernel(|n| self.module.env.whnf_in(self.univs.len() as u16, &ctx, &t, n))
        }
        Ok(t)
    }
    pub(super) fn pi(&self, t: &E) -> Result<(E,E)> {
        if let Pi(a,b) = &**t { return Ok((a.clone(), b.clone())) }
        if let Pi(a,b) = &*self.whnf(t)? { Ok((a.clone(), b.clone())) }
        else { Err(err(format!("expected Pi, got {t:?}"))) }
    }
    // Type synthesis for already elaborated subterms. Surface constructors
    // check their operands before constructing these nodes.
    pub(super) fn type_of(&mut self, t: &E) -> Result<E> {
        Ok(match &**t {
            Var(i) => {
                let j = self.ctx.len().checked_sub(*i as usize+1).ok_or_else(|| err("escaping variable"))?;
                self.local(j)?.1
            }
            Const(i,ls) => self.signature(*i,ls)?,
            Sort(l) => Sort(l.succ()?).expr(),
            Nat => Sort(L::zero()).expr(),
            NatLit(_) | Zero | Succ(_) => Nat.expr(),
            Unit(l) | Empty(l) | SEmpty(l) => Sort(l.clone()).expr(),
            Triv(l) => Unit(l.clone()).expr(),
            App(f,x) => {
                let ft = self.type_of(f)?;
                self.sub(&self.pi(&ft)?.1,x)?
            }
            Pi(a,b) | Sigma(a,b) | Lam(a,b) => {
                let n = self.ctx.len();
                self.ctx.push(None,a.clone());
                let r = self.type_of(b);
                self.ctx.pop_to(n);
                let r = r?;
                if matches!(&**t,Lam(..)) { Pi(a.clone(),r).expr() }
                else { Sort(self.sort_of(a)?.max(&self.as_sort(&r)?)).expr() }
            }
            Pair(s,_,_) => s.clone(),
            Fst(p) | Snd(p) => {
                let pt = self.type_of(p)?;
                let Sigma(a,b) = &*self.whnf(&pt)? else { return Err(err("expected Sigma")) };
                if matches!(&**t,Fst(_)) { a.clone() } else { self.sub(b,&Fst(p.clone()).expr())? }
            }
            Id(a,..) | SEq(a,..) | Squash(a) => Sort(self.sort_of(a)?).expr(),
            Refl(a,x) => Id(a.clone(),x.clone(),x.clone()).expr(),
            SRefl(a,x) => SEq(a.clone(),x.clone(),x.clone()).expr(),
            MkSquash(a,_) => Squash(a.clone()).expr(),
            ElimEmpty(m,x) | ElimSEmpty(m,x) | ElimNat(m,_,_,x) => m.app(x.clone()),
            ElimSquash(m,_,x) => Squash(m.app(x.clone())).expr(),
            UnsquashEmpty(p) => {
                let pt = self.type_of(p)?;
                let Squash(a) = &*self.whnf(&pt)? else { return Err(err("expected Squash")) };
                a.clone()
            }
            J(m,_,p) => {
                let pt = self.type_of(p)?;
                let Id(_,_,y) = &*self.whnf(&pt)? else { return Err(err("expected Id")) };
                m.app(y.clone()).app(p.clone())
            }
        })
    }
    pub(super) fn sort_of(&mut self, t: &E) -> Result<L> {
        let ty = self.type_of(t)?;
        self.as_sort(&ty)
    }
    pub(super) fn as_sort(&self, t: &E) -> Result<L> {
        match &*self.whnf(t)? {
            Sort(l) => Ok(l.clone()),
            _ => Err(err(format!("expected a type, got term of type {t:?}"))),
        }
    }
    fn flex(&self, t: &E) -> Option<(usize,Vec<E>)> {
        let (h,args) = t.spine();
        let Const(id,_) = **h else { return None };
        Some((self.metas.meta(id)?,args))
    }
    fn assign(&mut self, i: usize, args: &[E], rhs: &E, span: Span) -> Result<bool> {
        let meta = &self.metas.terms[i];
        let arity = meta.domains.len();
        if args.len() < arity { return Ok(false) }
        let mut vars = HashMap::with_capacity(args.len());
        for (i,arg) in args.iter().rev().enumerate() {
            let Var(x) = **arg else { return Ok(false) };
            if vars.insert(x,i as u32).is_some() { return Ok(false) }
        }
        // Invert the pattern substitution. The result is closed once wrapped
        // in the formal telescope. Check occurs after instantiating solutions.
        fn invert(t: &E, id: u32, vars: &HashMap<u32,u32>, d: u32) -> k::Result<E> {
            match &**t {
                Const(j,_) if *j == id => Err(k::Error::Mismatch),
                Var(j) if *j >= d => {
                    let x = vars.get(&(j-d)).ok_or(k::Error::Unbound(*j))?;
                    Ok(Var(d+x).expr())
                }
                _ => Ok(t.map(&mut (), |_, e, n| invert(e, id, vars, d + n), |_, l| Ok(l.clone()))?.expr()),
            }
        }
        let body = invert(rhs, !(i as u32), &vars, 0).map_err(|e| match e {
            k::Error::Mismatch => err("occurs check failed"),
            _ => err("variable escapes hole scope"),
        })?;
        // The creation telescope has already been checked. Synthesize the
        // inverted body in its formal context, including any extra binders.
        let mut expected = meta.ty.clone();
        let generation = self.metas.trail.len();
        let mut formal = Context::default();
        for a in &meta.domains { formal.push(None,a.clone()); }
        let saved = std::mem::replace(&mut self.ctx,formal);
        let checked = (|| {
            for _ in &args[arity..] {
                let (a,b) = self.pi(&expected)?;
                self.ctx.push(None,a);
                expected = b;
            }
            let got = self.type_of(&body)?;
            self.unify(&got,&expected,span)
        })();
        let formal = std::mem::replace(&mut self.ctx,saved);
        checked?;
        let sol = bind(&formal.types[arity..],body,true);
        let close = |t| bind(&formal.types[..arity],t,true);
        if let Some(previous) = self.metas.terms[i].slot.solution.clone() {
            self.unify(&close(sol), &close(previous), span)?;
            return Ok(true)
        }
        // Type unification may itself have solved dependencies of the RHS.
        if args.len() != arity || generation != self.metas.trail.len() {
            let checked = self.zonk(&close(sol.clone()))?;
            invert(&checked, !(i as u32), &HashMap::new(), 0).map_err(|_| err("cyclic assignment"))?;
        }
        self.metas.cache.get_mut().clear();
        self.metas.terms[i].slot.solution = Some(sol);
        self.metas.trail.push(Key::Term(i));
        Ok(true)
    }
    // A flex application can become a pattern either by solving its head
    // or by solving one of its arguments. Register the equation on both.
    fn postpone(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        fn collect(store: &MetaStore, e: &E, keys: &mut Vec<Key>) -> k::Result<()> {
            if let Const(id, _) = **e && let Some(i) = store.meta(id) {
                keys.push(Key::Term(i));
            }
            let mut levels = vec![];
            e.map(&mut (&mut *keys, &mut levels), |(ks, _), t, _| {
                collect(store, t, ks)?;
                Ok(t.clone())
            }, |(_, ls), l| {
                for &(p, _) in l.offsets() {
                    if let Some(i) = store.level_id(p) { ls.push(Key::Level(i)); }
                }
                Ok(l.clone())
            })?;
            keys.extend(levels);
            Ok(())
        }
        let mut keys = vec![];
        collect(&self.metas, a, &mut keys)?;
        collect(&self.metas, b, &mut keys)?;
        let id = self.metas.queue.len();
        for &key in &keys { self.metas.watchers(key).push(id); }
        self.metas.queue.push(Some(Equation {
            keys, left: bind(&self.ctx.types, a.clone(), true),
            right: bind(&self.ctx.types, b.clone(), true), span,
        }));
        Ok(())
    }
    pub(super) fn drain(&mut self) -> Result<()> {
        while self.metas.cursor < self.metas.trail.len() {
            let key = self.metas.trail[self.metas.cursor];
            self.metas.cursor += 1;
            for i in std::mem::take(self.metas.watchers(key)) {
                if let Some(eq) = self.metas.queue[i].take() {
                    let saved = std::mem::take(&mut self.ctx);
                    let result = self.unify(&eq.left, &eq.right, eq.span);
                    self.ctx = saved;
                    result?;
                }
            }
        }
        Ok(())
    }
    fn unify_level(&mut self, a: &L, b: &L, span: Span) -> Result<()> {
        let a = self.level_zonk(a)?;
        let b = self.level_zonk(b)?;
        if a == b { return Ok(()) }
        for (x,y) in [(&a,&b),(&b,&a)] {
            if let [(p,n)] = x.offsets() && *n == x.floor()
                && let Some(i) = self.metas.level_id(*p) {
                if y.offsets().iter().any(|(q,_)| q == p) { continue }
                let Some(floor) = y.floor().checked_sub(*n) else { continue };
                if y.offsets().iter().any(|(_,j)| j < n) { continue }
                let sol = if *n == 0 { y.clone() } else {
                    y.offsets().iter().try_fold(L::constant(floor), |v,&(q,j)|
                        L::param(q).add(j-n).map(|x| v.max(&x)))?
                };
                self.metas.levels[i].solution = Some(sol);
                self.metas.cache.get_mut().clear();
                self.metas.subst.get_mut().clear();
                self.metas.trail.push(Key::Level(i));
                return Ok(())
            }
        }
        for &(p,_) in a.offsets().iter().chain(b.offsets()) {
            if self.metas.level_id(p).is_none() { continue }
            return self.postpone(&Sort(a).expr(), &Sort(b).expr(), span)
        }
        Err(err("universe mismatch"))
    }
    fn enter(&self) -> Result<()> {
        self.work.borrow_mut().tick()?;
        if self.depth.get() >= MAX_DEPTH { return Err(k::Error::Depth.into()) }
        self.depth.set(self.depth.get()+1);
        Ok(())
    }
    pub(super) fn unify(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        self.enter()?;
        let result = self.compare(a,b,span).map_err(|e| e.at(span));
        self.depth.set(self.depth.get()-1);
        result
    }
    fn compare(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        if a == b { return Ok(()) }
        let a = self.beta(a)?;
        let b = self.beta(b)?;
        if a == b { return Ok(()) }
        // Orient flex-flex towards the smaller scope. Inspect each spine once.
        let (left,right) = (self.flex(&a),self.flex(&b));
        if left.is_some() || right.is_some() {
            if let (Some((i,_)),Some((j,_))) = (&left,&right) && i==j {
                return self.postpone(&a,&b,span)
            }
            let mut sides = [(left,&b),(right,&a)];
            sides.sort_by_key(|(x,_)| std::cmp::Reverse(x.as_ref().map_or(0,|(_,args)|args.len())));
            for (side,y) in sides {
                if let Some((i,args)) = side && self.assign(i,&args,y,span)? { return Ok(()) }
            }
            return self.postpone(&a,&b,span)
        }
        match (&*a,&*b) {
            (Pi(t,x),Pi(u,y)) | (Sigma(t,x),Sigma(u,y)) | (Lam(t,x),Lam(u,y)) => {
                self.unify(t,u,span)?;
                let n = self.ctx.len();
                self.ctx.push(None,t.clone());
                let r = self.unify(x,y,span);
                self.ctx.pop_to(n);
                return r
            }
            (Const(i,us),Const(j,vs)) if i==j && us.len()==vs.len() => {
                let mark = self.metas.mark();
                let result = us.iter().zip(vs).try_for_each(|(l, r)| self.unify_level(l, r, span));
                if result.is_ok() || self.delta(&a)?.is_none() { return result }
                self.metas.rollback(mark);
            }
            (Sort(l),Sort(r)) | (Unit(l),Unit(r)) | (Triv(l),Triv(r)) |
            (Empty(l),Empty(r)) | (SEmpty(l),SEmpty(r)) => return self.unify_level(l,r,span),
            (App(..),App(..)) => {
                let (h,xs) = a.spine();
                let (g,ys) = b.spine();
                if xs.len()==ys.len() && (h==g || matches!((&**h,&**g),(Const(i,_),Const(j,_)) if i==j)) {
                    let mark = self.metas.mark();
                    let attempt = self.unify(h,g,span).and_then(|_| {
                        for (x,y) in xs.iter().zip(ys) { self.unify(x,&y,span)? }
                        Ok(())
                    });
                    if attempt.is_ok() { return Ok(()) }
                    self.metas.rollback(mark);
                }
            }
            (Succ(x),NatLit(n)) | (NatLit(n),Succ(x)) if *n>0 =>
                return self.unify(x,&NatLit(n-1).expr(),span),
            (Zero,NatLit(0)) | (NatLit(0),Zero) => return Ok(()),
            (ElimNat(..) | J(..) | ElimSquash(..) | MkSquash(..), _) => {}
            _ if std::mem::discriminant(&*a)==std::mem::discriminant(&*b) => {
                let children = |t: &E| -> k::Result<Vec<E>> {
                    let mut v = vec![];
                    t.map(&mut v, |v, e, _| { v.push(e.clone()); Ok(e.clone()) }, |_, l| Ok(l.clone()))?;
                    Ok(v)
                };
                let xs = children(&a)?;
                if !xs.is_empty() {
                    let mark = self.metas.mark();
                    let result = xs.iter().zip(children(&b)?).try_for_each(|(x,y)| self.unify(x,&y,span));
                    if result.is_ok() { return Ok(()) }
                    self.metas.rollback(mark);
                }
            }
            _ => {}
        }
        // Later globals can depend on earlier ones only. Unfold one transparent
        // head at a time. Opaque proofs and axioms never participate.
        let left_first = constant(&a) >= constant(&b);
        for left in [left_first,!left_first] {
            if left {
                if let Some(t) = self.delta(&a)? { return self.unify(&t,&b,span) }
            } else if let Some(t) = self.delta(&b)? { return self.unify(&a,&t,span) }
        }
        // Ground iota, eta and proof irrelevance use the reference conversion
        // rules, closing over the local telescope (no pending declarations).
        let ctx = self.kernel_ctx(&[&a,&b])?;
        let left = bind(&ctx,a.clone(),true);
        let right = bind(&ctx,b.clone(),true);
        if self.kernel(|n| self.module.env.def_eq(self.univs.len() as u16,&left,&right,n))? {
            Ok(())
        } else { Err(err(format!("type mismatch: expected {}, found {}",brief(self.module,&b),brief(self.module,&a)))) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const AT: Span = Span { start: 1, end: 2 };
    fn nat_fn() -> E { Pi(Nat.expr(), Nat.expr()).expr() }

    #[test]
    fn checked_assign_and_compare_again() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module, &ast);
        let m = el.fresh(AT, Nat.expr())?;
        assert!(el.unify(&m, &Succ(m.clone()).expr(), AT).unwrap_err().message.contains("occurs"));
        assert!(el.unify(&m, &Triv(L::zero()).expr(), AT).is_err());
        el.ctx.push(None, Nat.expr());
        assert!(el.unify(&m, &var(0), AT).unwrap_err().message.contains("scope"));
        el.unify(&m, &Zero.expr(), AT)?;
        el.unify(&m, &NatLit(0).expr(), AT)?;
        assert!(el.unify(&m, &NatLit(1).expr(), AT).is_err());
        assert_eq!(el.metas.trail.len(), 1);
        Ok(())
    }

    #[test]
    fn pattern_permutation() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module, &ast);
        let m = el.fresh(AT, Pi(Nat.expr(), nat_fn()).expr())?;
        el.ctx.push(None, Nat.expr());
        el.ctx.push(None, Nat.expr());
        el.unify(&m.app(var(0)).app(var(1)), &var(1), AT)?;
        assert_eq!(el.zonk(&m.app(Zero.expr()).app(NatLit(4).expr()))?, NatLit(4).expr());
        Ok(())
    }

    #[test]
    fn solving_an_argument_wakes_the_blocked_head() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module, &ast);
        let f = el.fresh(AT, nat_fn())?;
        el.ctx.push(None, Nat.expr());
        let x = el.fresh(AT, Nat.expr())?;
        el.unify(&f.app(x.clone()), &var(0), AT)?;
        assert_eq!(el.metas.queue.len(), 1);
        el.unify(&x, &var(0), AT)?;
        el.drain()?;
        el.finish()?;
        assert_eq!(el.zonk(&f.app(Zero.expr()))?, Zero.expr());
        Ok(())
    }

    #[test]
    fn rollback_includes_levels_and_watch_lists() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module, &ast);
        let l = el.fresh_level(AT)?;
        let m = el.fresh(AT, Nat.expr())?;
        let mark = el.metas.mark();
        let f = el.fresh(AT, nat_fn())?;
        el.unify(&f.app(m.clone()), &Zero.expr(), AT)?;
        el.unify(&m, &Zero.expr(), AT)?;
        el.unify_level(&l, &L::constant(2), AT)?;
        assert_eq!(el.zonk(&m)?,Zero.expr());
        let combined = l.max(&L::constant(1));
        assert_eq!(el.level_zonk(&combined)?,L::constant(2));
        el.metas.rollback(mark);
        assert_eq!(el.level_zonk(&combined)?,combined);
        assert!(el.metas.terms[0].slot.watchers.is_empty());
        assert_eq!(el.metas.terms.len(), 1);
        assert_eq!(el.level_zonk(&l)?, l);
        assert_eq!(el.zonk(&m)?, m);
        el.unify(&m, &NatLit(4).expr(), AT)?;
        el.unify_level(&l, &L::constant(1), AT)?;
        el.drain()?;
        el.finish()
    }

    #[test]
    fn exponential_whnf_runs_out_of_fuel() -> Result<()> {
        let mut src = String::from("fn d0(A: Sort) -> Sort { A }");
        for i in 0..30 {
            src.push_str(&format!("fn d{}(A: Sort) -> Sort {{ d{i}(d{i}(A)) }}",i+1));
        }
        let module = elaborate(&src)?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        *el.work.get_mut() = Fuel::new(1000);
        let t = Const(module.lookup("d30").unwrap(),vec![]).expr().app(Nat.expr());
        assert!(el.whnf(&t).unwrap_err().message.contains("Fuel"));
        Ok(())
    }

    #[test]
    fn reductions_share_fuel_across_snapshots() -> Result<()> {
        let module = elaborate("fn id(n: Nat) -> Nat { n }")?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        *el.work.get_mut() = Fuel::new(3); // delta, beta, substitution
        let call = Const(module.lookup("id").unwrap(),vec![]).expr().app(Zero.expr());
        let mark = el.metas.mark();
        assert_eq!(el.whnf(&call)?,Zero.expr());
        el.metas.rollback(mark);
        assert!(el.whnf(&call).unwrap_err().message.contains("Fuel"));
        Ok(())
    }

    #[test]
    fn woken_contradiction_is_not_discarded() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module, &ast);
        let f = el.fresh(AT, nat_fn())?;
        el.unify(&f.app(Zero.expr()), &NatLit(1).expr(), AT)?;
        el.unify(&f, &Lam(Nat.expr(), var(0)).expr(), AT)?;
        assert_eq!(el.drain().unwrap_err().span, AT);
        Ok(())
    }
}
