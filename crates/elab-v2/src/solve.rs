use super::*;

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
    arity: usize,
}
struct Equation { keys: Vec<Key>, left: E, right: E, span: Span }
#[derive(Default)]
pub(super) struct MetaStore {
    terms: Vec<Meta>,
    levels: Vec<Slot<L>>,
    trail: Vec<Key>,
    queue: Vec<Option<Equation>>,
    cursor: usize,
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
    pub(super) fn finish(&self, module: &Module) -> Result<()> {
        for t in &self.terms {
            if t.slot.solution.is_none() {
                let ty = self.walk(&t.ty, &mut Fuel::new(WORK))?;
                let mut expected = &ty;
                for _ in 0..t.arity {
                    let Pi(_,body) = &**expected else { unreachable!() };
                    expected = body;
                }
                return Err(err(format!("unsolved hole, expected {}",brief(module,expected))).at(t.slot.span))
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
    fn level(&self, l: &L) -> k::Result<L> {
        let mut out = L::constant(l.floor());
        for &(p, offset) in l.offsets() {
            let Some(sol) = self.levels.get((!p) as usize).and_then(|s| s.solution.as_ref()) else {
                out = out.max(&L::param(p).add(offset)?);
                continue
            };
            out = out.max(&self.level(sol)?.add(offset)?);
        }
        Ok(out)
    }
    fn walk(&self, e: &E, fuel: &mut Fuel) -> k::Result<E> {
        fuel.enter()?;
        fuel.tick()?;
        // Visit a spine once. Substituting the whole creation telescope also
        // avoids repeatedly shifting the arguments of a wide contextual hole.
        let (head, args) = e.spine();
        let result = if let Const(id, _) = **head && let Some(i) = self.meta(id)
            && let Some(sol) = &self.terms[i].slot.solution {
            let mut body = sol;
            let mut used = 0;
            while used < args.len() && let Lam(_, b) = &**body {
                used += 1;
                body = b;
            }
            let r = fuel.replace(body, &args[..used], 0, 0)?;
            self.walk(&r.apps(args.into_iter().skip(used)), fuel)?
        } else {
            let mut r = head.map(&mut (self, &mut *fuel), |(me, f), x, _| me.walk(x, f), |(me, _), l| me.level(l))?.expr();
            for x in args { r = r.app(self.walk(&x, fuel)?); }
            r
        };
        fuel.leave();
        Ok(result)
    }
}
impl Elab<'_> {
    pub(super) fn fresh_level(&mut self, span: Span) -> Result<L> {
        let i = self.metas.levels.len();
        if i + self.univs.len() >= u16::MAX as usize { return Err(err("too many levels")) }
        self.metas.levels.push(Slot::new(span));
        Ok(L::param(!(i as u16)))
    }
    pub(super) fn fresh(&mut self, span: Span, ty: E) -> Result<E> {
        let i = self.metas.terms.len();
        if i + self.module.env.len() + self.pending.signatures.len() >= u32::MAX as usize {
            return Err(err("too many metas"))
        }
        let arity = self.ctx.len();
        self.metas.terms.push(Meta { slot: Slot::new(span),
            ty: bind(&self.ctx.types, ty, false), arity });
        Ok(Const(!(i as u32), vec![]).expr().apps((0..arity).rev().map(var)))
    }
    pub(super) fn zonk(&self, t: &E) -> Result<E> {
        if self.metas.trail.is_empty() { return Ok(t.clone()) }
        Ok(self.metas.walk(t, &mut Fuel::new(WORK))?)
    }
    pub(super) fn level_zonk(&self, l: &L) -> Result<L> { Ok(self.metas.level(l)?) }
    pub(super) fn signature(&self, id: u32, ls: &[L]) -> Result<E> {
        if let Some(i) = self.metas.meta(id) { return Ok(self.metas.terms[i].ty.clone()) }
        if let Some(i) = (id as usize).checked_sub(self.module.env.len()) {
            return self.pending.signatures.get(i).cloned().ok_or_else(|| err("unknown family"))
        }
        levels(&self.module.env.decl(id)?.ty, ls)
    }
    fn delta(&self, t: &E) -> Result<Option<E>> {
        let (head, args) = t.spine();
        if let Const(id, ls) = &**head && let Ok(entry) = self.module.env.decl(*id)
            && let Kind::Def(body) = &entry.kind {
            return Ok(Some(levels(body, ls)?.apps(args)))
        }
        Ok(None)
    }
    pub(super) fn beta(&self, e: &E) -> Result<E> {
        let mut t = self.zonk(e)?;
        loop {
            let (h,args) = t.spine();
            match &**h {
                Lam(_,b) if !args.is_empty() => t = sub(b,&args[0])?.apps(args.into_iter().skip(1)),
                Fst(p) | Snd(p) => {
                    let pair = self.whnf(p)?;
                    let Pair(_,a,b) = &*pair else { break };
                    t = if matches!(&**h,Fst(_)) { a } else { b }.apps(args);
                }
                _ => break,
            }
        }
        Ok(t)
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
            let ctx = self.ctx.types.iter().map(|a| self.zonk(a)).collect::<Result<Vec<_>>>()?;
            return Ok(self.module.env.whnf_in(self.univs.len() as u16, &ctx, &t, WORK)?)
        }
        Ok(t)
    }
    pub(super) fn pi(&self, t: &E) -> Result<(E,E)> {
        if let Pi(a,b) = &*self.whnf(t)? { Ok((a.clone(), b.clone())) }
        else { Err(err(format!("expected Pi, got {t:?}"))) }
    }
    // Type synthesis for already elaborated subterms. Surface constructors
    // check their operands before constructing these nodes.
    pub(super) fn type_of(&mut self, t: &E) -> Result<E> {
        Ok(match &**t {
            Var(i) => {
                let j = self.ctx.len().checked_sub(*i as usize+1).ok_or_else(|| err("escaping variable"))?;
                self.ctx.get(j)?.1
            }
            Const(i,ls) => self.signature(*i,ls)?,
            Sort(l) => Sort(l.succ()?).expr(),
            Nat => Sort(L::zero()).expr(),
            NatLit(_) | Zero | Succ(_) => Nat.expr(),
            Unit(l) | Empty(l) | SEmpty(l) => Sort(l.clone()).expr(),
            Triv(l) => Unit(l.clone()).expr(),
            App(f,x) => {
                let ft = self.type_of(f)?;
                sub(&self.pi(&ft)?.1,x)?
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
                if matches!(&**t,Fst(_)) { a.clone() } else { sub(b,&Fst(p.clone()).expr())? }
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
        if args.len() < meta.arity { return Ok(false) }
        let mut vars = vec![];
        for arg in args {
            let Var(x) = **arg else { return Ok(false) };
            if vars.contains(&x) { return Ok(false) }
            vars.push(x);
        }
        // Invert the pattern substitution. The result is closed once wrapped
        // in the formal telescope. Check occurs after instantiating solutions.
        fn invert(t: &E, id: u32, vars: &[u32], d: u32) -> k::Result<E> {
            match &**t {
                Const(j,_) if *j == id => Err(k::Error::Mismatch),
                Var(j) if *j >= d => {
                    let x = vars.iter().rev().position(|v| *v == j-d).ok_or(k::Error::Unbound(*j))?;
                    Ok(Var(d+x as u32).expr())
                }
                _ => Ok(t.map(&mut (), |_, e, n| invert(e, id, vars, d + n), |_, l| Ok(l.clone()))?.expr()),
            }
        }
        let body = invert(rhs, !(i as u32), &vars, 0).map_err(|e| match e {
            k::Error::Mismatch => err("occurs check failed"),
            _ => err("variable escapes hole scope"),
        })?;
        let mut expected = meta.ty.clone();
        let mut dom = vec![];
        for _ in args {
            let (a,b) = self.pi(&expected)?;
            dom.push(a);
            expected = b;
        }
        let sol = bind(&dom, body, true);
        let target = meta.ty.clone();
        let got = self.type_of(&sol)?;
        self.unify(&got,&target,span)?;
        if let Some(previous) = self.metas.terms[i].slot.solution.clone() {
            self.unify(&sol, &previous, span)?;
            return Ok(true)
        }
        // Type unification may itself have solved dependencies of the RHS.
        let sol = self.zonk(&sol)?;
        invert(&sol, !(i as u32), &[], 0).map_err(|_| err("cyclic assignment"))?;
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
                    let i = (!p) as usize;
                    if i < store.levels.len() { ls.push(Key::Level(i)); }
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
                && let Some(slot) = self.metas.levels.get_mut((!*p) as usize) {
                if y.offsets().iter().any(|(q,_)| q == p) { continue }
                let mut sol = L::constant(y.floor().checked_sub(*n).ok_or_else(||err("level mismatch"))?);
                for &(q,j) in y.offsets() {
                    sol = sol.max(&L::param(q).add(j.checked_sub(*n).ok_or_else(||err("level mismatch"))?)?);
                }
                slot.solution = Some(sol);
                self.metas.trail.push(Key::Level((!*p) as usize));
                return Ok(())
            }
        }
        for &(p,_) in a.offsets().iter().chain(b.offsets()) {
            if (!p) as usize >= self.metas.levels.len() { continue }
            return self.postpone(&Sort(a).expr(), &Sort(b).expr(), span)
        }
        Err(err("universe mismatch"))
    }
    pub(super) fn unify(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        self.compare(a,b,span).map_err(|e| e.at(span))
    }
    fn compare(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        if a == b { return Ok(()) }
        let a = self.beta(a)?;
        let b = self.beta(b)?;
        if a == b { return Ok(()) }
        let mut blocked = false;
        // Orient flex-flex towards the smaller scope.
        let arity = |t: &E| self.flex(t).map_or(0, |(_, args)| args.len());
        let sides = if arity(&a) < arity(&b) { [(&b, &a), (&a, &b)] }
            else { [(&a, &b), (&b, &a)] };
        for (x, y) in sides {
            if let Some((i,args)) = self.flex(x) {
                if self.flex(y).is_none_or(|(j,_)| j != i)
                    && self.assign(i,&args,y,span)? { return Ok(()) }
                blocked = true;
            }
        }
        if blocked { return self.postpone(&a, &b, span) }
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
            (ElimNat(..) | J(..) | ElimSquash(..), _) => {}
            _ if std::mem::discriminant(&*a)==std::mem::discriminant(&*b) => {
                let children = |t: &E| -> k::Result<Vec<E>> {
                    let mut v = vec![];
                    t.map(&mut v, |v, e, _| { v.push(e.clone()); Ok(e.clone()) }, |_, l| Ok(l.clone()))?;
                    Ok(v)
                };
                let xs = children(&a)?;
                if !xs.is_empty() {
                    for (x,y) in xs.iter().zip(children(&b)?) { self.unify(x,&y,span)? }
                    return Ok(())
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
        let close = |t| self.zonk(&bind(&self.ctx.types,t,true));
        if self.module.env.def_eq(self.univs.len() as u16,&close(a.clone())?,&close(b.clone())?,WORK)? {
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
        el.metas.finish(el.module)?;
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
        el.metas.rollback(mark);
        assert!(el.metas.terms[0].slot.watchers.is_empty());
        assert_eq!(el.metas.terms.len(), 1);
        assert_eq!(el.level_zonk(&l)?, l);
        assert_eq!(el.zonk(&m)?, m);
        el.unify(&m, &NatLit(4).expr(), AT)?;
        el.unify_level(&l, &L::constant(1), AT)?;
        el.drain()?;
        el.metas.finish(el.module)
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
