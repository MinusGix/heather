use super::*;
use std::cell::RefCell;

// Open terms use a disjoint suffix of K1 IDs as temporary slots. Each term
// slot is a closed function applied to its creation telescope. Consequently
// ordinary substitution (even beneath a binder) also substitutes its context.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Key { Term(usize), Level(usize) }
struct Slot<T> {
    name: Option<Arc<str>>,
    span: Span,
    solution: Option<T>,
    watchers: Vec<usize>,
}
impl<T> Slot<T> {
    fn new(span: Span, name: Option<Arc<str>>) -> Self {
        Self { name, span, solution: None, watchers: vec![] }
    }
}
struct Meta {
    slot: Slot<E>,
    ty: E,
    // Both type and solution are open in these domains. Materialize
    // the closed signature only when synthesis requests the bare head.
    domains: Vec<E>,
}
enum Goal {
    Equal(E, E, Box<Context>),
    Instance { hole: E, ty: E, context: Box<Context> },
}
struct Constraint { keys: Vec<Key>, goal: Goal, span: Span }
struct Zonked {
    _input: E,
    result: E,
    ordinary_app: bool,
}
#[derive(Default)]
pub(super) struct MetaStore {
    terms: Vec<Meta>,
    levels: Vec<Slot<L>>,
    trail: Vec<Key>,
    queue: Vec<Option<Constraint>>,
    cursor: usize,
    // Values are valid only for the current assignment generation.
    // Retain the input so its address cannot be recycled between walks.
    cache: RefCell<HashMap<*const k::Node,Zonked>>,
    rigid: usize,
    subst: RefCell<Substitution>,
}

// Keep the identity table across assignments. Invalidate only entries
// actually resolved, so independent singleton solutions stay cheap.
#[derive(Default)]
struct Substitution {
    table: Vec<L>,
    resolved: Vec<u16>,
}
impl Substitution {
    fn clear(&mut self) {
        for p in self.resolved.drain(..) { self.table[p as usize] = L::param(p) }
    }
}
#[derive(Clone, Copy)]
pub(super) struct Mark { terms: usize, levels: usize, trail_len: usize, queue: usize }
// Bound diagnostics even for deeply nested kernel terms.
pub(super) fn brief(module: &Module, t: &E) -> String {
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
            if name.len() <= 64 { return name.clone() }
            let end = name.floor_char_boundary(64 - '…'.len_utf8());
            return format!("{}…",&name[..end])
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
            let constraint = self.queue.pop().unwrap().unwrap();
            for key in constraint.keys { self.watchers(key).pop(); }
        }
        self.terms.truncate(m.terms);
        self.levels.truncate(m.levels);
    }
    // Speculation restores assignments and watchers, never the work budget.
    pub(super) fn retry(&mut self, mark: Mark, result: Result<()>) -> Result<()> {
        self.rollback(mark);
        result.or_else(|e| if e.is_resource_error() { Err(e) } else { Ok(()) })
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
    // A kernel reduction or a nominal lookup may encounter a placeholder
    // before finish. Report its creation site, preserving unrelated errors.
    pub(super) fn diagnostic(&self, e: Error, module: &Module, work: &mut Fuel) -> Error {
        match e.kernel {
            Some(k::Error::Unknown(id)) => if let Some(i) = self.meta(id) {
                return self.term_error(i, module, work)
            },
            Some(k::Error::Level) => if let Some(l) = self.levels.iter().find(|l| l.solution.is_none()) {
                return Self::level_error(l)
            },
            _ => {}
        }
        e
    }
    fn term_error(&self, i: usize, module: &Module, work: &mut Fuel) -> Error {
        let t = &self.terms[i];
        let expected = match self.walk(&t.ty, work) {
            Ok(ty) => ty,
            Err(e) => return e.into(),
        };
        let name = t.slot.name.as_ref().map_or(String::new(), |n| format!(" for `{n}`"));
        err(format!("unsolved hole{name}, expected {}", brief(module,&expected))).at(t.slot.span)
    }
    fn level_error(l: &Slot<L>) -> Error {
        let name = l.name.as_ref().map_or(String::new(), |n| format!(" `{n}`"));
        err(format!("unsolved universe hole{name}, expected level")).at(l.span)
    }
    pub(super) fn finish(&self, module: &Module, work: &mut Fuel) -> Result<()> {
        for (i,t) in self.terms.iter().enumerate() {
            if t.slot.solution.is_none() {
                return Err(self.term_error(i,module,work))
            }
        }
        for l in &self.levels {
            if l.solution.is_none() { return Err(Self::level_error(l)) }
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
    // Resolve each solved parameter once per assignment generation, including
    // singleton chains. K1 charges both the input and the expanded offsets.
    fn resolve(&self, l: &L, depth: usize, fuel: &mut Fuel) -> k::Result<L> {
        if depth >= MAX_DEPTH { return Err(k::Error::Depth) }
        fuel.charge(l.offsets().len())?;
        let mut changed = false;
        for &(p,_) in l.offsets() {
            let Some(i) = self.level_id(p) else { continue };
            let Some(sol) = &self.levels[i].solution else { continue };
            changed = true;
            let mut cache = self.subst.borrow_mut();
            let start = cache.table.len();
            let end = self.rigid+self.levels.len();
            fuel.charge(end.saturating_sub(start))?;
            cache.table.extend((start..end).map(|j| L::param(j as u16)));
            if cache.table[p as usize].offsets() == [(p,0)] {
                drop(cache);
                let value = self.resolve(sol,depth+1,fuel)?;
                let mut cache = self.subst.borrow_mut();
                cache.table[p as usize] = value;
                cache.resolved.push(p);
            }
        }
        if changed { l.subst_metered(&self.subst.borrow().table,fuel) } else { Ok(l.clone()) }
    }
    fn walk(&self, e: &E, fuel: &mut Fuel) -> k::Result<E> {
        Ok(self.walk_flag(e,fuel)?.0)
    }
    fn walk_flag(&self, e: &E, fuel: &mut Fuel) -> k::Result<(E,bool)> {
        if matches!(**e, Var(_) | Nat | NatLit(_) | Zero) { return Ok((e.clone(),true)) }
        if let Some(t) = self.cache.borrow().get(&std::ptr::from_ref(&**e)) {
            return Ok((t.result.clone(),t.ordinary_app))
        }
        fuel.enter()?;
        let result = self.walk_inner(e,fuel);
        fuel.leave();
        result
    }
    fn remember(&self, e: &E, result: &E, ordinary_app: bool) {
        self.cache.borrow_mut().insert(std::ptr::from_ref(&**e), Zonked {
            _input: e.clone(), result: result.clone(), ordinary_app,
        });
    }
    fn ordinary_cached(&self, e: &E) -> bool {
        self.cache.borrow().get(&std::ptr::from_ref(&**e)).is_some_and(|v| v.ordinary_app)
    }
    fn walk_inner(&self, e: &E, fuel: &mut Fuel) -> k::Result<(E,bool)> {
        fuel.tick()?;
        // `ordinary_app == true` means appending another argument to `e`
        // yields `App(walk(e), walk(arg))` (no solved-meta lambda can consume it).
        let mut head = e;
        let mut spine = vec![];
        while let App(f,x) = &**head {
            if self.ordinary_cached(head) {
                break
            }
            fuel.tick()?;
            spine.push((head,f,x));
            head = f;
        }
        let mut ordinary = true;
        let result = if !self.ordinary_cached(head)
            && let Const(id, _) = **head && let Some(i) = self.meta(id)
            && let Some(sol) = &self.terms[i].slot.solution {
            let spine: Vec<_> = spine.into_iter().rev().collect();
            let mut body = sol;
            let mut used = self.terms[i].domains.len();
            // Substitute the creation telescope in one pass, never partially.
            if used > spine.len() { return Err(k::Error::Mismatch) }
            while used < spine.len() && let Lam(_, b) = &**body {
                used += 1;
                body = b;
            }
            fuel.charge(spine.len())?;
            let args: Vec<_> = spine.iter().take(used).map(|(_,_,x)| (*x).clone()).collect();
            let mut r = fuel.replace(body, &args, 0, 0)?;
            let mut body_is_lam = matches!(&**body, Lam(_, _));
            let mut extra: Vec<E> = vec![];
            let mut aliases: Vec<E> = vec![];
            let mut alias_chain = self.terms[i].domains.is_empty() && !body_is_lam;
            while !body_is_lam {
                // If `r` is already cached as ordinary, it cannot consume any args.
                if self.ordinary_cached(&r) { break }
                let mut r_args = vec![];
                let mut cur = &r;
                while let App(f, x) = &**cur {
                    if self.ordinary_cached(cur) { break }
                    fuel.tick()?;
                    r_args.push(x.clone());
                    cur = f;
                }
                if self.ordinary_cached(cur) { break }
                let Const(id2, _) = **cur else { break };
                let Some(i2) = self.meta(id2) else { break };
                let Some(sol2) = &self.terms[i2].slot.solution else { break };
                fuel.tick()?;
                let d2 = self.terms[i2].domains.len();
                let is_bare = alias_chain && extra.is_empty() && r_args.is_empty()
                    && d2 == 0 && !matches!(&**sol2, Lam(_, _));
                if is_bare {
                    aliases.push(r.clone());
                } else {
                    alias_chain = false;
                    aliases.clear();
                }
                extra.extend(r_args);
                let avail = extra.len() + (spine.len() - used);
                if d2 > avail { return Err(k::Error::Mismatch) }
                let mut b2 = sol2;
                let mut take = d2;
                while take < avail && let Lam(_, b) = &**b2 {
                    take += 1;
                    b2 = b;
                }
                let mut args2 = Vec::with_capacity(take);
                while args2.len() < take && let Some(a) = extra.pop() {
                    args2.push(a);
                }
                let rem = take - args2.len();
                if rem > 0 {
                    args2.extend(spine[used..used+rem].iter().map(|(_,_,x)| (*x).clone()));
                    used += rem;
                }
                r = fuel.replace(b2, &args2, 0, 0)?;
                body_is_lam = matches!(&**b2, Lam(_, _));
            }
            if !extra.is_empty() {
                r = r.apps(extra.into_iter().rev());
            }
            let (r_val, r_ord) = if !body_is_lam {
                self.walk_flag(&r, fuel)?
            } else {
                (r.clone(), false)
            };
            if !body_is_lam && r_ord {
                let mut result = r_val;
                for a in &aliases {
                    self.remember(a, &result, true);
                }
                if used > 0 {
                    self.remember(spine[used-1].0, &result, true);
                } else if spine.is_empty() {
                    let head_ord = self.terms[i].domains.is_empty();
                    self.remember(e, &result, head_ord);
                    return Ok((result, head_ord))
                } else {
                    self.remember(head, &result, true);
                }
                for (app, _, x) in &spine[used..] {
                    fuel.tick()?;
                    let v = self.walk(x, fuel)?;
                    result = result.app(v);
                    self.remember(app, &result, true);
                }
                return Ok((result, true))
            }
            ordinary = false;
            let bare_aliases = alias_chain && used == 0 && spine.is_empty();
            let res = if used == spine.len() {
                if body_is_lam { self.walk(&r, fuel)? } else { r_val }
            } else {
                let rest = spine.into_iter().skip(used).map(|(_,_,x)| x.clone());
                self.walk(&r.apps(rest), fuel)?
            };
            if bare_aliases {
                for a in &aliases {
                    self.remember(a, &res, false);
                }
            }
            res
        } else if !spine.is_empty() {
            let mut result = self.walk(head,fuel)?;
            for (app,f,x) in spine.into_iter().rev() {
                fuel.tick()?;
                let v = self.walk(x,fuel)?;
                result = if std::ptr::eq(&*result,&**f) && std::ptr::eq(&*v,&**x) {
                    app.clone()
                } else { result.app(v) };
                self.remember(app,&result,true);
            }
            return Ok((result,true))
        } else {
            let mut changed = false;
            let node = head.map(&mut (&mut *fuel,&mut changed), |(f,c),x,_| {
                let y = self.walk(x,f)?;
                **c |= !std::ptr::eq(&**x,&*y);
                Ok(y)
            }, |(f,c),l| {
                let r = self.resolve(l,0,f)?;
                **c |= r != *l;
                Ok(r)
            })?;
            if changed { node.expr() } else { head.clone() }
        };
        self.remember(e,&result,ordinary);
        Ok((result,ordinary))
    }
}
#[derive(Default)]
struct Synthesis {
    base: usize,
    binder_reads: usize,
    types: HashMap<(*const k::Node,usize),E>,
}
#[derive(Clone, Copy)]
pub(super) enum Reduction<'a> {
    Beta,
    Whnf,
    Omega(&'a heather_k1_omega::NatArithLemmas),
}

impl Reduction<'_> {
    fn unfolds(self, id: u32, scrutinee: bool) -> bool {
        match self {
            Self::Beta => scrutinee,
            Self::Whnf => true,
            Self::Omega(laws) => ![laws.le,laws.lt,laws.add,laws.mul].contains(&id),
        }
    }
}

impl Elab<'_> {
    pub(super) fn fresh_level(&mut self, span: Span) -> Result<L> {
        self.named_level(span,None)
    }
    pub(super) fn named_level(&mut self, span: Span, name: Option<Arc<str>>) -> Result<L> {
        let i = self.metas.levels.len();
        if i + self.rigid() >= u16::MAX as usize { return Err(err("too many levels")) }
        self.metas.rigid = self.rigid();
        self.metas.levels.push(Slot::new(span,name));
        Ok(L::param((self.rigid()+i) as u16))
    }
    pub(super) fn fresh(&mut self, span: Span, ty: E) -> Result<E> {
        self.named_term(span,ty,None)
    }
    pub(super) fn named_term(&mut self, span: Span, ty: E, name: Option<Arc<str>>) -> Result<E> {
        let i = self.metas.terms.len();
        if i + self.module.env.len() + self.pending.signatures.len() >= u32::MAX as usize {
            return Err(err("too many metas"))
        }
        let arity = self.ctx.len();
        self.metas.terms.push(Meta { slot: Slot::new(span,name),
            ty, domains: self.ctx.types.clone() });
        Ok(Const(!(i as u32), vec![]).expr().apps((0..arity).rev().map(var)))
    }
    pub(super) fn zonk(&self, t: &E) -> Result<E> {
        if self.metas.trail.is_empty() { return Ok(t.clone()) }
        Ok(self.metas.walk(t, &mut self.work.borrow_mut())?)
    }
    pub(super) fn level_zonk(&self, l: &L) -> Result<L> { Ok(self.metas.resolve(l,0,&mut self.work.borrow_mut())?) }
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
    fn unfold(&self, head: &E) -> Result<Option<E>> {
        if let Const(id, ls) = &**head && let Ok(entry) = self.module.env.decl(*id)
            && let Kind::Def(body) = &entry.kind {
            let mut work = self.work.borrow_mut();
            work.tick()?;
            return Ok(Some(work.levels(body, ls)?))
        }
        Ok(None)
    }
    fn collect_args<'a>(&self, mut t: &'a E, stack: &mut Vec<E>) -> Result<&'a E> {
        while let App(f,x) = &**t {
            self.work.borrow_mut().tick()?;
            stack.push(x.clone());
            t = f;
        }
        Ok(t)
    }
    fn reapply(&self, head: &E, stack: Vec<E>) -> Result<E> {
        self.work.borrow_mut().charge(stack.len())?;
        Ok(head.apps(stack.into_iter().rev()))
    }
    fn delta(&self, t: &E) -> Result<Option<E>> {
        let mut stack = vec![];
        let head = self.collect_args(t,&mut stack)?;
        self.unfold(head)?.map(|body| self.reapply(&body,stack)).transpose()
    }
    pub(super) fn beta(&self, e: &E) -> Result<E> {
        self.reduce(e,self.ctx.len(),Reduction::Beta)
    }
    // Telescope domains are scoped over the preceding locals only.
    pub(super) fn reduce(&self, e: &E, locals: usize, mode: Reduction<'_>) -> Result<E> {
        let mut t = self.zonk(e)?;
        let mut stack = vec![];
        // Suspend eliminators and arithmetic probes on the same heap stack.
        // Bound speculative arithmetic work separately from ordinary iota.
        const MAX_PROBES: usize = 64;
        let mut probes = 0;
        const MAX_PENDING: usize = 4096;
        struct Frame {
            head: E,
            args: Vec<E>,
            probe: bool,
        }
        let mut pending: Vec<Frame> = vec![];
        'reduce: loop {
            let h = self.collect_args(&t,&mut stack)?;
            t = match &**h {
                Lam(_,b) if !stack.is_empty() => {
                    let mut work = self.work.borrow_mut();
                    work.tick()?;
                    work.sub(b,&stack.pop().unwrap())?
                }
                Var(i) if let Some(level) = locals.checked_sub(*i as usize + 1)
                    && let Some(def) = self.ctx.definitions.get(&level) => {
                    def.used.set(true);
                    self.work.borrow_mut().tick()?;
                    let by = *i as usize + 1;
                    let mut cache = def.lifted.borrow_mut();
                    if cache.as_ref().is_none_or(|(n,_)| *n != by) {
                        *cache = Some((by,self.up(&def.value,by)?));
                    }
                    self.zonk(&cache.as_ref().unwrap().1)?
                }
                // Preserve computational order for diagnostics, even behind aliases.
                Const(id,_) if matches!(mode,Reduction::Omega(_)) && pending.is_empty()
                    && self.module.order.as_ref().is_some_and(|o|o.ops[2..].contains(id)) =>
                    return self.reapply(h,stack),
                Const(id,_) if mode.unfolds(*id,!pending.is_empty()) && let Some(body) = self.unfold(h)? => body,
                _ => {
                    // Add recurses on its first argument. Only probe it for a
                    // Nat match. Mul is sealed, so it cannot expose a constructor.
                    let probe = matches!((mode,&**h), (Reduction::Omega(laws),Const(id,_))
                        if *id == laws.add)
                        && stack.len() == 2
                        && pending.last().is_some_and(|f| f.probe || matches!(*f.head,ElimNat(..)));
                    let target = if probe {
                        if probes >= MAX_PROBES { return Err(k::Error::Depth.into()) }
                        probes += 1;
                        stack.last()
                    } else { self.scrutinee(h,&stack) };
                    if let Some(target) = target {
                        self.work.borrow_mut().tick()?;
                        if pending.len() >= MAX_PENDING { return Err(k::Error::Depth.into()) }
                        let next = self.zonk(target)?;
                        pending.push(Frame { head:h.clone(), args:std::mem::take(&mut stack), probe });
                        next
                    } else {
                        let mut head = h.clone();
                        loop {
                            let scrut = self.reapply(&head,stack)?;
                            let Some(frame) = pending.pop() else { return Ok(scrut) };
                            head = frame.head;
                            stack = frame.args;
                            if frame.probe {
                                probes -= 1;
                                // Mirror the installed Add equations, keeping the
                                // recursive call visible to omega's arithmetic parser.
                                let pred = match &*scrut {
                                    Zero | NatLit(0) => None,
                                    Succ(k) => Some(k.clone()),
                                    NatLit(n) => Some(NatLit(n-1).expr()),
                                    _ => continue,
                                };
                                self.work.borrow_mut().tick()?;
                                stack.pop(); // probed first argument
                                let rhs = stack.pop().unwrap();
                                t = match pred {
                                    None => rhs,
                                    Some(k) => Succ(head.app(k).app(rhs)).expr(),
                                };
                                continue 'reduce
                            }
                            if let Some((value,used)) = self.iota(&head,&stack,&scrut)? {
                                self.work.borrow_mut().tick()?;
                                stack.truncate(stack.len()-used);
                                t = value;
                                continue 'reduce
                            }
                            // Stuck eliminators retain their original operand.
                        }
                    }
                }
            }
        }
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
    pub(super) fn mark_locals(&self, t: &E, used: &mut [bool]) -> Result<()> {
        Walk::new(&mut self.work.borrow_mut()).map(t,0,&mut |e,d| {
            if e.loose_bvars() <= u64::from(d) { return Ok(Some(e.clone())) }
            if let Var(i) = **e {
                let level = used.len().checked_sub((i-d) as usize+1).ok_or(k::Error::Unbound(i))?;
                used[level] = true;
            }
            Ok(None)
        })?;
        Ok(())
    }
    pub(super) fn tactic_ctx(&self, goal: &E, proofs: &[E]) -> Result<(Vec<E>,u16)> {
        self.tactic_ctx_in(goal,proofs,&self.ctx.types)
    }
    pub(super) fn tactic_ctx_in(&self, goal: &E, proofs: &[E], domains: &[E]) -> Result<(Vec<E>,u16)> {
        let mut terms: Vec<_> = std::iter::once(goal).chain(proofs).collect();
        let ctx = self.kernel_ctx(&terms,domains,false)?;
        terms.extend(&ctx);
        // Treat open header levels as rigid only in the tactic kernel. Keep
        // their slot indices so final zonking also substitutes into the proof.
        let mut levels = self.univs.len() as u16;
        let mut headers = HashSet::new();
        for l in self.generic_levels.values() {
            if let [(id,0)] = self.level_zonk(l)?.offsets()
                && let Some(i) = self.metas.level_id(*id) {
                headers.insert(Key::Level(i));
                levels = levels.max(*id + 1);
            }
        }
        if self.dependencies(&terms)?.iter().any(|key| !headers.contains(key)) {
            return Err(err("tactic needs a fully resolved goal and rules"))
        }
        Ok((ctx,levels))
    }
    // Keep indices stable by replacing unused assumptions with Nat. Mark
    // dependencies backwards so a used domain retains all its own locals.
    // Conversion substitutes definitions, so retain values in those slots
    // instead of domains. Tactics expect an ordinary type telescope.
    fn kernel_ctx(&self, terms: &[&E], domains: &[E], unfold: bool) -> Result<Vec<E>> {
        let mut used = vec![false;domains.len()];
        for t in terms { self.mark_locals(t,&mut used)? }
        let mut ctx = vec![Nat.expr();used.len()];
        for i in (0..used.len()).rev() {
            if used[i] {
                ctx[i] = if unfold && let Some(def) = self.ctx.definitions.get(&i) {
                    def.used.set(true);
                    self.zonk(&def.value)?
                } else { self.zonk(&domains[i])? };
                self.mark_locals(&ctx[i],&mut used[..i])?;
            }
        }
        Ok(ctx)
    }
    pub(super) fn whnf(&self, e: &E) -> Result<E> {
        self.reduce(e,self.ctx.len(),Reduction::Whnf)
    }
    pub(super) fn pi(&self, t: &E) -> Result<(E,E)> {
        if let Pi(a,b) = &**t { return Ok((a.clone(), b.clone())) }
        if let Pi(a,b) = &*self.whnf(t)? { Ok((a.clone(), b.clone())) }
        else { Err(err(format!("expected Pi, got {}",brief(self.module,t)))) }
    }
    // Type synthesis for already elaborated subterms. Surface constructors
    // check their operands before constructing these nodes.
    pub(super) fn type_of(&mut self, t: &E) -> Result<E> {
        let mut cache = Synthesis { base: self.ctx.len(), ..Default::default() };
        self.synth(t,&mut cache)
    }
    fn synth(&mut self, t: &E, cache: &mut Synthesis) -> Result<E> {
        self.enter()?;
        let result = self.synth_inner(t,cache);
        self.depth.set(self.depth.get()-1);
        result
    }
    // At a fixed depth the original telescope is immutable. A subtree that
    // reads a binder introduced during synthesis may distinguish sibling
    // environments at that depth, so never cache such a result.
    // Binder-dependent DAGs can repeat work until fuel runs out. Reusing
    // those results would require identifying the relevant binder types.
    fn synth_inner(&mut self, t: &E, cache: &mut Synthesis) -> Result<E> {
        let shared = matches!(&**t,Pi(..) | Sigma(..));
        let depth = if t.loose_bvars()==0 { 0 } else { self.ctx.len() };
        let key = (std::ptr::from_ref(&**t),depth);
        if shared && let Some(ty) = cache.types.get(&key) { return Ok(ty.clone()) }
        let reads = cache.binder_reads;
        let ty = match &**t {
            Var(i) => {
                let j = self.ctx.len().checked_sub(*i as usize+1).ok_or_else(|| err("escaping variable"))?;
                if j >= cache.base { cache.binder_reads += 1 }
                self.local(j)?.1
            }
            Const(i,ls) => self.signature(*i,ls)?,
            Sort(l) => Sort(l.succ()?).expr(),
            Nat => Sort(L::zero()).expr(),
            NatLit(_) | Zero | Succ(_) => Nat.expr(),
            Unit(l) | Empty(l) | SEmpty(l) => Sort(l.clone()).expr(),
            Triv(l) => Unit(l.clone()).expr(),
            App(f,x) => {
                let ft = self.synth(f,cache)?;
                self.sub(&self.pi(&ft)?.1,x)?
            }
            Pi(a,b) | Sigma(a,b) | Lam(a,b) => {
                let n = self.ctx.len();
                self.ctx.push(None,a.clone());
                let r = self.synth(b,cache);
                self.ctx.pop_to(n);
                let r = r?;
                if matches!(&**t,Lam(..)) { Pi(a.clone(),r).expr() }
                else {
                    let domain = self.synth(a,cache)?;
                    Sort(self.as_sort(&domain)?.max(&self.as_sort(&r)?)).expr()
                }
            }
            Pair(s,_,_) => s.clone(),
            Fst(p) | Snd(p) => {
                let pt = self.synth(p,cache)?;
                let Sigma(a,b) = &*self.whnf(&pt)? else { return Err(err("expected Sigma")) };
                if matches!(&**t,Fst(_)) { a.clone() } else { self.sub(b,&Fst(p.clone()).expr())? }
            }
            Id(a,..) | SEq(a,..) | Squash(a) => {
                let ty = self.synth(a,cache)?;
                Sort(self.as_sort(&ty)?).expr()
            }
            Refl(a,x) => Id(a.clone(),x.clone(),x.clone()).expr(),
            SRefl(a,x) => SEq(a.clone(),x.clone(),x.clone()).expr(),
            MkSquash(a,_) => Squash(a.clone()).expr(),
            ElimEmpty(m,x) | ElimSEmpty(m,x) | ElimNat(m,_,_,x) => m.app(x.clone()),
            ElimSquash(m,_,x) => Squash(m.app(x.clone())).expr(),
            UnsquashEmpty(p) => {
                let pt = self.synth(p,cache)?;
                let Squash(a) = &*self.whnf(&pt)? else { return Err(err("expected Squash")) };
                a.clone()
            }
            J(m,_,p) => {
                let pt = self.synth(p,cache)?;
                let Id(_,_,y) = &*self.whnf(&pt)? else { return Err(err("expected Id")) };
                m.app(y.clone()).app(p.clone())
            }
        };
        if shared && (t.loose_bvars()==0 || reads==cache.binder_reads) {
            cache.types.insert(key,ty.clone());
        }
        Ok(ty)
    }
    pub(super) fn sort_of(&mut self, t: &E) -> Result<L> {
        let ty = self.type_of(t)?;
        self.as_sort(&ty)
    }
    pub(super) fn as_sort(&self, t: &E) -> Result<L> {
        match &*self.whnf(t)? {
            Sort(l) => Ok(l.clone()),
            _ => Err(err(format!("expected a type, got term of type {}",brief(self.module,t)))),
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
        // The creation spine is usually still in order. Only permutations
        // and weakenings need an inverse table.
        self.work.get_mut().charge(args.len())?;
        let mut vars = HashMap::new();
        if !args.iter().rev().enumerate().all(|(j,a)| matches!(**a,Var(x) if x as usize==j)) {
            for (j,arg) in args.iter().rev().enumerate() {
                let Var(x) = **arg else { return Ok(false) };
                if vars.insert(x,j as u32).is_some() { return Ok(false) }
            }
        }
        // Invert the pattern substitution. The result is closed once wrapped
        // in the formal telescope. Check occurs after instantiating solutions.
        let invert = |work: &mut Fuel, rhs: &E, scope: usize| {
            Walk::new(work).map(rhs,0,&mut |t,d| match &**t {
                Const(j,_) if *j == !(i as u32) => Err(k::Error::Mismatch),
                Var(j) if *j >= d => {
                    let x = j-d;
                    let index = if vars.is_empty() { x } else {
                        *vars.get(&x).ok_or(k::Error::Unbound(*j))?
                    };
                    if index as usize >= scope { return Err(k::Error::Unbound(*j)) }
                    Ok(Some(if index==x { t.clone() } else { Var(d+index).expr() }))
                }
                _ => Ok(None),
            }).map_err(|e| match e {
                k::Error::Mismatch => err("occurs check failed"),
                k::Error::Unbound(_) => err("variable escapes hole scope"),
                _ => e.into(),
            })
        };
        let body = invert(self.work.get_mut(),rhs,args.len())?;
        // The creation telescope has already been checked. Synthesize the
        // inverted body in its formal context, including any extra binders.
        let mut expected = meta.ty.clone();
        let generation = self.metas.trail.len();
        let formal = Context {
            types: meta.domains.clone(), names: vec![None;arity], ..Context::default()
        };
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
            invert(self.work.get_mut(),&checked,0)?;
        }
        self.metas.cache.get_mut().clear();
        self.metas.terms[i].slot.solution = Some(sol);
        self.metas.trail.push(Key::Term(i));
        Ok(true)
    }
    fn dependencies(&self, terms: &[&E]) -> Result<Vec<Key>> {
        fn collect(store: &MetaStore, walk: &mut Walk<'_,()>, e: &E, keys: &mut HashSet<Key>) -> k::Result<()> {
            walk.visit(e,0,|w| {
                if let Const(id, _) = **e && let Some(i) = store.meta(id) {
                    keys.insert(Key::Term(i));
                }
                e.map(&mut (w,keys), |(w,ks),t,_| {
                    collect(store,w,t,ks)?;
                    Ok(t.clone())
                }, |(w,ks),l| {
                    w.fuel.charge(l.offsets().len())?;
                    for &(p,_) in l.offsets() {
                        if let Some(i) = store.level_id(p) { ks.insert(Key::Level(i)); }
                    }
                    Ok(l.clone())
                })?;
                Ok(())
            })
        }
        let mut keys = HashSet::new();
        let mut fuel = self.work.borrow_mut();
        let mut walk = Walk::new(&mut fuel);
        for t in terms { collect(&self.metas,&mut walk,t,&mut keys)? }
        Ok(keys.into_iter().collect())
    }
    // Watch both flex heads and their arguments.
    fn postpone(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        let keys = self.dependencies(&[a,b])?;
        self.watch(a,b,span,keys);
        Ok(())
    }
    fn watch(&mut self, a: &E, b: &E, span: Span, keys: Vec<Key>) {
        self.enqueue(Goal::Equal(a.clone(), b.clone(), Box::new(self.ctx.clone())), span, keys);
    }
    // Search needs the original local instances even after leaving a binder.
    pub(super) fn defer_instance(&mut self, hole: &E, ty: &E, span: Span) -> Result<bool> {
        let (_, args) = ty.spine();
        if let Some(carrier) = args.first()
            && let Some((i,_)) = self.flex(&self.beta(carrier)?) {
            let goal = Goal::Instance {
                hole: hole.clone(), ty: ty.clone(), context: Box::new(self.ctx.clone()),
            };
            self.enqueue(goal, span, vec![Key::Term(i)]);
            return Ok(true)
        }
        Ok(false)
    }
    fn enqueue(&mut self, goal: Goal, span: Span, keys: Vec<Key>) {
        // A delayed conversion can unfold a definition after its block closes.
        for def in self.ctx.definitions.values() { def.used.set(true) }
        let id = self.metas.queue.len();
        for &key in &keys { self.metas.watchers(key).push(id); }
        self.metas.queue.push(Some(Constraint { keys, goal, span }));
    }
    pub(super) fn drain(&mut self) -> Result<()> {
        while self.metas.cursor < self.metas.trail.len() {
            let key = self.metas.trail[self.metas.cursor];
            self.metas.cursor += 1;
            for i in std::mem::take(self.metas.watchers(key)) {
                if let Some(Constraint { goal, span, .. }) = self.metas.queue[i].take() {
                    let saved = std::mem::take(&mut self.ctx);
                    let result = match goal {
                        Goal::Equal(a,b,context) => {
                            self.ctx = *context;
                            self.unify(&a,&b,span)
                        }
                        Goal::Instance { hole, ty, context } => {
                            self.ctx = *context;
                            self.solve_instance(&hole,&ty,span).map_err(|e| e.at(span))
                        }
                    };
                    self.ctx = saved;
                    result?;
                }
            }
        }
        Ok(())
    }
    pub(super) fn unify_level(&mut self, a: &L, b: &L, span: Span) -> Result<()> {
        let a = self.level_zonk(a)?;
        let b = self.level_zonk(b)?;
        if a == b { return Ok(()) }
        for (x,y) in [(&a,&b),(&b,&a)] {
            // If y strictly dominates both the floor and the only offset
            // of x, no valuation of p can make the two sides equal.
            if let [(p,n)] = x.offsets()
                && let Some(i) = self.metas.level_id(*p) {
                if let Some((_,k)) = y.offsets().iter().find(|(q,_)| q == p) {
                    if k > n && y.floor() > x.floor() { return Err(err("positive universe cycle").at(span)) }
                    continue
                }
                if *n != x.floor() { continue }
                let Some(floor) = y.floor().checked_sub(*n) else { continue };
                if y.offsets().iter().any(|(_,j)| j < n) { continue }
                let sol = if *n == 0 { y.clone() } else {
                    // Balanced merges avoid copying a growing prefix per offset.
                    fn lower(xs: &[(u16,u64)], n: u64, fuel: &mut Fuel) -> k::Result<L> {
                        fuel.charge(xs.len())?;
                        match xs {
                            [] => Ok(L::zero()),
                            [(p,k)] => L::param(*p).add(k-n),
                            _ => {
                                let (a,b) = xs.split_at(xs.len()/2);
                                Ok(lower(a,n,fuel)?.max(&lower(b,n,fuel)?))
                            }
                        }
                    }
                    L::constant(floor).max(&lower(y.offsets(),*n,self.work.get_mut())?)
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
    pub(super) fn enter(&self) -> Result<()> {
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
    // Compare each pair of allocations once. Both roots stay alive throughout.
    pub(super) fn same(&self, a: &E, b: &E) -> Result<bool> {
        let mut fuel = self.work.borrow_mut();
        let mut todo = vec![(a,b)];
        let mut seen = HashSet::new();
        while let Some((x,y)) = todo.pop() {
            fuel.tick()?;
            let pair = (std::ptr::from_ref(&**x),std::ptr::from_ref(&**y));
            if pair.0 == pair.1 || !seen.insert(pair) { continue }
            match (&**x,&**y) {
                (Nat,Nat) | (Zero,Zero) => {}
                (Var(i),Var(j)) if i==j => {}
                (NatLit(i),NatLit(j)) if i==j => {}
                (Const(i,us),Const(j,vs)) if i==j && us.len()==vs.len() => {
                    for (u,v) in us.iter().zip(vs) {
                        fuel.charge(1+u.offsets().len()+v.offsets().len())?;
                        if u!=v { return Ok(false) }
                    }
                }
                (Sort(u),Sort(v)) | (Unit(u),Unit(v)) | (Triv(u),Triv(v)) |
                (Empty(u),Empty(v)) | (SEmpty(u),SEmpty(v)) => {
                    fuel.charge(u.offsets().len()+v.offsets().len())?;
                    if u!=v { return Ok(false) }
                }
                (Fst(a),Fst(b)) | (Snd(a),Snd(b)) | (Succ(a),Succ(b)) |
                (Squash(a),Squash(b)) | (UnsquashEmpty(a),UnsquashEmpty(b)) => todo.push((a,b)),
                (Pi(a,b),Pi(c,d)) | (Sigma(a,b),Sigma(c,d)) | (Lam(a,b),Lam(c,d)) |
                (App(a,b),App(c,d)) | (Refl(a,b),Refl(c,d)) | (SRefl(a,b),SRefl(c,d)) |
                (MkSquash(a,b),MkSquash(c,d)) | (ElimEmpty(a,b),ElimEmpty(c,d)) |
                (ElimSEmpty(a,b),ElimSEmpty(c,d)) => todo.extend([(a,c),(b,d)]),
                (Pair(a,b,c),Pair(d,e,f)) | (Id(a,b,c),Id(d,e,f)) | (SEq(a,b,c),SEq(d,e,f)) |
                (J(a,b,c),J(d,e,f)) | (ElimSquash(a,b,c),ElimSquash(d,e,f)) =>
                    todo.extend([(a,d),(b,e),(c,f)]),
                (ElimNat(a,b,c,d),ElimNat(e,f,g,h)) => todo.extend([(a,e),(b,f),(c,g),(d,h)]),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
    fn compare(&mut self, a: &E, b: &E, span: Span) -> Result<()> {
        if self.same(a,b)? { return Ok(()) }
        let a = self.beta(a)?;
        let b = self.beta(b)?;
        if self.same(&a,&b)? { return Ok(()) }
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
                if result.is_ok() { return result }
                self.metas.rollback(mark);
                if result.as_ref().is_err_and(Error::is_resource_error)
                    || !self.module.env.decl(*i).is_ok_and(|g| matches!(g.kind, Kind::Def(_))) {
                    return result
                }
            }
            (Sort(l),Sort(r)) | (Unit(l),Unit(r)) | (Triv(l),Triv(r)) |
            (Empty(l),Empty(r)) | (SEmpty(l),SEmpty(r)) => return self.unify_level(l,r,span),
            (App(..),App(..)) => {
                let (h,xs) = a.spine();
                let (g,ys) = b.spine();
                if xs.len()==ys.len() && (self.same(h,g)? || matches!((&**h,&**g),(Const(i,_),Const(j,_)) if i==j)) {
                    let mark = self.metas.mark();
                    let attempt = self.unify(h,g,span).and_then(|_| {
                        for (x,y) in xs.iter().zip(ys) { self.unify(x,&y,span)? }
                        Ok(())
                    });
                    if attempt.is_ok() { return Ok(()) }
                    self.metas.retry(mark,attempt)?;
                }
            }
            (Succ(x),NatLit(n)) | (NatLit(n),Succ(x)) if *n>0 => {
                // Peel computed successors without nesting a comparison per
                // digit of the unary result. A stuck tail may still be a meta.
                let mut tail = x.clone();
                let mut remaining = n-1;
                while remaining > 0 {
                    self.work.borrow_mut().tick()?;
                    let t = self.whnf(&tail)?;
                    let Succ(pred) = &*t else { break };
                    tail = pred.clone();
                    remaining -= 1;
                }
                return self.unify(&tail,&NatLit(remaining).expr(),span)
            }
            (Zero,NatLit(0)) | (NatLit(0),Zero) => return Ok(()),
            (MkSquash(t,_),MkSquash(u,_)) => return self.unify(t,u,span),
            (ElimNat(..) | J(..) | ElimSquash(..), _) => {}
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
                    self.metas.retry(mark,result)?;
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
        let ctx = self.kernel_ctx(&[&a,&b],&self.ctx.types,true)?;
        // Close from the inside out. Substitution reaches occurrences under
        // binders (including later domains) and exposes earlier aliases.
        let close = |mut body: E| -> Result<E> {
            for (i,dom) in ctx.iter().enumerate().rev() {
                if self.ctx.definitions.contains_key(&i) {
                    body = self.sub(&body,dom)?;
                } else { body = Lam(dom.clone(),body).expr() }
            }
            Ok(body)
        };
        let left = close(a.clone())?;
        let right = close(b.clone())?;
        // Check the retained domains along with both zonked terms.
        let keys = self.dependencies(&[&left,&right])?;
        if !keys.is_empty() {
            self.watch(&a,&b,span,keys);
            return Ok(())
        }
        if self.kernel(|n| self.module.env.def_eq(self.rigid() as u16,&left,&right,n))? {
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
    fn whnf_with_open_levels_and_domains() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let u = el.fresh_level(AT)?;
        let ty = Unit(u.clone()).expr();
        el.ctx.push(None,ty.clone());
        let step = Lam(Nat.expr(),Lam(ty.clone(),var(0)).expr()).expr();
        for n in [Zero.expr(),Succ(Zero.expr()).expr(),NatLit(2).expr()] {
            let t = ElimNat(Lam(Nat.expr(),ty.clone()).expr(),var(0),step.clone(),n).expr();
            assert_eq!(el.whnf(&t)?,var(0));
        }
        el.unify(&var(0),&Triv(L::zero()).expr(),AT)?;
        assert_eq!(el.metas.levels[0].watchers,vec![0]);
        Ok(())
    }

    #[test]
    fn projection_of_open_corecursor() -> Result<()> {
        let module = elaborate(r#"
            coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
            fn repeat(A: Sort, x: A) -> Stream(A) {
                corec Stream x { head => |s: A| s, tail => |s: A| s }
            }
            fn observe(A: Sort, x: A) -> A { repeat(A,x).tail.head }
        "#)?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let m = el.fresh(AT,Nat.expr())?;
        let t = Const(module.lookup("observe").unwrap(),vec![]).expr().app(Nat.expr()).app(m.clone());
        assert_eq!(el.whnf(&t)?,m);
        Ok(())
    }

    fn tower(mut t: E, ctor: fn(E,E) -> k::Node) -> E {
        for _ in 0..40 { t = ctor(t.clone(),t).expr() }
        t
    }

    #[test]
    fn trailing_arguments_share_reduction_fuel() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let f = nat_fn();
        let step = Lam(Nat.expr(),Lam(f.clone(),var(0)).expr()).expr();
        let rec = ElimNat(Lam(Nat.expr(),f).expr(),var(0),step,NatLit(100).expr()).expr();
        let wide = rec.apps((0..10_000).map(|i| NatLit(i).expr()));
        *el.work.get_mut() = Fuel::new(15_000);
        assert_eq!(el.whnf(&wide).unwrap_err().kernel,Some(k::Error::Fuel));
        *el.work.get_mut() = Fuel::new(25_000);
        let result = el.whnf(&wide)?;
        let (head,args) = result.spine();
        assert_eq!(*head,var(0));
        assert_eq!(args.len(),10_000);
        assert_eq!((args.first(),args.last()),(Some(&NatLit(0).expr()),Some(&NatLit(9999).expr())));
        Ok(())
    }

    #[test]
    fn deeply_nested_scrutinees_are_bounded() {
        // Each step must inspect its IH before the outer match can resume.
        let src = r#"
            fn force(n: Nat) -> Nat {
                match n {
                    Zero => 0,
                    Succ(_, ih) => match ih { Zero => 0, Succ(k) => k }
                }
            }
            theorem deep: force(50000) == 0 = Refl();
        "#;
        assert_eq!(elaborate(src).unwrap_err().kernel,Some(k::Error::Depth));
    }

    #[test]
    fn flat_pi_synthesis_restores_depth() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let params = (0..50_000).map(|i| format!("x{i}: Nat")).collect::<Vec<_>>().join(", ");
        let src = format!("axiom Deep(): Id(Pi(|{params}| Nat), _, _);");
        assert_eq!(elaborate(&src).err().unwrap().kernel,Some(k::Error::Depth));

        let deep = bind(&vec![Nat.expr();50_000],Nat.expr(),false);
        el.depth.set(1);
        assert_eq!(el.type_of(&deep).unwrap_err().kernel,Some(k::Error::Depth));
        assert_eq!(el.depth.get(),1);
        assert_eq!(el.ctx.len(),0);
        assert_eq!(el.type_of(&Nat.expr())?,Sort(L::zero()).expr());
        assert_eq!(el.depth.get(),1);
        Ok(())
    }

    #[test]
    fn zonk_reuses_shared_application_prefixes() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let u = el.fresh_level(AT)?;
        el.unify_level(&u,&L::zero(),AT)?;
        *el.work.get_mut() = Fuel::new(50_000);
        let mut prefix = var(0);
        let arg = Unit(u).expr();
        let mut prefixes = vec![];
        for _ in 0..10_000 {
            prefix = prefix.app(arg.clone());
            prefixes.push(prefix.clone());
        }
        for p in prefixes.iter().rev() {
            let z = el.zonk(p)?;
            assert!(matches!(&*z,App(_,x) if **x==Unit(L::zero())));
        }
        Ok(())
    }

    #[test]
    fn zonk_reuses_solved_neutral_and_alias_prefixes() -> Result<()> {
        // Direct neutral, one-hop alias, and applied solved head (?m1 := App(?m2, x), ?m2 := f).
        for mode in 0..3 {
            let module = Module::default();
            let ast = s::Ast::default();
            let mut el = Elab::new(&module,&ast);
            let u = el.fresh_level(AT)?;
            el.unify_level(&u,&L::zero(),AT)?;
            let m = el.fresh(AT,Nat.expr())?;
            let head = match mode {
                0 => var(0),
                1 => {
                    let m2 = el.fresh(AT,Nat.expr())?;
                    el.metas.terms[1].slot.solution = Some(var(0));
                    m2
                }
                _ => {
                    let m2 = el.fresh(AT,Nat.expr())?;
                    el.metas.terms[1].slot.solution = Some(var(0));
                    m2.app(NatLit(7).expr())
                }
            };
            el.metas.terms[0].slot.solution = Some(head);
            el.metas.cache.borrow_mut().clear();
            *el.work.get_mut() = Fuel::new(100_000);
            let mut prefix = m;
            let arg = Unit(u).expr();
            let mut prefixes = vec![];
            for _ in 0..10_000 {
                prefix = prefix.app(arg.clone());
                prefixes.push(prefix.clone());
            }
            for p in prefixes.iter().rev() {
                let z = el.zonk(p)?;
                assert!(matches!(&*z,App(_,x) if **x==Unit(L::zero())));
            }
        }
        // Indirect lambda saturation (?m1 := App(?m2, x), ?m2 := λx y. var(0)).
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let u = el.fresh_level(AT)?;
        el.unify_level(&u,&L::zero(),AT)?;
        let m1 = el.fresh(AT,Nat.expr())?;
        let m2 = el.fresh(AT,Pi(Nat.expr(),nat_fn()).expr())?;
        el.metas.terms[1].slot.solution = Some(Lam(Nat.expr(),Lam(Nat.expr(),var(2)).expr()).expr());
        el.metas.terms[0].slot.solution = Some(m2.app(NatLit(7).expr()));
        el.metas.cache.borrow_mut().clear();
        *el.work.get_mut() = Fuel::new(100_000);
        let mut prefix = m1;
        let arg = Unit(u).expr();
        let mut prefixes = vec![];
        for _ in 0..10_000 {
            prefix = prefix.app(arg.clone());
            prefixes.push(prefix.clone());
        }
        for (idx, p) in prefixes.iter().enumerate().rev() {
            let z = el.zonk(p)?;
            if idx == 0 {
                assert_eq!(z,var(0));
            } else {
                assert!(matches!(&*z,App(_,x) if **x==Unit(L::zero())));
            }
        }
        // Indirect lambda saturation argument ordering:
        // (?m1 := App(?m2, 7), ?m2 := λx y. x  vs  λx y. y).
        for pick_first in [true, false] {
            let module = Module::default();
            let ast = s::Ast::default();
            let mut el = Elab::new(&module,&ast);
            let m1 = el.fresh(AT,nat_fn())?;
            let m2 = el.fresh(AT,Pi(Nat.expr(),nat_fn()).expr())?;
            let body = if pick_first { var(1) } else { var(0) };
            el.metas.terms[1].slot.solution = Some(Lam(Nat.expr(),Lam(Nat.expr(),body).expr()).expr());
            el.metas.terms[0].slot.solution = Some(m2.app(NatLit(7).expr()));
            let want = if pick_first { NatLit(7).expr() } else { NatLit(8).expr() };
            assert_eq!(el.metas.walk(&m1.app(NatLit(8).expr()),&mut el.work.borrow_mut())?,want);
        }
        // Bare alias followed by a lambda must never poison intermediate alias caches.
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let a = el.fresh(AT,nat_fn())?;
        let b = el.fresh(AT,nat_fn())?;
        let c = el.fresh(AT,nat_fn())?;
        el.metas.terms[0].slot.solution = Some(b.clone());
        el.metas.terms[1].slot.solution = Some(c.clone());
        el.metas.terms[2].slot.solution = Some(Lam(Nat.expr(),var(0)).expr());
        assert_eq!(el.metas.walk(&a.app(NatLit(7).expr()),&mut el.work.borrow_mut())?,NatLit(7).expr());
        assert_eq!(el.metas.walk(&a.app(NatLit(8).expr()),&mut el.work.borrow_mut())?,NatLit(8).expr());
        assert!(!el.metas.ordinary_cached(&b));
        assert!(!el.metas.ordinary_cached(&c));
        // Bare alias chain memoization beyond MAX_DEPTH (?m0 := ?m1 := ... := ?mN := var(0)).
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let n = 200;
        let metas: Vec<_> = (0..n).map(|_| el.fresh(AT,Nat.expr())).collect::<Result<_>>()?;
        for i in 0..n-1 {
            el.metas.terms[i].slot.solution = Some(metas[i+1].clone());
        }
        el.metas.terms[n-1].slot.solution = Some(var(0));
        *el.work.get_mut() = Fuel::new(1_000);
        assert_eq!(el.metas.walk(&metas[0],&mut el.work.borrow_mut())?,var(0));
        for m in &metas {
            assert!(el.metas.ordinary_cached(m));
            assert_eq!(el.metas.walk(m,&mut el.work.borrow_mut())?,var(0));
        }
        // Repeated identity-meta applications to increasingly long neutral prefixes.
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let idm = el.fresh(AT,nat_fn())?;
        el.unify(&idm,&Lam(Nat.expr(),var(0)).expr(),AT)?;
        let mut prefix = var(0);
        let mut apps = vec![];
        for _ in 0..500 {
            prefix = prefix.app(NatLit(1).expr());
            apps.push(idm.app(prefix.clone()));
        }
        *el.work.get_mut() = Fuel::new(20_000);
        for a in apps.iter().rev() {
            let z = el.zonk(a)?;
            assert!(matches!(&*z,App(_,x) if **x==NatLit(1)));
        }
        Ok(())
    }

    #[test]
    fn zonk_preserves_solved_lambda_saturation_and_caches_past_it() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let m = el.fresh(AT,Pi(Nat.expr(),nat_fn()).expr())?;
        let sol = Lam(Nat.expr(),Lam(Nat.expr(),var(1)).expr()).expr();
        el.unify(&m,&sol,AT)?;
        let a = NatLit(1).expr();
        let b = NatLit(2).expr();
        let c = NatLit(3).expr();
        let p1 = m.app(a.clone());
        let p2 = p1.app(b.clone());
        let p3 = p2.app(c.clone());
        // Partial application stays non-ordinary so p2 can still feed the second lambda.
        assert_eq!(el.zonk(&p1)?,Lam(Nat.expr(),a.clone()).expr());
        assert!(!el.metas.ordinary_cached(&p1));
        assert_eq!(el.zonk(&p2)?,a.clone());
        assert!(el.metas.ordinary_cached(&p2));
        assert_eq!(el.zonk(&p3)?,a.app(c.clone()));
        assert!(el.metas.ordinary_cached(&p3));
        // Deferred nested solved meta: assign m2 := λx. m3 BEFORE solving m3 := λy. y.
        let m2 = el.fresh(AT,Pi(Nat.expr(),nat_fn()).expr())?;
        let m3 = el.fresh(AT,nat_fn())?;
        let m2_i = el.metas.meta(match *m2 { Const(id,_) => id, _ => unreachable!() }).unwrap();
        let m3_i = el.metas.meta(match *m3 { Const(id,_) => id, _ => unreachable!() }).unwrap();
        el.metas.terms[m2_i].slot.solution = Some(Lam(Nat.expr(),m3.clone()).expr());
        el.metas.terms[m3_i].slot.solution = Some(Lam(Nat.expr(),var(0)).expr());
        el.metas.cache.borrow_mut().clear();
        let q1 = m2.app(a.clone());
        let q2 = q1.app(b.clone());
        let q3 = q2.app(c.clone());
        assert_eq!(el.zonk(&q1)?,Lam(Nat.expr(),var(0)).expr());
        assert!(!el.metas.ordinary_cached(&q1));
        assert_eq!(el.zonk(&q2)?,b);
        assert!(el.metas.ordinary_cached(&q2));
        assert_eq!(el.zonk(&q3)?,NatLit(2).expr().app(c));
        assert!(el.metas.ordinary_cached(&q3));
        Ok(())
    }

    #[test]
    fn brief_clamps_constant_names() {
        let mut module = Module::default();
        let name = format!("{}éabc","a".repeat(60));
        module.names.insert(name,Global { id: 0, params: Arc::from([]) });
        assert_eq!(brief(&module,&Const(0,vec![]).expr()),format!("{}…","a".repeat(60)));
    }

    #[test]
    fn independent_shared_dags_compare_and_zonk() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        *el.work.get_mut() = Fuel::new(1000);
        let a = tower(Nat.expr(),Pi);
        let b = tower(Nat.expr(),Pi);
        el.unify(&a,&b,AT)?;
        let u = el.fresh_level(AT)?;
        el.unify_level(&u,&L::zero(),AT)?;
        el.zonk(&a)?;
        el.zonk(&b)?;
        Ok(())
    }

    #[test]
    fn open_tower_and_distinct_sibling_contexts() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let sort = Sort(L::zero()).expr();
        for _ in 0..41 { el.ctx.push(None,sort.clone()); }
        for ctor in [Pi,Sigma] {
            assert_eq!(el.type_of(&tower(var(40),ctor))?,sort);
        }
        // The same open Pi is a type under A : Sort, invalid under n : Nat.
        let shared = Pi(var(0),Nat.expr()).expr();
        let good = Pi(sort,shared.clone()).expr();
        // Pad the domain branch so both visits occur two binders down.
        let bad = Pi(Nat.expr(),Pi(Nat.expr(),shared).expr()).expr();
        assert!(el.type_of(&Pi(bad,good).expr()).is_err());
        Ok(())
    }

    #[test]
    fn shared_diagnostics_are_bounded() {
        let module = Module::default();
        let ast = s::Ast::default();
        let el = Elab::new(&module,&ast);
        let t = tower(Nat.expr(),Sigma);
        for e in [el.pi(&t).unwrap_err(),el.as_sort(&t).unwrap_err()] {
            assert!(e.message.len()<120 && e.message.ends_with('…'));
        }
    }

    #[test]
    fn distinct_class_heads_stop_at_depth() -> Result<()> {
        let mut src = String::from("axiom C0(): Sort;");
        for i in 1..=2*MAX_DEPTH {
            src.push_str(&format!("axiom C{i}(): Sort; inst axiom step{i}(inst x: C{i}): C{};",i-1));
        }
        let module = elaborate(&src)?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let goal = Const(module.lookup("C0").unwrap(),vec![]).expr();
        let hole = el.fresh(AT,goal.clone())?;
        let e = el.solve_instance(&hole,&goal,AT).unwrap_err();
        assert_eq!(e.kernel,Some(k::Error::Depth));
        assert_eq!(el.depth.get(),0);
        assert!(el.searching.is_empty());
        Ok(())
    }

    #[test]
    fn motive_uses_rightmost_duplicate() -> Result<()> {
        let mut fuel = Fuel::new(100);
        let body = nominal::motive(&mut fuel,&[],&[var(2),var(2),var(0)],&var(2))?;
        assert_eq!(body,var(1));
        Ok(())
    }

    #[test]
    fn preferred_local_exhausts_fuel() -> Result<()> {
        let module = elaborate("axiom D(): Sort; axiom Other(): Sort;")?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let goal = Const(module.lookup("D").unwrap(),vec![]).expr();
        el.ctx.push(None,goal.clone());
        el.ctx.push(None,Const(module.lookup("Other").unwrap(),vec![]).expr());
        el.ctx.instances = vec![0,1];
        let hole = el.fresh(AT,goal.clone())?;
        // Conversion of Other needs a kernel allowance. The older exact
        // match would still fit in the remaining declaration budget.
        *el.work.get_mut() = Fuel::new(100);
        let e = el.solve_instance(&hole,&goal,AT).unwrap_err();
        assert_eq!(e.kernel,Some(k::Error::Fuel));
        assert!(el.metas.trail.is_empty());
        el.ctx.instances.pop();
        el.solve_instance(&hole,&goal,AT)
    }

    #[test]
    fn preferred_global_hits_depth() -> Result<()> {
        let module = elaborate(r#"
            axiom D(): Sort;
            fn alias() -> Sort { D }
            axiom C(A: Sort): Sort;
            inst axiom old(): C(D);
            inst axiom new(): C(alias);
        "#)?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let goal = Const(module.lookup("C").unwrap(),vec![]).expr()
            .app(Const(module.lookup("D").unwrap(),vec![]).expr());
        let hole = el.fresh(AT,goal.clone())?;
        el.depth.set(MAX_DEPTH-2);
        let e = el.solve_instance(&hole,&goal,AT).unwrap_err();
        assert_eq!(e.kernel,Some(k::Error::Depth));
        assert!(el.metas.trail.is_empty());
        Ok(())
    }

    #[test]
    fn transparent_fallback_cannot_hide_overflow() -> Result<()> {
        let module = elaborate("fn ignore.[u,v]() -> Nat { 0 }")?;
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let id = module.lookup("ignore").unwrap();
        let u = el.fresh_level(AT)?;
        let a = Const(id,vec![u.clone(),u.add(u64::MAX)?]).expr();
        let b = Const(id,vec![L::constant(1),L::zero()]).expr();
        assert_eq!(el.unify(&a,&b,AT).unwrap_err().kernel,Some(k::Error::Overflow));
        assert_eq!(el.level_zonk(&u)?,u);
        Ok(())
    }

    #[test]
    fn shared_beta_types_stay_bounded() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let sort = Sort(L::zero()).expr();
        let dup = Lam(sort.clone(),Pi(var(0),var(1)).expr()).expr();
        let m = el.fresh(AT,sort.clone())?;
        let mut t = m.clone();
        *el.work.get_mut() = Fuel::new(5000);
        for _ in 0..40 { t = el.beta(&dup.app(t))? }
        let mut walk = Walk::new(el.work.get_mut());
        assert_eq!(instance::size(&t,&mut walk)?, usize::try_from((1u64<<41)-1).unwrap_or(usize::MAX));
        assert_eq!(walk.memo.len(),41);
        el.postpone(&t,&m,AT)?;
        assert_eq!(el.metas.terms[0].slot.watchers,vec![0]);
        let other = el.fresh(AT,sort)?;
        el.unify(&other,&t,AT)?;
        let mut open = var(32);
        for _ in 0..32 { open = Pi(open.clone(),open).expr() }
        let mut used = [false;33];
        el.mark_locals(&open,&mut used)?;
        assert!(used.iter().all(|&x| x));
        nominal::motive(el.work.get_mut(),&[Nat.expr()],&[var(0)],&open)?;
        Ok(())
    }

    #[test]
    fn deep_walks_stop_and_restore_depth() -> Result<()> {
        let mut t = var(0);
        for _ in 0..256 { t = Succ(t).expr() }
        let mut fuel = Fuel::new(1000);
        let mut walk = Walk::new(&mut fuel);
        assert_eq!(walk.map(&t,0,&mut |_,_| Ok(None)),Err(k::Error::Depth));
        assert_eq!(walk.map(&Zero.expr(),0,&mut |_,_| Ok(None))?,Zero.expr());
        Ok(())
    }

    #[test]
    fn ground_conversion_waits_for_metas() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let m = el.fresh(AT,Nat.expr())?;
        let step = Lam(Nat.expr(),Lam(Nat.expr(),var(0)).expr()).expr();
        let t = ElimNat(Lam(Nat.expr(),Nat.expr()).expr(),Zero.expr(),step,m.clone()).expr();
        el.unify(&t,&Zero.expr(),AT)?;
        assert_eq!(el.metas.terms[0].slot.watchers,vec![0]);
        el.unify(&m,&Zero.expr(),AT)?;
        el.finish()
    }

    #[test]
    fn universe_self_offsets() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let u = el.fresh_level(AT)?;
        let v = el.fresh_level(AT)?;
        for impossible in [u.succ()?,u.succ()?.max(&v)] {
            assert!(el.unify_level(&impossible,&u,AT).unwrap_err().message.contains("cycle"));
        }
        let mixed = u.max(&L::constant(1));
        for bigger in [u.add(2)?,mixed.succ()?] {
            assert!(el.unify_level(&mixed,&bigger,AT).unwrap_err().message.contains("cycle"));
        }
        assert!(el.metas.queue.is_empty());
        el.unify_level(&u,&u.max(&L::constant(1)),AT)?;
        assert_eq!(el.metas.queue.len(),1);
        el.unify_level(&u,&L::constant(2),AT)?;
        el.unify_level(&v,&L::zero(),AT)?;
        el.finish()
    }

    #[test]
    fn universe_zonking_charges_expansion_and_caches_chains() -> Result<()> {
        let module = Module::default();
        let ast = s::Ast::default();
        let mut el = Elab::new(&module,&ast);
        let levels = (0..64).map(|_| el.fresh_level(AT)).collect::<Result<Vec<_>>>()?;
        for pair in levels[..16].windows(2) { el.unify_level(&pair[0],&pair[1],AT)? }
        assert_eq!(el.level_zonk(&levels[0])?,levels[15]);
        *el.work.get_mut() = Fuel::new(5);
        assert_eq!(el.level_zonk(&levels[0])?,levels[15]);
        *el.work.get_mut() = Fuel::new(5000);
        let wide = levels[16..].iter().fold(L::zero(),|a,b| a.max(b));
        el.unify_level(&levels[15].succ()?,&wide.succ()?,AT)?;
        assert_eq!(el.level_zonk(&levels[15])?,wide);
        *el.work.get_mut() = Fuel::new(10);
        assert_eq!(el.level_zonk(&levels[15]).unwrap_err().kernel,Some(k::Error::Fuel));
        Ok(())
    }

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
        let prefix = m.app(Zero.expr());
        el.zonk(&prefix)?;
        assert_eq!(el.zonk(&prefix.app(NatLit(4).expr()))?, NatLit(4).expr());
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
        *el.work.get_mut() = Fuel::new(4); // argument, delta, beta, substitution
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
