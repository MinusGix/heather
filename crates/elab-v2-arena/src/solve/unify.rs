use crate::{Module, Result, ensure};
use super::*;

impl Arena {
    /// Whether a hole belongs to a finished statement.
    pub(crate) fn finished_name(&self, m: MetaId) -> bool { (m.0 as usize) < self.stated }
    /// Fill a hole again, with an equal value. `x` is the hole on its variables.
    pub(crate) fn rename(&mut self, module: &Module, m: MetaId, old: ExprId, x: ExprId, value: ExprId) -> Result<()> {
        self.slots[m.0 as usize].solution = None;
        let solved = self.trail.len();
        let done = self.assign(module, x, value);
        // It was in the trail before.
        self.trail.truncate(solved);
        if matches!(done, Ok(true)) { self.normal.undone(); self.renamed.push((m, old)); return Ok(()) }
        self.slots[m.0 as usize].solution = Some(old);
        done.map(|_| ())
    }
    /// An unknown made under more binders than `vars` may not depend on the
    /// extra ones if it is to equal something from outside them. Replace each
    /// such unknown in `x` by one that sees less. Tells whether any was.
    pub(crate) fn prune(&mut self, module: &Module, vars: &Inverse, x: ExprId) -> Result<bool> {
        let mut todo = vec![x];
        let mut changed = false;
        while let Some(x) = todo.pop() {
            self.tick(0)?;
            let (mut head, mut args) = (x, vec![]);
            while let App(f, a) = self.get(head) { args.push(a); head = f; }
            if let Meta(m) = self.get(head) && self.slots[m.0 as usize].solution.is_none() {
                args.reverse();
                let keep: Option<Vec<bool>> = args.iter().map(|&a| match self.get(a) {
                    Var(i) => Some(vars.lookup(i).is_some()),
                    _ => None,
                }).collect();
                if let Some(keep) = keep && keep.contains(&false) { changed |= self.restrict(module, m, &keep)?; }
            } else {
                todo.append(&mut args);
            }
        }
        Ok(changed)
    }

    // Solve `m` by a new unknown applied to the arguments in `keep` only.
    pub(crate) fn restrict(&mut self, module: &Module, m: MetaId, keep: &[bool]) -> Result<bool> {
        let mut domains = Vec::with_capacity(keep.len());
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in keep {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else { return Err("meta arity".into()) };
            domains.push(a);
            ty = b;
        }
        for (k, &a) in domains.iter().enumerate().rev() {
            if keep[k] { ty = self.put(Pi(a, ty))?; continue }
            // The rest of the type must not mention the dropped argument.
            let mut others = Inverse::default();
            for i in 1..=k as u32 { others.push(i); }
            ty = self.zonk(ty)?;
            ty = match self.rewrite(ty, 0, Op::Invert(&others)) {
                Err(e) if e.message == "scope escape" => return Ok(false),
                ty => ty?,
            };
        }
        let new = MetaId(self.slots.len().try_into().map_err(|_| "meta overflow")?);
        let Slot { site, scope, asked, .. } = self.slots[m.0 as usize];
        let scope = keep.iter().take(scope).filter(|k| **k).count();
        self.slots.push(Slot { site, scope, ty, solution: None, watch: None, asked });
        let mut body = self.put(Meta(new))?;
        for (k, _) in keep.iter().enumerate().filter(|(_, keep)| **keep) {
            let v = self.put(Var((keep.len() - 1 - k) as u32))?;
            body = self.put(App(body, v))?;
        }
        for &a in domains.iter().rev() { body = self.put(Lam(a, body))?; }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }

    /// A record equals one that is written out if their fields are equal.
    pub(crate) fn record_parts(&mut self, module: &Module, a: ExprId, b: ExprId) -> Result<Option<Vec<(ExprId, ExprId)>>> {
        let written = |s: &Self, x| match s.head_args(x) {
            (Global(ctor, ls), args) => ctor.checked_sub(1).filter(|f| module.families.get(f).is_some_and(|r| r.eta && !r.class
                && r.constructor().is_ok_and(|c| c == ctor) && args.len() == r.params.len() + r.projections.len())).map(|f| (f, ls, args)),
            _ => None,
        };
        let (family, ls, args, other, swapped) = match (written(self, a), written(self, b)) {
            (Some((f, ls, args)), None) => (f, ls, args, b, false),
            (None, Some((f, ls, args))) => (f, ls, args, a, true),
            _ => return Ok(None),
        };
        let params = module.families[&family].params.len();
        let mut parts = vec![];
        for (i, &x) in args[params..].iter().enumerate() {
            let field = self.put(Global(family + 2 + i as u32, ls))?;
            let field = self.apply(field, &args[..params])?;
            let y = self.put(App(field, other))?;
            parts.push(if swapped { (y, x) } else { (x, y) });
        }
        Ok(Some(parts))
    }

    /// The projection at the head of `x`.
    pub(crate) fn observed(&self, module: &Module, x: ExprId) -> Option<u32> {
        let Global(id, _) = self.head_of(x) else { return None };
        module.observations.contains_key(&id).then_some(id)
    }

    /// The hole whose field `x` is, and how many arguments it has there.
    pub(crate) fn unknown_record(&mut self, module: &Module, mut x: ExprId, d: usize) -> Result<Option<(MetaId, usize)>> {
        while let (Global(id, _), args) = self.head_args(x)
            && let Some(f) = module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
            && f.eta && !f.class && let Some(&of) = args.get(f.params.len())
        {
            x = self.whnf(module, of, d)?;
            if let Some(m) = self.flex(x) { return Ok(Some((m, self.head_args(x).1.len()))) }
        }
        Ok(None)
    }

    /// Solve `m` by a record of new holes, once it has `n` arguments.
    pub(crate) fn expand(&mut self, module: &Module, m: MetaId, n: usize) -> Result<bool> {
        let mut ctx = Vec::with_capacity(n);
        let mut ty = self.slots[m.0 as usize].ty;
        for _ in 0..n {
            let t = self.whnf(module, ty, 0)?;
            let Pi(a, b) = self.get(t) else { return Err("meta arity".into()) };
            ctx.push((None, a));
            ty = b;
        }
        let ty = self.whnf(module, ty, 0)?;
        let (Global(id, ls), params) = self.head_args(ty) else { return Ok(false) };
        let Some(ctor) = module.families.get(&id).and_then(|f| f.constructor().ok()) else { return Ok(false) };
        let mut rest = self.fields(module, ctor, ls, &params)?;
        let mut body = self.put(Global(ctor, ls))?;
        body = self.apply(body, &params)?;
        while let Pi(a, b) = self.get(rest) {
            let x = self.fresh(&ctx, a)?;
            body = self.put(App(body, x))?;
            rest = self.sub(b, x)?;
        }
        for &(_, a) in ctx.iter().rev() { body = self.put(Lam(a, body))?; }
        self.slots[m.0 as usize].solution = Some(body);
        self.trail.push(m);
        self.normal.more();
        Ok(true)
    }

    /// Solve `?f(x.fst, x.snd) == t`, where `x` is a local variable, as
    /// `?f(a, b) == t[x := (a, b)]`. Tells whether it did.
    pub(crate) fn split_local(&mut self, module: &Module, hole: ExprId, t: ExprId, d: usize) -> Result<bool> {
        let n = self.scope.len() as u32;
        let (m, args) = self.head_args(hole);
        let Some(i) = args.iter().find_map(|&a| self.observed_local(module, a)).filter(|&i| i < n) else { return Ok(false) };
        let ty = self.shift(self.scope[(n - 1 - i) as usize], i + 1)?;
        let ty = self.whnf(module, ty, d)?;
        let (Global(id, ls), params) = self.head_args(ty) else { return Ok(false) };
        let Some(ctor) = module.families.get(&id).and_then(|f| f.constructor().ok()) else { return Ok(false) };
        let mark = self.mark();
        let made = self.put(Global(ctor, ls))?;
        let made = self.apply(made, &params)?;
        let rest = self.fields(module, ctor, ls, &params)?;
        let result = self.compare_split(module, (m, args), t, i, (made, rest), d);
        self.scope.truncate(n as usize);
        match result {
            Ok(()) => Ok(true),
            Err(e) if ["non-pattern", "scope escape"].contains(&&*e.message) => { self.rollback(mark); Ok(false) }
            Err(e) => Err(e),
        }
    }
    /// Compare `?f(args)` with `t` where the variable `i` is the record `made`,
    /// with new variables for its fields. They stay in scope afterwards.
    pub(crate) fn compare_split(
        &mut self, module: &Module, (m, args): (Node, Vec<ExprId>), t: ExprId, i: u32, (made, mut rest): (ExprId, ExprId), d: usize,
    ) -> Result<()> {
        let n = self.scope.len() as u32;
        while let Pi(a, b) = self.get(rest) { self.scope.push(a); rest = b; }
        let k = self.scope.len() as u32 - n;
        let mut whole = self.shift(made, k)?;
        for j in (0..k).rev() { let x = self.put(Var(j))?; whole = self.put(App(whole, x))?; }
        let mut values = vec![];
        // A search for an instance has more variables than `scope`: those that the
        // class is about.
        let all = args.iter().map(|&a| self.loose(a)).fold(n.max(self.loose(t)), u32::max);
        for j in (0..all).rev() { values.push(if j == i { whole } else { self.put(Var(j + k))? }); }
        let mut hole = self.put(m)?;
        for a in args {
            let a = self.instantiate_domain(a, &values)?;
            let a = self.projected(module, a)?;
            hole = self.put(App(hole, a))?;
        }
        let t = self.instantiate_domain(t, &values)?;
        // `(a, b).fst + k` still mentions `b`, and then `?f(a)` can't be it.
        let t = self.projected_inside(module, t, &mut HashMap::default(), d)?;
        self.compare(module, hole, t, d + 1, false)
    }
    /// [Self::projected] everywhere in a term.
    pub(crate) fn projected_inside(&mut self, module: &Module, x: ExprId, memo: &mut HashMap<ExprId, ExprId>, d: usize) -> Result<ExprId> {
        self.tick(d)?;
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        let node = self.get(x);
        let new = node.map(|y, _| self.projected_inside(module, y, memo, d + 1))?;
        let y = if new == node { x } else { self.put(new)? };
        let y = if matches!(new, App(..)) { self.projected(module, y)? } else { y };
        memo.insert(x, y);
        Ok(y)
    }
    /// The variable that `x` is a field of, or a field of a field.
    pub(crate) fn observed_local(&self, module: &Module, mut x: ExprId) -> Option<u32> {
        let mut inside = false;
        while let (Global(id, _), args) = self.head_args(x)
            && let Some(f) = module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
            && f.eta && !f.class && args.len() == f.params.len() + 1
        {
            x = args[f.params.len()];
            inside = true;
        }
        if let Var(i) = self.get(x) && inside { Some(i) } else { None }
    }
    /// Take fields of written-out records.
    pub(crate) fn projected(&mut self, module: &Module, x: ExprId) -> Result<ExprId> {
        let (head, args) = self.head_args(x);
        let Global(id, _) = head else { return Ok(x) };
        let Some(&(family, _)) = module.observations.get(&id) else { return Ok(x) };
        let Some(f) = module.families.get(&family) else { return Ok(x) };
        if !f.eta || args.len() != f.params.len() + 1 { return Ok(x) }
        let of = self.projected(module, args[f.params.len()])?;
        if let (Global(ctor, _), parts) = self.head_args(of) && f.constructor().is_ok_and(|c| c == ctor) {
            return parts.get(f.params.len() + (id - family - 2) as usize).copied().ok_or_else(|| "missing field".into());
        }
        let mut args = args;
        *args.last_mut().unwrap() = of;
        let head = self.put(head)?;
        self.apply(head, &args)
    }

    pub(crate) fn occurs(&mut self, m: MetaId, x: ExprId) -> Result<()> {
        if matches!(
            self.get(x),
            Nat | Sort(_) | Var(_) | Global(..) | Lit(_) | Big(_) | Zero
        ) {
            return Ok(());
        }
        let start = self.stack.len();
        self.stack.push(x);
        let result = self.check_occurs(m, start);
        self.stack.truncate(start);
        result
    }
    pub(crate) fn check_occurs(&mut self, m: MetaId, start: usize) -> Result<()> {
        let mut seen = std::mem::take(&mut self.seen);
        seen.start();
        let res = (|| -> Result<()> {
            while self.stack.len() > start {
                let e = self.stack.pop().unwrap();
                if !self.about[e.index()].holes || !seen.insert(e) { continue }
                self.tick(0)?;
                if let Meta(id) = self.get(e) {
                    ensure(id != m, "occurs check")?;
                    self.stack.extend(self.slots[id.0 as usize].solution);
                } else {
                    self.stack.extend(self.get(e).children());
                }
            }
            Ok(())
        })();
        self.seen = seen;
        res
    }
    pub(crate) fn same(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        if a == b { return Ok(true); }
        let mut todo = vec![(a, b)];
        let mut seen = HashSet::default();
        while let Some((x, y)) = todo.pop() {
            if x == y || !seen.insert((x, y)) { continue; }
            self.tick(0)?;
            let (x, y) = (self.get(x), self.get(y));
            if x == y {
                continue;
            }
            if std::mem::discriminant(&x) != std::mem::discriminant(&y)
                || x.children().next().is_none()
            {
                return Ok(false);
            }
            todo.extend(x.children().zip(y.children()));
        }
        Ok(true)
    }
    /// `x`, or `y` if `x` is large and `y` has fewer distinct parts.
    pub(crate) fn shorter(&mut self, x: ExprId, y: ExprId) -> Result<ExprId> {
        if self.parts(x, 256)?.is_some() { return Ok(x); }
        let Some(n) = self.parts(y, 4096)? else { return Ok(x) };
        Ok(if self.parts(x, n)?.is_some() { x } else { y })
    }
    /// How many distinct parts a term has, if at most `limit`.
    pub(crate) fn parts(&mut self, x: ExprId, limit: usize) -> Result<Option<usize>> {
        let (mut todo, mut seen) = (vec![x], HashSet::default());
        while let Some(e) = todo.pop() {
            self.tick(0)?;
            let e = self.solved(e);
            if !seen.insert(e) { continue; }
            if seen.len() > limit { return Ok(None); }
            todo.extend(self.get(e).children());
        }
        Ok(Some(seen.len()))
    }
    /// Whether two terms are written the same, seeing through solved
    /// metavariables. Those give one term several IDs, and so do universes,
    /// which each use of a name finds by itself. Unfolding both can cost
    /// millions of steps. Gives up on very large terms.
    pub(crate) fn alike(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        const VISITS: usize = 4096;
        if self.get(a) == self.get(b) { return Ok(true); }
        let mut todo = vec![(a, b)];
        let mut lists = vec![];
        let mut seen = HashSet::default();
        while let Some((x, y)) = todo.pop() {
            // A solved hole is a function of its whole context, whose types
            // can be much larger than what the hole stands for.
            let (x, y) = (self.filled_head(x)?, self.filled_head(y)?);
            let (l, r) = (self.get(x), self.get(y));
            if l == r || !seen.insert((x, y)) { continue; }
            self.tick(0)?;
            if seen.len() > VISITS || std::mem::discriminant(&l) != std::mem::discriminant(&r) { return Ok(false) }
            let levels = match (l, r) {
                (Global(i, a), Global(j, b)) | (Rec(i, a), Rec(j, b)) if i == j => { if !lists.contains(&(a, b)) { lists.push((a, b)); } Ok(()) }
                _ if l.level().is_some() => self.levels.agree_one(l.level().unwrap(), r.level().unwrap()),
                _ if l.children().len() == 0 => return Ok(false),
                _ => Ok(()),
            };
            match levels {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => return Ok(false),
            }
            // Any two proofs in bars are the same. A hole in one still has to be filled.
            if let (MkSquash(p, x), MkSquash(q, y)) = (l, r) && self.unsolved(x)? + self.unsolved(y)? == 0 { todo.push((p, q)); continue }
            // The last child is usually what differs, so look there first.
            todo.extend(l.children().zip(r.children()));
        }
        // Few terms differ in their universes alone, so this comes last.
        for (a, b) in lists {
            match self.levels.agree(a, b) {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => return Ok(false),
            }
        }
        Ok(true)
    }
    /// The words of a number of 2^64 or more, from the lowest.
    pub(crate) fn big_number(&self, i: u32) -> &[u64] { &self.big[i as usize] }
    pub(crate) fn filled_head(&mut self, x: ExprId) -> Result<ExprId> {
        let x = self.solved(x);
        let mut head = x;
        while let App(f, _) = self.get(head) { head = f; }
        if head != x && self.solved(head) != head { self.beta(x) } else { Ok(x) }
    }
    pub fn solved(&self, mut x: ExprId) -> ExprId {
        while let Meta(m) = self.get(x) && let Some(y) = self.slots[m.0 as usize].solution { x = y; }
        x
    }
    /// Drop the last arguments that a call of a hole has in common with the
    /// other side, so that the hole is `f` and not `|x| f(x)`.
    pub(crate) fn without_last(&mut self, mut x: ExprId, mut y: ExprId) -> Result<(ExprId, ExprId)> {
        let Some(m) = self.flex(x).or(self.flex(y)) else { return Ok((x, y)) };
        let own = self.hole_scope(m);
        while let (App(f, a), App(g, b)) = (self.get(x), self.get(y))
            && self.head_args(if self.flex(x) == Some(m) { x } else { y }).1.len() > own && self.alike(a, b)?
        {
            (x, y) = (f, g);
        }
        Ok((x, y))
    }
    /// Whether a term is a hole or a call of one.
    pub(crate) fn is_flex(&self, x: ExprId) -> bool { self.flex(x).is_some() }
    pub(crate) fn flex(&self, mut e: ExprId) -> Option<MetaId> {
        while let App(f, _) = self.get(e) {
            e = f
        }
        if let Meta(m) = self.get(e) {
            Some(m)
        } else {
            None
        }
    }
    #[cfg(test)]
    pub fn constrain(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        self.attempt(&Module::default(), a, b, true)
    }
    #[cfg(test)]
    pub fn unify(&mut self, a: ExprId, b: ExprId) -> Result<()> {
        self.attempt(&Module::default(), a, b, false)
    }
    pub fn attempt(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        if module.certain.get() || self.eager || self.trying || self.slots.len() == self.trail.len() { return self.attempt_once(module, a, b, defer) }
        if self.unsolved(a)? + self.unsolved(b)? == 0 { return self.attempt_once(module, a, b, defer) }
        // `f(?x)` and `f(a)` can unfold to terms that no longer show `?x`, so
        // first try taking the arguments of such calls as equal. If that
        // leaves something open, unfolding may leave less.
        let open = self.open_other();
        if self.expectant {
            (self.patient, self.eager, self.expectant, self.proving) = (true, true, false, true);
            let result = self.attempt_once(module, a, b, defer);
            (self.patient, self.eager, self.proving) = (false, false, false);
            return result
        }
        let mark = self.mark();
        self.eager = true;
        let guess = self.attempt_within(module, a, b, defer);
        self.eager = false;
        let left = if guess.is_ok() { self.open_other() } else { usize::MAX };
        if left <= open { return guess }
        let mark = if guess.is_ok() { self.rollback(mark); self.mark() } else { mark };
        let long = guess.as_ref().is_err_and(|e| e.message == "fuel");
        let plain = if long { self.attempt_once(module, a, b, defer) } else { self.attempt_within(module, a, b, defer) };
        match &plain {
            Ok(()) if self.open_other() < left => return plain,
            Ok(()) => self.rollback(mark),
            Err(e) if guess.is_err() && e.message != "type mismatch" && e.message != "fuel" => return plain,
            Err(_) => {}
        }
        if guess.is_ok() {
            self.eager = true;
            let guess = self.attempt_once(module, a, b, defer);
            self.eager = false;
            return guess
        }
        if !defer || self.patient { return if long { guess } else { plain } }
        (self.patient, self.eager) = (true, true);
        let later = self.attempt_once(module, a, b, defer);
        (self.patient, self.eager) = (false, false);
        if later.is_ok() { later } else { plain }
    }

    /// Give up early, for terms that can be compared in another way.
    pub(crate) fn attempt_within(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        self.within(|this| this.attempt_once(module, a, b, defer))
    }

    /// Whether two terms are equal, as far as a few steps tell. Fills nothing.
    pub(crate) fn equal_within(&mut self, module: &Module, a: ExprId, b: ExprId) -> bool {
        let mark = self.mark();
        let equal = self.within(|this| this.compare(module, a, b, 0, false)).is_ok();
        self.rollback(mark);
        equal
    }

    /// Leave an eighth of the steps to a search that may find nothing, and keep
    /// the rest for what comes after it. [Self::give_back] gives them back.
    pub(crate) fn hold_back(&mut self) -> usize {
        self.allot(self.levels.fuel / 8)
    }

    pub(crate) fn within(&mut self, f: impl FnOnce(&mut Self) -> Result<()>) -> Result<()> {
        let rest = self.allot(crate::calls::TRIAL);
        let result = f(self);
        self.give_back(rest);
        result
    }

    /// Leave only so many steps for what comes next, and say how many there are besides.
    pub(crate) fn allot(&mut self, steps: usize) -> usize {
        let rest = self.levels.fuel.saturating_sub(steps);
        self.levels.fuel -= rest;
        self.next_ask = self.next_ask.saturating_sub(rest);
        rest
    }

    pub(crate) fn give_back(&mut self, rest: usize) {
        self.levels.fuel += rest;
        self.next_ask = self.next_ask.saturating_add(rest);
    }

    /// The hole that keeps `x` from reducing.
    pub(crate) fn blocker(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<MetaId>> {
        if let Some(m) = self.flex(x) { return Ok(Some(m)) }
        // Each step down computes, which can take long for a word of 64 bits.
        if self.unsolved(x)? == 0 { return Ok(None) }
        match self.needs_first(module, x, d)? { Some(on) => self.blocker(module, on, d + 1), None => Ok(None) }
    }

    /// The innermost part that keeps `x` from reducing.
    pub(crate) fn blocking(&mut self, module: &Module, x: ExprId, d: usize) -> Result<ExprId> {
        match self.needs_first(module, x, d)? { Some(on) => self.blocking(module, on, d + 1), None => Ok(x) }
    }

    /// The part of `x` that has to be known before `x` can reduce.
    pub(crate) fn needs_first(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<ExprId>> {
        let (head, args) = self.head_args(x);
        let on = match head {
            Fst(p) | Snd(p) => Some(p),
            J(_, _, p) => Some(p),
            ElimNat(_, _, _, n) => Some(n),
            Rec(id, _) => Self::major(module, id).and_then(|k| args.get(k).copied()),
            Global(id, _) => module.observations.get(&id).and_then(|(f, _)| module.families.get(f))
                .and_then(|f| args.get(f.params.len() + f.indices).copied()),
            _ => None,
        };
        let Some(on) = on else { return Ok(None) };
        let on = self.whnf(module, on, d + 1)?;
        Ok((on != x).then_some(on))
    }
    /// Retry the equations that waited for the holes filled since `from`.
    pub(crate) fn wake(&mut self, module: &Module, from: usize) -> Result<()> {
        // The assignment trail doubles as a FIFO wake queue. Retiring
        // before retry prevents duplicate delivery through other edges.
        let mut cursor = from;
        while cursor < self.trail.len() && self.waiting.len() != self.retired.len() {
            let mut edge = self.slots[self.trail[cursor].0 as usize].watch;
            cursor += 1;
            while let Some(i) = edge {
                self.tick(0)?;
                edge = self.watches[i].previous;
                let j = self.watches[i].equation;
                let eq = &mut self.waiting[j];
                if eq.active {
                    eq.active = false;
                    self.retired.push(j);
                    let (a, b, proof) = (eq.lhs, eq.rhs, eq.proof);
                    if proof && self.unsolved(a)? + self.unsolved(b)? == 0 {
                        // As in `compare`, the kernel has the last word.
                        module.presumed.set(true);
                        continue
                    }
                    let eq = &mut self.waiting[j];
                    let scope = std::mem::take(&mut eq.scope);
                    let scope = std::mem::replace(&mut self.scope, scope);
                    let before = (self.patient, self.proving);
                    (self.patient, self.proving) = (true, proof);
                    let mark = self.mark();
                    let about = self.waiting[j].about.clone();
                    let first = self.waiting.len();
                    let mut result = self.compare(module, a, b, 0, true).and_then(|()| self.settle_names(module, a, b));
                    if result.as_ref().is_err_and(|e| e.message == "type mismatch") {
                        // It can look like this while another hole is open, such
                        // as the instance of an inner operation.
                        self.rollback(mark);
                        let (a, b) = (self.zonk(a)?, self.zonk(b)?);
                        if self.about[a.index()].holes || self.about[b.index()].holes { result = self.wait(a, b, WaitFor::Any); }
                    }
                    (self.patient, self.proving) = before;
                    self.waiting[j].scope = std::mem::replace(&mut self.scope, scope);
                    if about.is_some() {
                        for eq in &mut self.waiting[first..] { eq.about = about.clone(); }
                        if result.is_err() { self.failed = about; }
                    }
                    result?;
                }
            }
        }
        Ok(())
    }
    /// A function that an instance is about, so that [Self::names_function] may guess it.
    pub(crate) fn is_asked(&mut self, hole: ExprId) { if let Some(m) = self.flex(hole) { self.slots[m.0 as usize].asked = true; } }
    /// The class of an instance that is still to be found.
    pub(crate) fn asked_about(&mut self, class: ExprId) -> Result<()> {
        let class = self.zonk(class)?;
        for arg in self.head_args(class).1 {
            if let Some(m) = self.flex(arg) { self.slots[m.0 as usize].asked = true; }
        }
        Ok(())
    }
    /// If `?op(t, ?f(x))` is `xor(t, count(x))`, take `xor` for `?op` and `count(x)` for `?f(x)`. This is a
    /// guess, and only for a function that a class is about. Without it, the first instance for the
    /// type would say what the function is.
    ///
    /// The function takes what it can't see, and if it takes more, the last ones of the others. So with
    /// `x` out of sight, `?f(?a)` is `resize(x, 64)` for `?f = λ a. resize(a, 64)`.
    pub(crate) fn names_function(&mut self, module: &Module, call: ExprId, value: ExprId, d: usize) -> Result<bool> {
        let Some(m) = self.flex(call) else { return Ok(false) };
        let Slot { asked: true, scope, ty, .. } = self.slots[m.0 as usize] else { return Ok(false) };
        let (call, value) = (self.zonk(call)?, self.beta(value)?);
        // The first arguments of a hole are what it can see where it was made.
        let (hole, mut sees) = self.head_args(call);
        let takes = sees.split_off(scope.min(sees.len()));
        let (Global(id, ls), args) = self.head_args(value) else { return Ok(false) };
        if takes.is_empty() || args.len() < takes.len() { return Ok(false) }
        let mut given = vec![];
        for &arg in &args { given.push(!self.sees(&sees, arg)?); }
        let hidden = given.iter().filter(|&&x| x).count();
        if hidden > takes.len() { return Ok(false) }
        let mut more = takes.len() - hidden;
        for x in given.iter_mut().rev() { if !*x && more > 0 { *x = true; more -= 1; } }
        let mark = self.mark();
        let made = (|| -> Result<bool> {
            // The type of the hole, and with it those of what it takes.
            let mut t = ty;
            for &x in &sees { let u = self.whnf(module, t, d)?; let Pi(_, b) = self.get(u) else { return Ok(false) }; t = self.sub(b, x)?; }
            let decl = module.db.borrow().decl_type(id).map_err(|_| "invalid function")?;
            let mut u = self.import(module, decl, ls, 0)?;
            let (mut same, mut domains) = (vec![], vec![]);
            let k = takes.len() as u32;
            let mut body = self.put(Global(id, ls))?;
            for (&arg, &is) in args.iter().zip(&given) {
                let v = self.whnf(module, u, d)?;
                let Pi(a, b) = self.get(v) else { return Ok(false) };
                u = self.sub(b, arg)?;
                body = if is {
                    // `resize(x, n)` has a type that depends on `n`.
                    if self.depends_on(b, 0, d)? { return Ok(false) }
                    let at = domains.len();
                    let v = self.whnf(module, t, d)?;
                    let Pi(dom, rest) = self.get(v) else { return Ok(false) };
                    t = self.sub(rest, takes[at])?;
                    same.push((dom, a));
                    same.push((takes[at], arg));
                    domains.push(self.shift(dom, at as u32)?);
                    let x = self.put(Var(k - 1 - at as u32))?;
                    self.put(App(body, x))?
                } else { let x = self.shift(arg, k)?; self.put(App(body, x))? };
            }
            same.push((t, u));
            // `λ a. count(a)` is `count`.
            let last = given.iter().rev().take_while(|&&x| x).count();
            let f = if last >= takes.len() {
                let mut f = value;
                for _ in 0..takes.len() { let App(g, _) = self.get(f) else { return Ok(false) }; f = g; }
                f
            } else {
                for dom in domains.into_iter().rev() { body = self.put(Lam(dom, body))?; }
                body
            };
            let hole = self.put(hole)?;
            let hole = self.apply(hole, &sees)?;
            ensure(self.assign(module, hole, f)?, "non-pattern")?;
            for (x, y) in same { self.compare(module, x, y, d + 1, false)?; }
            Ok(true)
        })();
        match made {
            Ok(true) => { module.presumed.set(true); return Ok(true) }
            Err(e) if e.is_resource_error() => return Err(e),
            _ => self.rollback(mark),
        }
        Ok(false)
    }
    /// Whether every variable in `x` is one of `vars`.
    pub(crate) fn sees(&mut self, vars: &[ExprId], x: ExprId) -> Result<bool> {
        let (mut todo, mut seen) = (vec![(x, 0)], HashSet::default());
        while let Some((x, depth)) = todo.pop() {
            if self.loose(x) <= depth || !seen.insert((x, depth)) { continue }
            self.tick(0)?;
            match self.get(x) {
                Var(i) if i >= depth => if !vars.iter().any(|&v| self.get(v) == Var(i - depth)) { return Ok(false) },
                node => { node.map(|y, under| -> Result<ExprId> { todo.push((y, depth + under)); Ok(y) })?; }
            }
        }
        Ok(true)
    }
    /// Fill holes such as `?k` in `?k(x) = read(x, y)`, where `x` is a variable
    /// that `?k` can also see. This takes `λ x. read(x, y)`. It is a guess, since
    /// `λ _. read(x, y)` fits too. Tells whether it filled any.
    pub(crate) fn presume_functions(&mut self, module: &Module) -> Result<bool> {
        let from = self.trail.len();
        for j in 0..self.waiting.len() {
            if !self.waiting[j].active { continue }
            let mark = self.mark();
            let (x, y) = (self.zonk(self.waiting[j].lhs)?, self.zonk(self.waiting[j].rhs)?);
            let (x, y) = if self.is_flex(x) { (x, y) } else { (y, x) };
            if !self.is_flex(x) || self.is_flex(y) { continue }
            self.presuming = true;
            let filled = self.assign(module, x, y);
            self.presuming = false;
            match filled {
                Ok(true) => { self.waiting[j].active = false; self.retired.push(j) }
                Err(e) if e.is_resource_error() => return Err(e),
                _ => self.rollback(mark),
            }
        }
        if self.trail.len() == from { return Ok(false) }
        self.wake(module, from).map(|()| true)
    }

    /// `?x ≈ ?y` for `a = b` waits for the instance of a type that isn't known.
    /// It is the type of `a`. Tells whether there was one.
    pub(crate) fn types_from_equations(&mut self, module: &Module) -> Result<bool> {
        let mut any = false;
        for j in 0..self.waiting.len() {
            if !self.waiting[j].active { continue }
            let (lhs, rhs) = (self.waiting[j].lhs, self.waiting[j].rhs);
            for (x, y) in [(lhs, rhs), (rhs, lhs)] {
                let (x, y) = (self.zonk(x)?, self.zonk(y)?);
                let (Global(field, _), args) = self.head_args(x) else { continue };
                let Id(ty, ..) = self.get(y) else { continue };
                let Some(&(class, _)) = module.observations.get(&field) else { continue };
                let family = &module.families[&class];
                let similar = family.operators.iter().any(|(sign, i)| sign == "≈" && field == class + 2 + *i as u32);
                if !similar || args.len() != 4 || !self.open_head(args[0]) { continue }
                let outer = std::mem::replace(&mut self.scope, self.waiting[j].scope.clone());
                let found = self.attempt(module, args[0], ty, false);
                self.scope = outer;
                found?;
                any = true;
            }
        }
        Ok(any)
    }

    /// Nothing else will fill the holes that equations still wait for, so
    /// compare each one now.
    pub(crate) fn match_waiting(&mut self, module: &Module) -> Result<()> {
        for j in 0..self.waiting.len() {
            let eq = &mut self.waiting[j];
            if !eq.active { continue }
            eq.active = false;
            self.retired.push(j);
            self.scope = eq.scope.clone();
            let (a, b) = (eq.lhs, eq.rhs);
            self.eager = !module.certain.get();
            let guess = self.attempt_once(module, a, b, true);
            self.eager = false;
            if guess.is_err() && let Err(e) = self.attempt_once(module, a, b, true) {
                self.scope.clear();
                self.failed = self.waiting[j].about.clone();
                return Err(e)
            }
        }
        self.scope.clear();
        Ok(())
    }
    /// Fill holes, and only then look at the equations that waited for them.
    /// One that waits for several could otherwise fail for lack of the rest.
    pub fn fill(&mut self, module: &Module, holes: &[(ExprId, ExprId)]) -> Result<()> {
        let mark = self.mark();
        let from = mark.2;
        self.held = true;
        let filled = holes.iter().try_for_each(|&(hole, value)| self.attempt(module, hole, value, false));
        self.held = false;
        let result = filled.and_then(|()| self.wake(module, from));
        if result.is_err() { self.rollback(mark) }
        result
    }
    pub(crate) fn attempt_once(&mut self, module: &Module, a: ExprId, b: ExprId, defer: bool) -> Result<()> {
        if self.get(a) == self.get(b) {
            return Ok(());
        }
        let mark = self.mark();
        let mut result = self.compare(module, a, b, 0, defer).and_then(|()| self.settle_names(module, a, b));
        if result.is_ok() && !self.held { result = self.wake(module, mark.2); }
        if result.is_err() && !self.telling {
            self.rollback(mark)
        }
        result
    }

    /// Compare two terms that differ once more. If that is because of a
    /// comparison that had waited, say which, and leave the holes filled that
    /// show it. The caller has to undo that.
    #[cold]
    pub(crate) fn tell(&mut self, module: &Module, a: ExprId, b: ExprId) -> Option<std::sync::Arc<Awaited>> {
        (self.telling, self.failed) = (true, None);
        let result = self.attempt_once(module, a, b, true);
        self.telling = false;
        result.err().filter(|e| e.message == "type mismatch").and_then(|_| self.failed.take())
    }

    /// The equations that wait since there were `first` of them come from this comparison.
    pub(crate) fn note_waiting(&mut self, first: usize, about: impl FnOnce() -> Awaited) {
        if self.waiting.len() <= first { return }
        let about = std::sync::Arc::new(about());
        for eq in &mut self.waiting[first..] { eq.about.get_or_insert_with(|| about.clone()); }
    }
    pub(crate) fn waiting_count(&self) -> usize { self.waiting.len() }

    /// Whether two finished terms are equal is for the kernel to say, which has more
    /// rules and more patience. It is asked before they count as different, once and
    /// about the whole of them.
    pub(crate) fn compare(&mut self, module: &Module, a: ExprId, b: ExprId, d: usize, defer: bool) -> Result<()> {
        if self.trying || self.finished || self.about[a.index()].holes || self.about[b.index()].holes {
            return self.compare_here(module, a, b, d, defer)
        }
        let mark = self.mark();
        self.finished = true;
        let result = self.compare_here(module, a, b, d, defer);
        self.finished = false;
        match result {
            Err(e) if e.message == "type mismatch" => {
                self.rollback(mark);
                if self.ask_same(module, a, b)? == Some(true) { Ok(()) } else { Err(e) }
            }
            result => result,
        }
    }
    pub(crate) fn compare_here(&mut self, module: &Module, mut a: ExprId, mut b: ExprId, d: usize, defer: bool) -> Result<()> {
        // Matching the sides of a proof is to fill its holes. The kernel compares
        // the parts without any, and if they differ, `retry_certain` does too.
        if self.proving && !self.trying && !module.certain.get() && !module.explaining {
            (a, b) = (self.zonk(a)?, self.zonk(b)?);
            if !self.about[a.index()].holes && !self.about[b.index()].holes {
                module.presumed.set(true);
                return Ok(())
            }
        }
        // Many cheap steps in a row are expensive too.
        let start = self.levels.fuel;
        loop {
            if self.alike(a, b)? { return Ok(()); }
            match self.decided.get(&(a, b)) {
                Some(None) => return Ok(()),
                Some(&Some(filled)) if filled == self.trail.len() => return ensure(false, "type mismatch"),
                _ => {}
            }
            match self.compare_heads(module, a, b, start, d, defer) {
                Ok(None) => {
                    if self.trying { self.decided.insert((a, b), None); }
                    return Ok(());
                }
                Ok(Some(next)) => (a, b) = next,
                Err(e) if e.message == "depth" => {
                    let same = self.ask_same(module, a, b)?.ok_or(e)?;
                    return ensure(same, "type mismatch");
                }
                Err(e) => {
                    if self.trying && e.message == "type mismatch" { self.decided.insert((a, b), Some(self.trail.len())); }
                    return Err(e);
                }
            }
        }
    }
    /// Compare under a binder of type `ty`.
    pub(crate) fn beneath<T>(&mut self, ty: ExprId, run: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(ty);
        let result = run(self);
        self.scope.pop();
        result
    }
    /// The comparisons that still wait for a hole, each with its scope.
    pub(crate) fn still_open(&self) -> Vec<(Vec<ExprId>, [ExprId; 2])> {
        self.waiting.iter().filter(|eq| eq.active).map(|eq| (eq.scope.clone(), [eq.lhs, eq.rhs])).collect()
    }

    /// Compare these again when a hole is filled. Repeated uses of an
    /// operation often ask for the same comparison before anything changes.
    fn wait(&mut self, a: ExprId, b: ExprId, waiting_for: WaitFor) -> Result<()> {
        let assigned = self.trail.len();
        // Bound the search on unrelated equations. A live copy created
        // under the same assignments already watches the same holes.
        // Rollback removes the equation together with its watches.
        if self.waiting.iter().rev().take(8).any(|e| {
            e.active && e.lhs == a && e.rhs == b && e.assigned == assigned
                && e.waiting_for == waiting_for && e.proof == self.proving
                && e.about.is_none() && e.scope == self.scope
        }) {
            return Ok(())
        }
        let equation = self.waiting.len();
        self.waiting.push(Equation {
            about: None,
            scope: self.scope.clone(),
            proof: self.proving,
            assigned,
            waiting_for,
            lhs: a,
            rhs: b,
            active: true,
        });
        // An argument can become a pattern variable before the head
        // itself is assigned, so watch the whole zonked equation.
        let mut todo = vec![];
        if let WaitFor::Heads(blockers) = waiting_for {
            for m in blockers.into_iter().flatten() { todo.push(self.put(Meta(m))?); }
        } else {
            todo.extend([a, b]);
        }
        let mut seen = std::mem::take(&mut self.seen);
        seen.start();
        let res = (|| -> Result<()> {
            while let Some(x) = todo.pop() {
                if !self.about[x.index()].holes || !seen.insert(x) { continue }
                self.tick(0)?;
                let x = self.solved(x);
                if let Meta(meta) = self.get(x) {
                    let previous = self.slots[meta.0 as usize]
                        .watch
                        .replace(self.watches.len());
                    self.watches.push(Watch {
                        meta,
                        equation,
                        previous,
                    });
                } else {
                    todo.extend(self.get(x).children())
                }
            }
            Ok(())
        })();
        self.seen = seen;
        res
    }
    /// Whether a term in head normal form waits for a variable, and so doesn't
    /// show which value it is.
    pub(crate) fn stuck(&self, module: &Module, x: ExprId) -> bool {
        match self.head_of(x) {
            Var(_) | Fst(_) | Snd(_) | Rec(..) | J(..) | ElimNat(..) => true,
            Global(id, _) => module.built_by(id).is_none() && !module.families.contains_key(&id),
            _ => false,
        }
    }
    /// Type of a stuck term, if `self.scope` and `module` give it.
    pub(crate) fn stuck_type(&mut self, module: &Module, x: ExprId, d: usize) -> Result<Option<ExprId>> {
        self.tick(d)?;
        let x = self.solved(x);
        Ok(match self.get(x) {
            Var(i) => {
                let n = self.scope.len() as u32;
                if i >= n { return Ok(None) }
                Some(self.shift(self.scope[(n - 1 - i) as usize], i + 1)?)
            }
            Global(id, ls) | Rec(id, ls) => {
                let Ok(ty) = module.db.borrow().decl_type(id) else { return Ok(None) };
                Some(self.import(module, ty, ls, d)?)
            }
            App(f, arg) => {
                let Some(ty) = self.stuck_type(module, f, d + 1)? else { return Ok(None) };
                let ty = self.whnf(module, ty, d)?;
                let Pi(_, cod) = self.get(ty) else { return Ok(None) };
                Some(self.sub(cod, arg)?)
            }
            Fst(p) | Snd(p) => {
                let Some(ty) = self.stuck_type(module, p, d + 1)? else { return Ok(None) };
                let ty = self.whnf(module, ty, d)?;
                let Sigma(a, b) = self.get(ty) else { return Ok(None) };
                Some(if matches!(self.get(x), Fst(_)) { a } else { let fst = self.put(Fst(p))?; self.sub(b, fst)? })
            }
            ElimNat(motive, _, _, target) => Some(self.put(App(motive, target))?),
            J(m, _, p) => {
                let Some(pty) = self.stuck_type(module, p, d + 1)? else { return Ok(None) };
                let pty = self.whnf(module, pty, d)?;
                let Id(_, _, rhs) = self.get(pty) else { return Ok(None) };
                let applied = self.put(App(m, rhs))?;
                Some(self.put(App(applied, p))?)
            }
            _ => None,
        })
    }
    /// Whether a stuck term is known to have type `Unit` at level `l`.
    pub(crate) fn is_unit(&mut self, module: &Module, x: ExprId, l: u32, d: usize) -> Result<bool> {
        let Some(ty) = self.stuck_type(module, x, d)? else { return Ok(false) };
        let ty = self.whnf(module, ty, d)?;
        let Unit(u) = self.get(ty) else { return Ok(false) };
        let mark = self.levels.mark();
        let res = if self.trying { self.levels.agree_one(l, u) } else { self.levels.unify(l, u) };
        match res {
            Ok(()) => Ok(true),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => { self.levels.rollback(mark); Ok(false) }
        }
    }
    // Two successors leave their predecessors to compare. Those come back to
    // the loop above, since a number can have thousands of them.
    pub(crate) fn compare_heads(&mut self, module: &Module, a: ExprId, b: ExprId, start: usize, d: usize, defer: bool) -> Result<Option<(ExprId, ExprId)>> {
        self.tick(d)?;
        // As written, which is what a hole takes below.
        let original = (a,b);
        // `|x| f(?a, x)` against `f(b)`: apply the call as it is written, so
        // that it can still be compared by its arguments.
        if self.eager && !self.trying {
            for (function, call) in [(a, b), (b, a)] {
                let Lam(ty, body) = self.get(function) else { continue };
                if matches!(self.get(call), Lam(..)) || self.flex(call).is_some() || self.unsolved(function)? == 0 { continue }
                let (f, x) = (self.shift(call, 1)?, self.put(Var(0))?);
                let applied = self.put(App(f, x))?;
                let (a, b) = if function == a { (body, applied) } else { (applied, body) };
                self.beneath(ty, |s| s.compare(module, a, b, d + 1, defer))?;
                return Ok(None)
            }
        }
        let (a, wait_a) = self.settle(module, a, d)?;
        let (b, wait_b) = self.settle(module, b, d)?;
        if self.alike(a, b)? { return Ok(None) }
        if !self.within_bars && (self.in_bars(module, a) || self.in_bars(module, b)) {
            return self.compare_proofs(module, a, b, d, defer).map(|()| None)
        }
        // If both sides called the same class projection and one settled on a
        // concrete instance while the other waits on an instance hole, try
        // matching their original arguments so the carrier type can be inferred.
        if self.eager && !self.trying && wait_a.is_some() != wait_b.is_some()
            && self.same_observation(module, original.0, original.1)
            && self.agree_by_arguments(module, original.0, original.1, d, defer)?
        {
            return Ok(None);
        }
        // The other side may be the function that the instance will name, so
        // don't unfold it before the instance is found.
        let differ = |x: Node, y: Node| !matches!((x, y), (Global(i, _), Global(j, _)) if i == j);
        if (defer || self.trying) && wait_a.is_some() != wait_b.is_some() && self.flex(a).is_none() && self.flex(b).is_none()
            && differ(self.head_of(a), self.head_of(b))
        {
            ensure(!self.trying, crate::calls::UNDECIDED)?;
            self.wait(a, b, WaitFor::Instance)?;
            return Ok(None);
        }
        // A hole takes a call as written below, so don't compute it first.
        let mut early = false;
        if !self.trying && self.flex(a).is_some() != self.flex(b).is_some() {
            let (hole, value) = if self.flex(a).is_some() { (a, original.1) } else { (b, original.0) };
            // `(λ x. f(x))(a)` is the call `f(a)`.
            let value = self.beta(value)?;
            if matches!(self.head_of(value), Global(..)) {
                let mark = self.mark();
                let hole = self.zonk(hole)?;
                match self.assign(module, hole, value) {
                    Ok(true) => return Ok(None),
                    Err(e) if e.is_resource_error() => return Err(e),
                    // What `?f(?x)` is depends on `?x`, however the value is written.
                    Ok(false) => { early = self.flex(hole).is_some() && self.unsolved(value)? == 0; self.rollback(mark) }
                    _ => self.rollback(mark),
                }
            }
        }
        if self.eager && !self.trying && self.agree_by_arguments(module, a, b, d, defer)? { return Ok(None) }
        // The hole here can be one that was filled by another hole.
        let (a, b) = if early { (self.zonk(a)?, self.zonk(b)?) } else {
            let Some((a, b)) = self.unlike(module, a, b, d)? else { return Ok(None) };
            (self.whnf(module, a, d)?, self.whnf(module, b, d)?)
        };
        // Unfolding can expose a class projection waiting on an instance hole
        // (for instance `i.follow().at` -> `f.way.to(i.at)`).
        let is_obs = |x: Node| matches!(x, Global(id, _) if module.observations.contains_key(&id));
        if (defer || self.trying) && self.flex(a).is_none() && self.flex(b).is_none()
            && differ(self.head_of(a), self.head_of(b))
            && (is_obs(self.head_of(a)) || is_obs(self.head_of(b)))
        {
            let (a2, wa) = self.settle(module, a, d)?;
            let (b2, wb) = self.settle(module, b, d)?;
            if wa.is_some() != wb.is_some() && differ(self.head_of(a2), self.head_of(b2)) {
                ensure(!self.trying, crate::calls::UNDECIDED)?;
                self.wait(a2, b2, WaitFor::Instance)?;
                return Ok(None);
            }
        }
        // Parts of an expensive value are often expensive too.
        if self.impatient(start, d) && let Some(same) = self.ask_same(module, original.0, original.1)? {
            return ensure(same, "type mismatch").map(|()| None);
        }
        let pair = (self.get(a), self.get(b));
        if pair.0 == pair.1 {
            return Ok(None);
        }
        let left = self.flex(a);
        let right = self.flex(b);
        if left.is_some() && left == right {
            // Different spines can coincide after the head ignores an argument.
            if self.same(a, b)? {
                return Ok(None);
            }
        } else if !self.trying && (left.is_some() || right.is_some()) {
            // A hole takes the value as it was written. The name of a type
            // says which methods it has, and simp matches rules by their heads.
            for (hole, value, written) in [(a, b, original.1), (b, a, original.0)] {
                if self.flex(hole).is_none() { continue }
                let written = self.beta(written)?;
                let named = matches!(self.head_of(written), Global(..));
                match self.assign(module, hole, if named { written } else { value }) {
                    // Unfolding can drop a variable that the hole must not use.
                    Err(e) if named && e.message == "scope escape" => if self.assign(module, hole, value)? { return Ok(None) },
                    x => if x? { return Ok(None) },
                }
            }
        }
        if !self.trying {
            for (hole, value) in [(a, b), (b, a)] {
                if self.flex(hole).is_some() && self.split_local(module, hole, value, d)? { return Ok(None) }
            }
        }
        // `?x.fst == t` says that `?x` is a pair whose first part is `t`.
        if left.or(right).is_none() && !self.trying && self.observed(module, a) != self.observed(module, b) {
            for x in [a, b] {
                if let Some((m, n)) = self.unknown_record(module, x, d)? && self.expand(module, m, n)? { return Ok(Some((a, b))) }
            }
        }
        if self.eager && !self.trying && left.is_some() != right.is_some() {
            let (hole, value) = if left.is_some() { (a, original.1) } else { (b, original.0) };
            if self.names_function(module, hole, value, d)? { return Ok(None) }
        }
        let blockers = if self.trying || !self.patient || left.or(right).is_some() { [None; 2] } else {
            [self.blocker(module, a, d)?, self.blocker(module, b, d)?]
        };
        let blocked = blockers != [None; 2];
        if left.or(right).is_some() || blocked {
            ensure(!self.trying, crate::calls::UNDECIDED)?;
            ensure(defer, "non-pattern")?;
            // Calls are easiest to compare as they were written.
            let (a, b) = (self.zonk(original.0)?, self.zonk(original.1)?);
            self.wait(a, b, if blocked { WaitFor::Heads(blockers) } else { WaitFor::Any })?;
            return Ok(None);
        }
        // Comparing the arguments of a recursion with those of a value can't help.
        if self.stands_still(module, a) != self.stands_still(module, b) {
            let of = if self.stands_still(module, a) { a } else { b };
            if self.is_measured(module, of, d)? {
                if self.patient && self.unsolved(of)? != 0 {
                    ensure(!self.trying, crate::calls::UNDECIDED)?;
                    ensure(defer, "non-pattern")?;
                    let (a, b) = (self.zonk(original.0)?, self.zonk(original.1)?);
                    self.wait(a, b, WaitFor::Any)?;
                    return Ok(None);
                }
                // Nothing else fills the holes, so compute as far as it goes without them.
                if let Some(x) = self.ask_head(module, of)? && !self.stands_still(module, x) { return Ok(Some(if of == a { (x, b) } else { (a, x) })) }
            }
        }
        match pair {
            // Compare a function with a lambda under the same fresh binder.
            (Lam(_, body), _) | (_, Lam(_, body)) if !matches!(pair, (Lam(..), Lam(..))) => {
                let neutral = if matches!(pair.0, Lam(..)) { b } else { a };
                let f = self.shift(neutral, 1)?;
                let arg = self.put(Var(0))?;
                let applied = self.put(App(f, arg))?;
                let ((Lam(ty, _), _) | (_, Lam(ty, _))) = pair else { unreachable!() };
                self.beneath(ty, |a| a.compare(module, body, applied, d + 1, defer))?;
                Ok(None)
            }
            _ if let Some(parts) = self.record_parts(module, a, b)? => {
                for (x, y) in parts { self.compare(module, x, y, d + 1, defer)?; }
                Ok(None)
            }
            (Succ(x), n @ (Lit(_) | Big(_))) | (n @ (Lit(_) | Big(_)), Succ(x)) if n != Lit(0) => {
                Ok(Some((x, self.pred(n)?)))
            }
            (Succ(x), Succ(y)) => Ok(Some((x, y))),
            (Global(i, l), Global(j, r)) | (Rec(i, l), Rec(j, r)) if i == j =>
                if self.trying { self.levels.agree(l, r) } else { self.levels.unify_args(l, r) }.map(|()| None),
            (x, y) if x.tag() == y.tag() && x.level().is_some() =>
{
                let (x, y) = (x.level().unwrap(), y.level().unwrap());
                if self.trying { self.levels.agree_one(x, y) } else { self.levels.unify(x, y) }.map(|()| None)
            }
            (Pi(a, x), Pi(b, y)) | (Lam(a, x), Lam(b, y)) | (Sigma(a, x), Sigma(b, y)) => {
                self.compare(module, a, b, d + 1, defer)?;
                self.beneath(a, |s| s.compare(module, x, y, d + 1, defer))?;
                Ok(None)
            }
            (App(f, x), App(g, y)) => {
                self.compare(module, f, g, d + 1, defer)?;
                let (head, before) = self.head_args(f);
                self.compare_argument(module, head, before.len(), (x, y), d, defer).map(|()| None)
            }
            // When only the right endpoints call the same function,
            // try its arguments before unfolding the left endpoints. A
            // failed argument comparison rolls back its assignments.
            (Id(ta, l, r), Id(tb, x, y)) | (SEq(ta, l, r), SEq(tb, x, y))
                if self.eager && !self.trying && r != y
                    && (self.about[l.index()].holes || self.about[x.index()].holes)
                    && (self.about[r.index()].holes || self.about[y.index()].holes)
                    && matches!((self.head_of(r), self.head_of(y)), (Global(i, _), Global(j, _)) if i == j)
                    && matches!((self.head_of(l), self.head_of(x)), (Global(i, _), Global(j, _)) if i != j) =>
            {
                self.compare(module, ta, tb, d + 1, defer)?;
                let agreed = self.agree_by_arguments(module, r, y, d + 1, defer)?;
                self.compare(module, l, x, d + 1, defer)?;
                if !agreed { self.compare(module, r, y, d + 1, defer)?; }
                Ok(None)
            }
            (x, y) if x.tag() == y.tag() && x.children().len() != 0 => {
                for (a, b) in x.children().zip(y.children()) { self.compare(module, a, b, d + 1, defer)?; }
                Ok(None)
            }
            (Zero, Lit(0)) | (Lit(0), Zero) => Ok(None),
            // `()` is the only value of `Unit`.
            (Triv(l), _) if self.stuck(module, b) && self.is_unit(module, b, l, d)? => Ok(None),
            (_, Triv(l)) if self.stuck(module, a) && self.is_unit(module, a, l, d)? => Ok(None),
            _ => Err("type mismatch".into()),
        }
    }
}

#[test]
fn repeated_comparisons_wait_together() -> Result<()> {
    let module = Module::default();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(crate::GAS as usize);
    let (nat, zero, one) = (a.put(Nat)?, a.put(Zero)?, a.put(Lit(1))?);
    let x = a.fresh(&[], nat)?;
    // Ordinary equations and those that already carry a site for a
    // diagnostic remain separate. So do different scopes and proofs.
    a.wait(x, zero, WaitFor::Any)?;
    a.wait(x, zero, WaitFor::Instance)?;
    a.note_waiting(1, || Awaited {
        span: crate::Span { start: 0, end: 1 }, expected: zero, found: x, ctx: vec![],
    });
    a.wait(x, zero, WaitFor::Instance)?;
    a.scope.push(nat);
    a.wait(x, zero, WaitFor::Instance)?;
    a.scope.pop();
    a.proving = true;
    a.wait(x, zero, WaitFor::Instance)?;
    a.proving = false;
    assert_eq!(a.open_count(), 5);
    let watches = a.watches.len();
    for _ in 0..20 { a.wait(x, zero, WaitFor::Instance)?; }
    assert_eq!(a.watches.len(), watches);
    assert_eq!(a.open_other(), 1);
    assert_eq!(a.open_count(), 5);
    // A wrong assignment wakes the equation and fails. Undoing it
    // restores the watch, so a correct assignment settles everything.
    assert!(a.attempt(&module, x, one, false).is_err());
    assert_eq!(a.unsolved(x)?, 1);
    assert_eq!(a.open_count(), 5);
    a.attempt(&module, x, zero, false)?;
    assert_eq!(a.open_count(), 0);
    a.wait(x, zero, WaitFor::Instance)?;
    assert_eq!(a.open_count(), 1);
    a.match_waiting(&module)?;
    assert_eq!(a.open_count(), 0);
    Ok(())
}

#[test]
fn an_equation_watches_the_holes_it_asked_for() -> Result<()> {
    let module = Module::default();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(crate::GAS as usize);
    let (nat, zero) = (a.put(Nat)?, a.put(Zero)?);
    let x = a.fresh(&[], nat)?;
    let y = a.fresh(&[], nat)?;
    let (Meta(i), Meta(j)) = (a.get(x), a.get(y)) else { unreachable!() };
    let first = a.mark();
    for _ in 0..2 {
        a.wait(x, y, WaitFor::Any)?;
        a.wait(x, y, WaitFor::Heads([Some(i), None]))?;
        a.wait(x, y, WaitFor::Heads([None, Some(j)]))?;
        a.wait(y, x, WaitFor::Any)?;
    }
    assert_eq!((a.open_count(), a.watches.len()), (4, 6));
    a.rollback(first);
    assert_eq!((a.open_count(), a.watches.len()), (0, 0));
    a.wait(x, zero, WaitFor::Any)?;
    a.attempt(&module, y, zero, false)?;
    a.wait(x, zero, WaitFor::Any)?;
    assert_eq!(a.open_count(), 2);
    a.attempt(&module, x, zero, false)?;
    assert_eq!(a.open_count(), 0);
    Ok(())
}
