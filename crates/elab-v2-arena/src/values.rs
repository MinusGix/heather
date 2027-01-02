//! `match f(x) { … }` where `f(x)` isn't a variable. The goal and what is in
//! scope can mention `f(x)`, and each arm should see its constructor there. So
//! the match is on a new variable `v`, with new entries for all that mentions
//! the value. At the end each of these is filled in again, so nothing of it is
//! left in the term.
use super::*;

/// What stands in for the values of a match while its arms are elaborated.
pub(super) struct Bound {
    /// What each new entry of the context stands for.
    args: Vec<E>,
    outer: usize,
    moves: usize,
    children: Option<Vec<Child>>,
    equations: usize,
    arms: usize,
    /// Whether the goal has a call written out, for the arms to go on with.
    pub written: bool,
}

impl Elab<'_, '_> {
    /// What the evaluation of `x` waits for, and so on inside that.
    fn waits_for(&mut self, mut x: E, value: E, d: usize) -> Result<bool> {
        loop {
            self.a.tick(0)?;
            let (head, args) = self.a.head_args(x);
            x = match head {
                Rec(id, _) => match Arena::major(self.module, id).and_then(|at| args.get(at)) { Some(&x) => x, None => return Ok(false) },
                ElimNat(_, _, _, n) => n,
                Fst(p) | Snd(p) => p,
                _ => return Ok(false),
            };
            if self.a.alike(x, value)? { return Ok(true) }
            let ox = self.canonical_bit(x, d)?;
            if ox != x && self.a.alike(ox, value)? { return Ok(true) }
            let ov = self.canonical_bit(value, d)?;
            if ov != value && self.a.alike(ox, ov)? { return Ok(true) }
        }
    }
}

impl Arena {
    /// `inside` is what the call `x` does. Where that goes on with a part of
    /// an argument, as `f(k, y + 1)` in `f(Succ(k), y)`, say so with a call.
    fn with_calls(&mut self, module: &Module, mut inside: E, x: E, d: usize) -> Result<E> {
        self.tick(d)?;
        let (Global(id, levels), args) = self.head_args(x) else { return Ok(inside) };
        // To take a step, the calls in its arguments took one too.
        for &y in &args { inside = self.with_calls(module, inside, y, d + 1)?; }
        let Some(&Some(body)) = module.definitions.get(id as usize) else { return Ok(inside) };
        let mut body = self.import(module, body, levels, 0)?;
        for _ in 0..args.len() { let Lam(_, inner) = self.get(body) else { return Ok(inside) }; body = inner; }
        // What comes after the value that it takes apart can change from call to
        // call. Each of these has to be a parameter.
        let (head, given) = self.head_args(body);
        let after = match head {
            Rec(id, _) => Self::major(module, id).map_or(given.len(), |at| given.len().min(at + 1)),
            ElimNat(..) => 0,
            _ => return Ok(inside),
        };
        let mut moving = vec![];
        for &y in &given[after..] {
            match self.get(y) {
                Var(v) if (v as usize) < args.len() && !moving.contains(&(args.len() - 1 - v as usize)) => moving.push(args.len() - 1 - v as usize),
                _ => { moving.clear(); break }
            }
        }
        let head = self.put(Global(id, levels))?;
        for (i, &arg) in args.iter().enumerate() {
            if moving.contains(&i) { continue }
            let parts = match self.head_args(arg) {
                (Succ(k), _) => vec![k],
                (Global(id, _), parts) if module.built_by(id).is_some() => parts,
                _ => {
                    let reduced = self.whnf(module, arg, d)?;
                    if reduced == arg { continue }
                    let reduced = self.beta_inside(reduced, &mut HashMap::default(), d)?;
                    let reduced = self.with_calls(module, reduced, arg, d + 1)?;
                    match self.head_args(reduced) {
                        (Succ(k), _) => vec![k],
                        (Global(id, _), parts) if module.built_by(id).is_some() => parts,
                        _ => continue,
                    }
                }
            };
            for part in parts {
                let mut args = args.clone();
                args[i] = part;
                let call = self.apply(head, &args)?;
                let does = self.unfold(module, call)?;
                let does = self.beta_inside(does, &mut HashMap::default(), d)?;
                if !matches!(self.head_of(does), Rec(..) | ElimNat(..)) { continue }
                let Some(does) = self.before(does, moving.len()).map(|x| x.0) else { continue };
                inside = self.called_again(inside, does, head, &args, &moving, d)?;
            }
        }
        Ok(inside)
    }

    /// A term without its last `n` arguments, and these.
    fn before(&self, mut x: E, n: usize) -> Option<(E, Vec<E>)> {
        let mut last = vec![];
        for _ in 0..n { let App(f, y) = self.get(x) else { return None }; last.push(y); x = f; }
        last.reverse();
        Some((x, last))
    }

    /// Put a call of `f` where `x` has `does` and then the `moving` arguments.
    fn called_again(&mut self, x: E, does: E, f: E, args: &[E], moving: &[usize], d: usize) -> Result<E> {
        self.tick(d)?;
        if let Some((start, last)) = self.before(x, moving.len()) && self.alike(start, does)? {
            let mut now = args.to_vec();
            for (&i, y) in moving.iter().zip(last) { now[i] = self.called_again(y, does, f, args, moving, d + 1)?; }
            return self.apply(f, &now)
        }
        let node = self.get(x).map(|y, binds| {
            let does = self.shift(does, binds)?;
            let args = args.iter().map(|&y| self.shift(y, binds)).collect::<Result<Vec<_>>>()?;
            self.called_again(y, does, f, &args, moving, d + 1)
        })?;
        self.put(node)
    }

    /// Take the arm of each match on a constructor, outside of binders.
    pub(super) fn arms_taken(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        self.tick(d)?;
        let (head, mut args) = self.head_args(x);
        let taken = match head {
            Rec(id, level) => match Self::major(module, id).and_then(|at| args.get(at)) {
                Some(&value) if matches!(self.head_of(value), Global(id, _) if module.built_by(id).is_some()) => {
                    args.reverse();
                    let taken = self.iota(module, id, level, &mut args, d)?;
                    args.reverse();
                    taken
                }
                _ => None,
            },
            ElimNat(motive, base, step, n) => match self.get(n) {
                Zero => Some(base),
                Succ(k) => { let ih = self.put(ElimNat(motive, base, step, k))?; Some(self.apply(step, &[k, ih])?) }
                _ => None,
            },
            _ => None,
        };
        if let Some(taken) = taken {
            let taken = self.apply(taken, &args)?;
            let taken = self.beta(taken)?;
            return self.arms_taken(module, taken, d + 1)
        }
        match self.get(x) {
            Lam(..) | Pi(..) | Sigma(..) => Ok(x),
            node => { let node = node.map(|y, _| self.arms_taken(module, y, d + 1))?; self.put(node) }
        }
    }
}

impl Elab<'_, '_> {
    /// `x` after the steps that are plain to see, if it mentions `value` then.
    /// Without them it could show one in one place and hide it in another. The
    /// next try is with the functions that known instances have for the
    /// operations of a class. If neither mentions it, `x` stays as it is.
    fn showing(&mut self, x: E, value: E, d: usize) -> Result<E> {
        let plain = self.a.plain(self.module, x, d)?;
        if self.a.has_part(value, plain)? { return Ok(plain) }
        let opened = self.opened(plain, d)?;
        Ok(if opened != plain && self.a.has_part(value, opened)? { opened } else { x })
    }

    /// A term where `value` has the next variable in its place. If something
    /// in the term only makes sense for the value itself, it stays as it is.
    pub(super) fn with_variable(&mut self, x: E, (value, ty): (E, E), d: usize) -> Result<E> {
        // Reducing projections and known instances can discard free
        // variables. Only filling a hole can introduce a missing one.
        if !self.a.about[x.index()].holes && !self.a.can_contain(x, value, 0) {
            return self.a.shift(x, 1)
        }
        let shown = self.showing(x, value, d)?;
        let new = self.a.abstracted(shown, value)?;
        if !self.a.depends_on(new, 0, d)? { return Ok(new) }
        self.ctx.push((None, ty));
        let fits = self.fits(new, 0, d);
        self.ctx.pop();
        if fits? { Ok(new) } else { self.a.shift(x, 1) }
    }

    /// Whether a term still has a type after variable `v` came into it.
    fn fits(&mut self, x: E, v: u32, d: usize) -> Result<bool> {
        self.a.tick(d)?;
        if !self.a.depends_on(x, v, d)? { return Ok(true) }
        Ok(match self.a.get(x) {
            App(f, a) => self.fits(f, v, d + 1)? && self.fits(a, v, d + 1)? && {
                let Some(ty) = self.known_type(f, d + 1)? else { return Ok(false) };
                let ty = self.a.whnf(self.module, ty, d)?;
                let (Pi(dom, _), Some(own)) = (self.a.get(ty), self.known_type(a, d + 1)?) else { return Ok(false) };
                self.a.equal_within(self.module, own, dom)
            },
            Lam(dom, body) | Pi(dom, body) | Sigma(dom, body) => self.fits(dom, v, d + 1)? && {
                self.ctx.push((None, dom));
                let fits = self.fits(body, v + 1, d + 1);
                self.ctx.pop();
                fits?
            },
            Id(ty, a, b) => {
                for x in [ty, a, b] { if !self.fits(x, v, d + 1)? { return Ok(false) } }
                for x in [a, b] {
                    let Some(own) = self.known_type(x, d + 1)? else { return Ok(false) };
                    if !self.a.equal_within(self.module, own, ty) { return Ok(false) }
                }
                true
            }
            ElimNat(motive, base, step, n) => {
                if self.a.depends_on(motive, v, d)? { return Ok(false) }
                for x in [base, step, n] { if !self.fits(x, v, d + 1)? { return Ok(false) } }
                true
            }
            Fst(p) | Snd(p) | Succ(p) => self.fits(p, v, d + 1)?,
            Var(_) => true,
            _ => false,
        })
    }

    /// The type of a term, unless it is of a form that doesn't show it.
    fn known_type(&mut self, x: E, d: usize) -> Result<Option<E>> {
        self.a.tick(d)?;
        Ok(match self.a.get(x) {
            Zero | Succ(_) | Lit(_) | Big(_) => Some(E::NAT),
            Lam(dom, body) => {
                self.ctx.push((None, dom));
                let ty = self.known_type(body, d + 1);
                self.ctx.pop();
                match ty? { Some(ty) => Some(self.a.put(Pi(dom, ty))?), None => None }
            }
            Refl(ty, x) => Some(self.a.put(Id(ty, x, x))?),
            Triv(l) => Some(self.a.put(Unit(l))?),
            Pair(ty, ..) => Some(ty),
            Nat | Pi(..) | Sigma(..) | Id(..) | Empty(_) | Unit(_) => {
                let level = self.carrier_level(x, d)?;
                Some(self.a.put(Sort(level))?)
            }
            // A `match` on a pair is a function of its two parts.
            App(f, a) if matches!(self.a.head_of(x), Lam(..)) => {
                let Some(ty) = self.known_type(f, d + 1)? else { return Ok(None) };
                let ty = self.a.whnf(self.module, ty, d)?;
                let Pi(_, ty) = self.a.get(ty) else { return Ok(None) };
                Some(self.a.sub(ty, a)?)
            }
            _ => match self.neutral_type(x, d) {
                Err(e) if e.is_resource_error() => return Err(e),
                ty => ty.ok(),
            },
        })
    }

    /// The goal with each call written out that computes by `value`. In
    /// `a <= f(x)` that is `f(x)`, although `<=` waits for the value as well.
    pub(super) fn written_out(&mut self, x: E, value: E, d: usize) -> Result<E> {
        self.written_out_in(x, value, d, &mut HashMap::default())
    }

    fn written_out_in(&mut self, x: E, value: E, d: usize, memo: &mut HashMap<E, E>) -> Result<E> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.a.tick(d)?;
        let out = match self.a.get(x) {
            // Under a binder the value would be another term.
            Lam(..) | Pi(..) | Sigma(..) => x,
            App(..) => {
                let (head, args) = self.a.head_args(x);
                let new_head = match head {
                    Global(..) => None,
                    _ => {
                        let h = self.a.put(head)?;
                        let nh = self.written_out_in(h, value, d + 1, memo)?;
                        (nh != h).then_some(nh)
                    }
                };
                let mut new_args: Option<Vec<E>> = None;
                for (i, &arg) in args.iter().enumerate() {
                    let na = self.written_out_in(arg, value, d + 1, memo)?;
                    if na != arg && new_args.is_none() {
                        new_args = Some(args[..i].to_vec());
                    }
                    if let Some(ref mut v) = new_args { v.push(na); }
                }
                if new_head.is_some() || new_args.is_some() {
                    let h = match new_head { Some(h) => h, None => self.a.put(head)? };
                    let a = new_args.as_deref().unwrap_or(&args);
                    self.a.apply(h, a)?
                } else if let Global(id, _) = head {
                    self.written_out_call(x, id, args.len(), value, d)?
                } else {
                    x
                }
            }
            Global(id, _) => self.written_out_call(x, id, 0, value, d)?,
            node => {
                let mapped = node.map(|y, _| self.written_out_in(y, value, d + 1, memo))?;
                let inside = self.a.put(mapped)?;
                if inside != x { inside } else { x }
            }
        };
        memo.insert(x, out);
        Ok(out)
    }

    fn written_out_call(&mut self, x: E, id: u32, arity: usize, value: E, d: usize) -> Result<E> {
        let Some(&Some(body)) = self.module.definitions.get(id as usize) else { return Ok(x) };
        // An under-saturated function definition always reduces to a `Lam`, which cannot wait for `value`.
        {
            let db = self.module.db.borrow();
            let mut cur = body;
            let mut lams = 0usize;
            while lams <= arity && let Some(node) = db.view(cur) && node.tag == k1_arena::Tag::Lam {
                cur = node.children().nth(1).unwrap();
                lams += 1;
            }
            if lams > arity { return Ok(x) }
        }
        let inside = self.a.whnf(self.module, x, d)?;
        if inside == x { return Ok(x) }
        if !matches!(self.a.head_of(inside), Rec(..) | ElimNat(..) | Fst(_) | Snd(_)) {
            return Ok(x);
        }
        let inside = self.a.beta_inside(inside, &mut HashMap::default(), d)?;
        // If an argument shows the choice, the call can stay.
        if self.waits_for(inside, value, d)? && !self.chooses_by(x, value, d)? {
            return self.a.with_calls(self.module, inside, x, d)
        }
        Ok(x)
    }

    /// Put variables in the place of the values that are none, and new entries
    /// after them for what mentions these. `always` is for a value that needs a
    /// variable even if nothing does. Returns the values, and the goal.
    #[allow(clippy::type_complexity)]
    pub(super) fn bind_values(&mut self, values: &[(E, E)], equation: Option<s::Name>, goal: E, follow: bool, always: bool, d: usize)
        -> Result<Option<(Vec<(E, E)>, E, Bound)>>
    {
        let outer = self.ctx.len();
        let mut new = vec![];
        for &(x, ty) in values {
            if !matches!(self.a.get(x), Var(_)) { new.push((self.settled(x)?, self.a.zonk(ty)?)); }
        }
        if new.is_empty() { return Ok(None) }
        let mut bound = Bound { args: new.iter().map(|x| x.0).collect(), outer, moves: self.moved.len(), children: None, equations: self.equations.len(), arms: self.arms.len(), written: false };
        let mut goal = self.a.zonk(goal)?;
        if follow {
            let before = goal;
            for &(value, _) in &new { goal = self.written_out(goal, value, d)?; }
            bound.written = goal != before;
        }
        // Each value and its type, after the variables for those before.
        for (i, x) in new.iter_mut().enumerate() { *x = (self.a.shift(x.0, i as u32)?, self.a.shift(x.1, i as u32)?); }
        let n = new.len();
        let mut found = vec![];
        let shown = if follow { self.through(goal, &new, d)? } else { self.a.shift(goal, n as u32)? };
        // What each value is. In a proof an arm needs that also without a name, for
        // the facts that come later. With one constructor there is no case to know.
        let mut knows = vec![];
        for (i, &(_, ty)) in new.iter().enumerate() {
            let known = self.proving && {
                let ty = self.a.whnf(self.module, ty, d)?;
                matches!(self.a.head_of(ty), Global(id, _) if self.module.families.get(&id).is_some_and(|f| f.constructor_count() > 1)) || ty == E::NAT
            };
            knows.push(known || i == 0 && equation.is_some());
        }
        let mut needed = always || knows.contains(&true);
        for v in 0..n as u32 { needed = needed || self.a.depends_on(shown, v, d)?; }
        if follow {
            for i in 0..outer {
                // A call of the function itself passes what its parameters ask
                // for, and those are about the value as it was written.
                if self.ctx[i].0.is_none() && self.children.iter().any(|c| c.ih == i) { continue }
                let ty = self.a.zonk(self.ctx[i].1)?;
                let ty = self.a.shift(ty, (outer - i) as u32)?;
                let ty = self.through(ty, &new, d)?;
                let mut follows = false;
                for v in 0..n as u32 { follows = follows || self.a.depends_on(ty, v, d)?; }
                for &(j, _) in &found { follows = follows || self.a.depends_on(ty, (outer + n - 1 - j) as u32, d)?; }
                if follows { found.push((i, ty)); }
            }
        }
        if !needed && found.is_empty() { return Ok(None) }
        for &(_, ty) in &new { self.ctx.push((None, ty)); }
        let mut map = HashMap::default();
        for &(i, ty) in &found {
            let here = self.ctx.len();
            let ty = self.a.transport(ty, outer + n, here, &map)?;
            for x in map.values_mut() { *x = self.a.shift(*x, 1)?; }
            if self.facts.contains(&i) { self.facts.push(here); }
            self.moved.push((i, here));
            self.ctx.push((self.ctx[i].0, ty));
            if self.module.record_info && let Some(sym) = self.ctx[i].0 {
                self.inherit_ctx_span(i, here, sym);
            }
            map.insert(i, self.a.put(Var(0))?);
            bound.args.push(self.a.put(Var((outer - 1 - i) as u32))?);
        }
        if !found.is_empty() {
            bound.children = Some(self.children.clone());
            for &(old, now) in &self.moved[bound.moves..] {
                for c in self.children.iter_mut() {
                    if c.field == old { c.field = now }
                    if c.ih == old { c.ih = now }
                }
            }
        }
        let mut goal = self.a.transport(shown, outer + n, self.ctx.len(), &map)?;
        for (i, &(x, ty)) in (0u32..).zip(&new) {
            if !knows[i as usize] { continue }
            let name = equation.filter(|_| i == 0);
            let by = (self.ctx.len() - outer) as u32;
            let own = self.a.put(Refl(ty, x))?;
            let own = self.a.instantiate(own, &bound.args[..i as usize])?;
            let (x, ty) = (self.a.shift(x, by - i)?, self.a.shift(ty, by - i)?);
            let v = self.a.put(Var(by - 1 - i))?;
            let says = self.a.put(Id(ty, x, v))?;
            self.arms.push((self.ctx.len(), name.is_none()));
            self.ctx.push((name.map(|n| n.kind), says));
            if self.module.record_info && let Some(n) = name {
                self.bind_ctx_span(self.ctx.len() - 1, n.kind, n.span);
            }
            self.equations.extend(name.map(|n| n.kind));
            bound.args.push(own);
            goal = self.a.shift(goal, 1)?;
        }
        let (by, mut at) = ((self.ctx.len() - outer) as u32, 0);
        let mut out = vec![];
        for &(x, ty) in values {
            let ty = self.a.shift(ty, by)?;
            out.push((if matches!(self.a.get(x), Var(_)) { self.a.shift(x, by)? } else { at += 1; self.a.put(Var(by - at))? }, ty));
        }
        Ok(Some((out, goal, bound)))
    }

    /// A term where each value has its variable. The first value is outermost.
    fn through(&mut self, mut x: E, values: &[(E, E)], d: usize) -> Result<E> {
        let outer = self.ctx.len();
        for &value in values {
            x = self.with_variable(x, value, d)?;
            self.ctx.push((None, value.1));
        }
        self.ctx.truncate(outer);
        Ok(x)
    }

    /// `h` in an arm of `match h: x { … }`, where `C = C` is wanted for its
    /// `x = C`. That is what became of `x = C` in the facts around the match.
    pub(super) fn settled_equation(&mut self, h: SymId, t: E, d: usize) -> Result<Option<E>> {
        if self.visible(h).is_some() { return Ok(None) }
        let Some((i, says)) = self.local(h) else { return Ok(None) };
        let says = self.a.shift(says, i as u32 + 1)?;
        let (says, wanted) = (self.a.zonk(says)?, self.a.whnf(self.module, t, d)?);
        let wanted = self.a.zonk(wanted)?;
        let (Id(_, x, value), Id(ty, a, b)) = (self.a.get(says), self.a.get(wanted)) else { return Ok(None) };
        if self.a.alike(x, value)? || self.tried(|el| { el.equate(a, value)?; el.equate(b, value) })?.is_err() { return Ok(None) }
        Ok(Some(self.a.put(Refl(ty, a))?))
    }

    /// The match on the values themselves.
    pub(super) fn unbind_values(&mut self, x: Result<E>, bound: Bound) -> Result<E> {
        if let Some(children) = bound.children { *self.children = children; }
        let x = x?;
        self.ctx.truncate(bound.outer);
        self.equations.truncate(bound.equations);
        self.arms.truncate(bound.arms);
        self.moved.truncate(bound.moves);
        self.facts.retain(|&i| i < bound.outer);
        self.a.instantiate(x, &bound.args)
    }
}
