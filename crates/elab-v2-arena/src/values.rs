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
    /// Whether the goal has a call written out, for the arms to go on with.
    pub written: bool,
}

impl Arena {
    /// What the evaluation of `x` waits for, and so on inside that.
    fn waits_for(&mut self, module: &Module, mut x: E, value: E) -> Result<bool> {
        loop {
            self.tick(0)?;
            let (head, args) = self.head_args(x);
            x = match head {
                Rec(id, _) => match Self::major(module, id).and_then(|at| args.get(at)) { Some(&x) => x, None => return Ok(false) },
                ElimNat(_, _, _, n) => n,
                Fst(p) | Snd(p) => p,
                _ => return Ok(false),
            };
            if self.alike_with_universes(x, value)? { return Ok(true) }
        }
    }
}

impl Arena {
    /// `inside` is what the call `x` does. Where that goes on with a part of
    /// an argument, as `f(k)` in `f(Succ(k))`, say so with a call as well.
    fn with_calls(&mut self, module: &Module, mut inside: E, x: E, d: usize) -> Result<E> {
        let (head, args) = self.head_args(x);
        let head = self.put(head)?;
        for (i, &arg) in args.iter().enumerate() {
            let parts = match self.head_args(arg) {
                (Succ(k), _) => vec![k],
                (Global(id, _), parts) if module.built_by(id).is_some() => parts,
                _ => continue,
            };
            for part in parts {
                let mut args = args.clone();
                args[i] = part;
                let call = self.apply(head, &args)?;
                let does = self.unfold(module, call)?;
                if !matches!(self.head_of(does), Rec(..) | ElimNat(..)) { continue }
                let found = self.abstracted(inside, does)?;
                if self.depends_on(found, 0, d)? { inside = self.sub(found, call)?; }
            }
        }
        Ok(inside)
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
    fn with_variable(&mut self, x: E, (value, ty): (E, E), d: usize) -> Result<E> {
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
        self.a.tick(d)?;
        let inside = match self.a.get(x) {
            // Under a binder the value would be another term.
            Lam(..) | Pi(..) | Sigma(..) => return Ok(x),
            node => { let node = node.map(|y, _| self.written_out(y, value, d + 1))?; self.a.put(node)? }
        };
        if inside != x { return Ok(inside) }
        if let (Global(id, _), _) = self.a.head_args(x) && matches!(self.module.definitions.get(id as usize), Some(Some(_))) {
            let inside = self.a.whnf(self.module, x, d)?;
            // If an argument shows the choice, the call can stay.
            if inside != x && self.a.waits_for(self.module, inside, value)? && !self.chooses_by(x, value, d)? {
                return self.a.with_calls(self.module, inside, x, d)
            }
        }
        Ok(x)
    }

    /// Put variables in the place of the values that are none, and new entries
    /// after them for what mentions these. `always` is for a value that needs a
    /// variable even if nothing does. Returns the values, and the goal.
    #[allow(clippy::type_complexity)]
    pub(super) fn bind_values(&mut self, values: &[(E, E)], equation: Option<SymId>, goal: E, follow: bool, always: bool, d: usize)
        -> Result<Option<(Vec<(E, E)>, E, Bound)>>
    {
        let outer = self.ctx.len();
        let mut new = vec![];
        for &(x, ty) in values {
            if !matches!(self.a.get(x), Var(_)) { new.push((self.settled(x)?, self.a.zonk(ty)?)); }
        }
        if new.is_empty() { return Ok(None) }
        let mut bound = Bound { args: new.iter().map(|x| x.0).collect(), outer, moves: self.moved.len(), children: None, equations: self.equations.len(), written: false };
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
        let mut needed = always || equation.is_some();
        for v in 0..n as u32 { needed = needed || self.a.depends_on(shown, v, d)?; }
        if follow {
            for i in 0..outer {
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
        if let Some(name) = equation {
            let (value, ty) = new[0];
            let by = (self.ctx.len() - outer) as u32;
            let (x, ty) = (self.a.shift(value, by)?, self.a.shift(ty, by)?);
            let v = self.a.put(Var(by - 1))?;
            let says = self.a.put(Id(ty, x, v))?;
            self.ctx.push((Some(name), says));
            self.equations.push(name);
            bound.args.push(self.a.put(Refl(new[0].1, value))?);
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
        self.moved.truncate(bound.moves);
        self.facts.retain(|&i| i < bound.outer);
        self.a.instantiate(x, &bound.args)
    }
}
