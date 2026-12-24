//! `f * g` for functions is `λ x => f(x) * g(x)`, and `g ∘ f` is
//! `λ x => g(f(x))`. Nothing of the operator stays in the term, so a goal says
//! `f(y) * g(y)` and `ring` reads that as before. See
//! `docs/language/calls-and-bundles-design.md`.
use super::*;

impl Elab<'_, '_> {
    /// Whether this is a function, as far as the types of its names tell. This
    /// elaborates no arguments, so nested operators don't cost more than once.
    /// A name for a function type, as `fn Signal → Sort { Nat → Rat }`, is a
    /// type of its own and doesn't count.
    fn is_function(&mut self, i: Index, d: usize) -> bool {
        // In a long sum, each operator would ask again about all before it.
        if self.values.remove(&i) { return false }
        let found = self.gives_function(i, d);
        if !found { self.values.insert(i); }
        found
    }

    fn gives_function(&mut self, i: Index, d: usize) -> bool {
        if let Some(notation::Written::Power(x, _)) = self.notated(i) { return self.is_function(x, d) }
        match &self.ast[i].kind {
            X::Group(x) | X::Unary(s::Unary::Neg, x) => self.is_function(*x, d),
            X::Lambda(..) | X::Binary(Binary::Compose, ..) => true,
            X::Binary(Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Rem, a, b) => self.is_function(*a, d) || self.is_function(*b, d),
            X::Path(_) | X::Project(..) => self.takes_more(i, 0, d),
            X::Call(h, args) if args.iter().all(|a| a.kind.name.is_none()) => {
                let mut h = *h;
                while let X::Group(x) | X::Generic(x, ..) = self.ast[h].kind { h = x; }
                matches!(self.ast[h].kind, X::Path(_) | X::Project(..)) && self.takes_more(h, args.len(), d)
            }
            _ => false,
        }
    }

    /// Whether nothing in a function tells what it takes.
    pub(super) fn awaits_type(&mut self, i: Index, d: usize) -> bool {
        if let Some(notation::Written::Power(x, _)) = self.notated(i) { return self.awaits_type(x, d) }
        match &self.ast[i].kind {
            X::Group(x) | X::Unary(s::Unary::Neg, x) => self.awaits_type(*x, d),
            X::Lambda(ps, _) => ps.iter().any(|p| matches!(self.ast[p.kind.ty].kind, X::Hole(None))),
            X::Binary(Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Rem, a, b) =>
                [*a, *b].into_iter().all(|x| !self.is_function(x, d) || self.awaits_type(x, d)),
            _ => false,
        }
    }

    /// Whether a name is a function still, after so many written arguments.
    fn takes_more(&mut self, i: Index, args: usize, d: usize) -> bool {
        // Only the answer comes out.
        self.peeked(|el| Ok(el.type_after(i, args, d).is_some())).unwrap_or(false)
    }

    fn type_after(&mut self, i: Index, mut args: usize, d: usize) -> Option<E> {
        let ty = match &self.ast[i].kind {
            X::Path(p) => {
                let local = if let [name] = p.as_slice() {
                    self.lets.iter().rev().find(|l| l.0 == Some(name.kind)).map(|l| l.3).or_else(|| self.local(name.kind).map(|l| l.1))
                } else { None };
                match local {
                    Some(ty) => ty,
                    None => {
                        if let [name] = p.as_slice() && self.function.is_some_and(|(h, _)| h.name.kind == name.kind) { return None }
                        let id = self.module.lookup(&p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"))?;
                        let hidden = self.module.modes.get(&id).map_or(0, |ps| ps.iter().filter(|p| p.mode != Mode::Explicit).count());
                        args += hidden;
                        self.global(id, None).ok()?.1
                    }
                }
            }
            // `K.pow`, or a field of a value.
            X::Project(obj, _) if matches!(self.ast[super::strip_groups(self.ast, *obj)].kind, X::Path(_)) =>
                self.infer_open(i, d).ok()?.1,
            _ => return None,
        };
        let mut ty = self.a.solved(ty);
        for _ in 0..args {
            let Pi(_, rest) = self.a.get(ty) else { return None };
            ty = self.a.solved(rest);
        }
        matches!(self.a.get(ty), Pi(..)).then_some(ty)
    }

    /// An operator where one side is a function. The other one is a function of
    /// the same type, or a value of the type that it gives.
    pub(super) fn pointwise(&mut self, symbol: &'static str, sides: [Index; 2], expected: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        let functions = sides.map(|i| self.is_function(i, d));
        if functions == [false, false] { return Ok(None) }
        if symbol.starts_with('<') { return Ok(None) }
        // A lambda without types learns them from the other side, or the goal.
        let open = sides.map(|i| self.awaits_type(i, d));
        let at = usize::from(!functions[0] || functions[1] && open[0] && !open[1]);
        let expected = match expected { Some(t) => Some(self.a.zonk(t)?).filter(|t| matches!(self.a.get(*t), Pi(..))), None => None };
        let (f, ty) = match expected {
            Some(t) if open[at] => (self.check(sides[at], t, d)?, t),
            _ => self.infer(sides[at], d)?,
        };
        let ty = self.a.zonk(ty)?;
        let Pi(dom, cod) = self.a.get(ty) else { return Ok(None) };
        let other = sides[1 - at];
        let constant = !functions[1 - at];
        let g = if !constant { self.check(other, ty, d)? } else {
            if self.a.depends_on(cod, 0, d)? { return Err(tactics::err("the type of this function's values depends on its argument, so one value can't stand for all of them").at(self.ast[other].span)) }
            let value = self.a.sub(cod, E::NAT)?;
            self.check(other, value, d)?
        };
        let mut given = [(f, false), (g, constant)];
        if at == 1 { given.swap(0, 1) }
        self.at_each((dom, cod), given, |el, values, cod| el.operation(symbol, cod, values, sides[1], d)).map(|x| Some((x, ty)))
    }

    /// `λ x => …` over the values at `x`.
    pub(super) fn at_each<const N: usize>(&mut self, (dom, cod): (E, E), given: [(E, bool); N], f: impl FnOnce(&mut Self, [E; N], E) -> Result<E>) -> Result<E> {
        ensure(self.ctx.len() < 63, "telescope too long")?;
        self.points.push(self.ctx.len());
        self.ctx.push((None, dom));
        let result = (|| {
            let x = self.a.put(Var(0))?;
            let mut values = [x; N];
            for (value, (g, constant)) in values.iter_mut().zip(given) {
                let g = self.a.shift(g, 1)?;
                *value = if constant { g } else { let y = self.a.put(App(g, x))?; self.a.beta(y)? };
            }
            f(self, values, cod)
        })();
        self.ctx.pop();
        self.points.pop();
        let body = result?;
        self.a.put(Lam(dom, body))
    }

    /// The operator at a type, for values that are there already.
    fn operation(&mut self, symbol: &'static str, ty: E, values: [E; 2], right: Index, d: usize) -> Result<E> {
        let ty = self.a.zonk(ty)?;
        if let Pi(dom, cod) = self.a.get(ty) {
            return self.at_each((dom, cod), values.map(|v| (v, false)), |el, values, cod| el.operation(symbol, cod, values, right, d))
        }
        self.operate(symbol, ty, values, right, d).map(|x| x.0)
    }

    /// `-f`.
    pub(super) fn negated_function(&mut self, f: E, ty: E, d: usize) -> Result<Option<E>> {
        let Pi(dom, cod) = self.a.get(self.a.solved(ty)) else { return Ok(None) };
        self.at_each((dom, cod), [(f, false)], |el, [x], cod| Ok(el.negation(x, cod, d)?.0)).map(Some)
    }

    /// `g ∘ f`.
    pub(super) fn composed(&mut self, g: Index, f: Index, d: usize) -> Result<(E, E)> {
        let (g, outer) = self.infer(g, d)?;
        let outer = self.a.whnf(self.module, outer, d)?;
        let Pi(middle, end) = self.a.get(outer) else { return Err("`∘` goes between two functions".into()) };
        ensure(!self.a.depends_on(end, 0, d)?, "the first function of `∘` has a dependent type")?;
        let end = self.a.sub(end, E::NAT)?;
        let (f, inner) = self.infer(f, d)?;
        let inner = self.a.whnf(self.module, inner, d)?;
        let Pi(dom, given) = self.a.get(inner) else { return Err("`∘` goes between two functions".into()) };
        ensure(!self.a.depends_on(given, 0, d)?, "the second function of `∘` has a dependent type")?;
        let given = self.a.sub(given, E::NAT)?;
        self.a.attempt(self.module, given, middle, true).map_err(|e| self.mismatch(e, middle, given))?;
        let end = self.a.shift(end, 1)?;
        let x = self.at_each((dom, end), [(f, false)], |el, [y], _| {
            let g = el.a.shift(g, 1)?;
            let z = el.a.put(App(g, y))?;
            el.a.beta(z)
        })?;
        Ok((x, self.a.put(Pi(dom, end))?))
    }
}
