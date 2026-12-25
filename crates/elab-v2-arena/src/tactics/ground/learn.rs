//! What a fact means, and what to ask next.
use super::*;

/// How much farther away the inside of a function is that isn't listed.
const UNLISTED: usize = 4;

/// Two values of one constructor.
pub(super) struct Parts {
    /// The constructor with its parameters.
    pub head: Local,
    pub left: Vec<Local>,
    pub right: Vec<Local>,
    /// The type of each field that differs, if both sides agree on it.
    pub types: Vec<Option<Local>>,
    /// Which constructor, or None for a pair and for a successor.
    ctor: Option<usize>,
}

pub(super) enum Compared { Different, Parts(Parts), Unknown }

/// An inductive type at its parameters.
pub(super) struct Shape { pub family: u32, levels: u32, pub params: Vec<Local>, pub constructors: usize }

/// A value, the binders for its parts with their types, and how many of them
/// are fields.
type Built = (Local, Vec<(Local, Local)>, usize);

/// A term that the search for a place for an equation is in.
struct Walked {
    term: Local,
    /// How much there is left to do after it.
    rest: usize,
    /// The innermost guard around it, and how many guards there were before it.
    around: usize,
    guards: usize,
    /// Whether it is in a use of a theorem, where only equations count.
    theorem: bool,
    /// The outermost guard that kept something in it.
    kept_by: usize,
}

impl Ground<'_, '_, '_> {
    // Types.

    /// The inductive type that a type is, if its values can be told apart.
    pub(super) fn inductive(&self, ty: Local) -> Option<Shape> {
        if matches!(self.el.a.get(ty), N::Nat) { return Some(Shape { family: u32::MAX, levels: 0, params: vec![], constructors: 2 }) }
        let (N::Global(family, levels), params) = self.el.a.head_args(ty) else { return None };
        let f = self.el.module.families.get(&family)?;
        if !f.is_plain() || params.len() != f.params.len().max(self.el.module.modes.get(&family).map_or(0, Vec::len)) { return None }
        Some(Shape { family, levels, params, constructors: f.count() })
    }

    pub(super) fn shape(&self, ty: Local) -> Result<Shape> { self.inductive(ty).ok_or_else(|| err("ground: not an inductive type")) }

    pub(super) fn constructor(&mut self, ctor: u32, ty: Local) -> Result<Local> {
        let N::Global(_, levels) = self.el.a.head_of(ty) else { return Err(err("ground: constructor")) };
        self.el.a.put(N::Global(ctor, levels))
    }

    pub(super) fn constructor_type(&mut self, ctor: u32, ty: Local, params: &[Local]) -> Result<Local> {
        let N::Global(_, levels) = self.el.a.head_of(ty) else { return Err(err("ground: constructor")) };
        let t = self.el.a.fields(self.el.module, ctor, levels, params)?;
        self.copy(t)
    }

    /// A value of one constructor with new variables, and the binders that a
    /// minor premise has for it: its fields, whose number comes last, then the
    /// recursive results, of type `ih`.
    pub(super) fn fields(&mut self, shape: &Shape, ctor: usize, of: Option<(Local, Local)>, mut ih: impl FnMut(&mut Self, Local) -> Result<Local>)
        -> Result<Built> {
        // The fields of one value are the same variables in every branch.
        let new = |g: &mut Self, at: usize, field: Local| match of {
            Some((term, ty)) => g.assume((term, ctor, at, field), Some(ty)),
            None => g.variable(field),
        };
        let mut binders = vec![];
        if shape.family == u32::MAX {
            if ctor == 0 { return Ok((self.el.a.put(N::Lit(0))?, binders, 0)) }
            let nat = self.el.a.put(N::Nat)?;
            let k = new(self, 0, nat)?;
            binders.push((k, nat));
            let ty = ih(self, k)?;
            let y = new(self, binders.len(), ty)?;
            binders.push((y, ty));
            return Ok((self.el.a.put(N::Succ(k))?, binders, 1));
        }
        let f = &self.el.module.families[&shape.family];
        let id = f.nth(ctor);
        let (count, children) = f.contents(ctor);
        let mut ty = self.el.a.fields(self.el.module, id, shape.levels, &shape.params)?;
        for _ in 0..count {
            let N::Pi(field, _) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
            let field = self.copy(field)?;
            let field = self.value(field)?;
            let x = new(self, binders.len(), field)?;
            let N::Pi(_, rest) = self.el.a.get(ty) else { unreachable!() };
            ty = self.el.a.sub(rest, x)?;
            binders.push((x, field));
        }
        let c = self.el.a.put(N::Global(id, shape.levels))?;
        let c = self.el.a.apply(c, &shape.params)?;
        let args: Vec<_> = binders.iter().map(|b| b.0).collect();
        let value = self.el.a.apply(c, &args)?;
        for at in children {
            let ty = ih(self, args[at])?;
            let y = new(self, binders.len(), ty)?;
            binders.push((y, ty));
        }
        Ok((value, binders, count))
    }

    /// The function that takes a value apart.
    pub(super) fn recursor(&mut self, shape: &Shape, level: u32, motive: Local, minors: &[Local]) -> Result<Local> {
        if shape.family == u32::MAX {
            let nat = self.el.a.put(N::Nat)?;
            let x = self.el.a.put(N::Var(0))?;
            let f = self.el.a.put(N::ElimNat(motive, minors[0], minors[1], x))?;
            return self.el.a.put(N::Lam(nat, f));
        }
        let rec = self.el.module.families[&shape.family].rec;
        let rec = self.el.a.levels.rec(rec, shape.levels, level)?;
        let rec = self.el.a.put(rec)?;
        let f = self.el.a.apply(rec, &shape.params)?;
        let f = self.el.a.put(N::App(f, motive))?;
        self.el.a.apply(f, minors)
    }

    pub(super) fn is_order(&self, ty: Local) -> bool {
        match self.el.a.get(ty) {
            N::Id(t, ..) => matches!(self.el.a.get(t), N::Nat),
            N::App(..) => matches!(self.el.a.head_of(ty), N::Global(id, _) if matches!(self.known.get(&id), Some(Known::Le | Known::Lt))),
            _ => false,
        }
    }

    /// Whether a type says something, as opposed to holding data.
    pub(super) fn claims(&mut self, ty: Local) -> Result<bool> {
        if let Some(&b) = self.claims.get(&ty) { return Ok(b) }
        self.claims.insert(ty, false);
        let t = self.value(ty)?;
        let t = self.exposed(t)?;
        let t = self.value(t)?;
        let b = match self.el.a.get(t) {
            N::Id(..) | N::Empty(_) | N::Unit(_) => true,
            N::Pi(a, b) => {
                let x = self.place(a)?;
                let b = self.el.a.sub(b, x)?;
                self.claims(b)?
            }
            N::Sigma(a, b) => {
                let x = self.place(a)?;
                let b = self.el.a.sub(b, x)?;
                self.claims(a)? || self.claims(b)?
            }
            N::Meta(_) => true,
            _ if self.is_order(t) => true,
            _ if self.is_word(t) => false,
            _ => match self.el.a.head_of(t) {
                N::Rec(..) | N::ElimNat(..) | N::Meta(_) => true,
                N::Global(id, _) if self.el.module.families.get(&id).is_some_and(|f| f.has_index()) => true,
                _ if self.inductive(t).is_some_and(|s| s.constructors == 0) => true,
                _ => self.structure(t)?.is_some_and(|s| s.2 > 0) || !self.alternatives(t)?.is_empty() || self.existence(t)?.is_some(),
            },
        };
        self.claims.insert(ty, b);
        self.claims.insert(t, b);
        Ok(b)
    }

    /// A type that nothing is known of, such as `A: Type`. It counts as a claim, since `P: Type`
    /// is often one, but in `∃ x: A, P(x)` it isn't.
    pub(super) fn may_be_data(&self, ty: Local) -> bool { matches!(self.el.a.head_of(ty), N::Meta(_)) }

    /// A type with one constructor, all of whose fields are claims.
    pub(super) fn structure(&mut self, ty: Local) -> Result<Option<(u32, Vec<Local>, usize)>> {
        let Some(shape) = self.inductive(ty) else { return Ok(None) };
        if shape.family == u32::MAX || shape.constructors != 1 { return Ok(None) }
        let f = &self.el.module.families[&shape.family];
        let (id, (count, children), class) = (f.nth(0), f.contents(0), f.class);
        if class || !children.is_empty() { return Ok(None) }
        let mut t = self.constructor_type(id, ty, &shape.params)?;
        for _ in 0..count {
            let N::Pi(a, b) = self.el.a.get(t) else { return Ok(None) };
            if !self.claims(a)? || self.may_be_data(a) && !self.el.a.is_closed(b) && self.el.a.depends_on(b, 0, 0)? { return Ok(None) }
            let x = self.place(a)?;
            t = self.el.a.sub(b, x)?;
        }
        Ok(Some((id, shape.params, count)))
    }

    /// The constructors of a disjunction, each with its one field.
    pub(super) fn alternatives(&mut self, ty: Local) -> Result<Vec<(u32, Vec<Local>, Local)>> {
        let Some(shape) = self.inductive(ty) else { return Ok(vec![]) };
        if shape.family == u32::MAX || shape.constructors < 2 { return Ok(vec![]) }
        let mut all = vec![];
        for i in 0..shape.constructors {
            let f = &self.el.module.families[&shape.family];
            let (id, (count, children)) = (f.nth(i), f.contents(i));
            if count != 1 || !children.is_empty() { return Ok(vec![]) }
            let t = self.constructor_type(id, ty, &shape.params)?;
            let N::Pi(field, _) = self.el.a.get(t) else { return Ok(vec![]) };
            if !self.claims(field)? { return Ok(vec![]) }
            all.push((id, shape.params.clone(), field));
        }
        Ok(all)
    }

    // Values.

    fn number(&self, x: Local) -> bool { matches!(self.el.a.get(x), N::Lit(_) | N::Big(_) | N::Zero) }

    pub(super) fn is_word(&self, ty: Local) -> bool {
        matches!(self.el.a.head_of(ty), N::Global(id, _) if self.el.module.known("BitVec") == Some(id))
    }

    /// The fields of a record's value, if there is more to it than its name.
    pub(super) fn unpacked(&mut self, ty: Local, x: Local) -> Result<Option<Local>> {
        let Some(shape) = self.inductive(ty) else { return Ok(None) };
        let Some(f) = self.el.module.families.get(&shape.family).filter(|f| f.eta && !f.class) else { return Ok(None) };
        let (ctor, (count, _)) = (f.nth(0), f.contents(0));
        if matches!(self.el.a.head_of(x), N::Global(id, _) if id == ctor) { return Ok(Some(x)) }
        let mut args = shape.params.clone();
        for i in 0..count {
            let g = self.el.a.put(N::Global(shape.family + 2 + i as u32, shape.levels))?;
            let g = self.el.a.apply(g, &shape.params)?;
            let g = self.el.a.put(N::App(g, x))?;
            args.push(self.value(g)?);
        }
        let c = self.el.a.put(N::Global(ctor, shape.levels))?;
        self.el.a.apply(c, &args).map(Some)
    }

    /// Compare two values by their constructors.
    pub(super) fn compare(&mut self, ty: Local, x: Local, y: Local) -> Result<Compared> {
        if let (N::Pair(_, a, b), N::Pair(_, c, d)) = (self.el.a.get(x), self.el.a.get(y)) {
            let N::Sigma(s, t) = self.el.a.get(ty) else { return Ok(Compared::Unknown) };
            let second = if self.el.a.depends_on(t, 0, 0)? { None } else { Some(self.el.a.sub(t, a)?) };
            // Nothing applies a pair's constructor, so only learn from this.
            return Ok(Compared::Parts(Parts { head: ty, left: vec![a, b], right: vec![c, d], types: vec![Some(s), second], ctor: None }));
        }
        if matches!(self.el.a.get(ty), N::Nat) {
            let (m, n) = (self.el.a.get(x), self.el.a.get(y));
            return Ok(match (m, n) {
                _ if self.number(x) && self.number(y) => Compared::Different,
                (N::Lit(0), N::Succ(_)) | (N::Succ(_), N::Lit(0)) => Compared::Different,
                (N::Succ(a), N::Succ(b)) => self.successor(ty, a, b)?,
                (N::Succ(a), _) if self.number(y) => { let b = self.el.a.pred(n)?; self.successor(ty, a, b)? }
                (_, N::Succ(b)) if self.number(x) => { let a = self.el.a.pred(m)?; self.successor(ty, a, b)? }
                _ => Compared::Unknown,
            });
        }
        if self.is_word(ty) {
            if self.is_open(x)? || self.is_open(y)? { return Ok(Compared::Unknown) }
            return Ok(match self.tested(ty, x, y)? {
                Some(t) if t == self.truth[0] => Compared::Different,
                _ => Compared::Unknown,
            });
        }
        let Some(shape) = self.inductive(ty) else { return Ok(Compared::Unknown) };
        let ((N::Global(c, _), left), (N::Global(e, _), right)) = (self.el.a.head_args(x), self.el.a.head_args(y)) else { return Ok(Compared::Unknown) };
        let f = &self.el.module.families[&shape.family];
        if !f.has_constructor(c) || !f.has_constructor(e) { return Ok(Compared::Unknown) }
        if c != e { return Ok(Compared::Different) }
        let n = shape.params.len();
        if left.len() != right.len() || left.len() < n { return Ok(Compared::Unknown) }
        let ctor = (c - f.nth(0)) as usize;
        let (left, right) = (left[n..].to_vec(), right[n..].to_vec());
        let head = self.el.a.put(N::Global(c, shape.levels))?;
        let head = self.el.a.apply(head, &shape.params)?;
        let mut types = vec![];
        let mut t = self.constructor_type(c, ty, &shape.params)?;
        for &a in &left {
            let N::Pi(field, rest) = self.el.a.get(t) else { return Err(err("ground: field type")) };
            types.push(if self.el.a.is_closed(field) { Some(self.value(field)?) } else { None });
            t = if self.el.a.depends_on(rest, 0, 0)? {
                // Later types that mention this field stay out of reach.
                let known = left.iter().zip(&right).take(types.len()).all(|(a, b)| a == b);
                if known { self.el.a.sub(rest, a)? } else { return Ok(Compared::Unknown) }
            } else { self.el.a.sub(rest, a)? };
        }
        Ok(Compared::Parts(Parts { head, left, right, types, ctor: Some(ctor) }))
    }

    fn successor(&mut self, nat: Local, a: Local, b: Local) -> Result<Compared> {
        let zero = self.el.a.put(N::Var(0))?;
        let next = self.el.a.put(N::Succ(zero))?;
        let head = self.el.a.put(N::Lam(nat, next))?;
        Ok(Compared::Parts(Parts { head, left: vec![a], right: vec![b], types: vec![Some(nat)], ctor: None }))
    }

    /// `beq(x, y)` for two known words.
    fn tested(&mut self, ty: Local, x: Local, y: Local) -> Result<Option<Local>> {
        let Some(test) = self.test_for(ty)? else { return Ok(None) };
        let t = self.beq(ty, test, x, y)?;
        self.value(t).map(Some)
    }

    pub(super) fn beq(&mut self, ty: Local, test: Local, x: Local, y: Local) -> Result<Local> {
        let id = self.named(Known::Beq).ok_or_else(|| err("ground: no `beq`"))?;
        let f = self.global_for(id, ty)?;
        self.el.a.apply(f, &[ty, test, x, y])
    }

    pub(super) fn test_for(&mut self, ty: Local) -> Result<Option<Local>> {
        let Some(class) = self.el.module.known("DecidableEq") else { return Ok(None) };
        self.instance(class, &[ty])
    }

    fn instance(&mut self, class: u32, args: &[Local]) -> Result<Option<Local>> {
        let c = self.global_for(class, args[0])?;
        let goal = self.el.a.apply(c, args)?;
        let (ctx, locals) = (std::mem::take(self.el.ctx), std::mem::take(&mut self.el.locals));
        let found = self.el.algebra_instance(goal);
        (*self.el.ctx, self.el.locals) = (ctx, locals);
        let Ok(found) = found else { return Ok(None) };
        let found = self.el.a.zonk(found)?;
        self.copy(found).map(Some)
    }

    /// The proof that a test for equality is one.
    pub(super) fn law(&mut self, ty: Local, test: Local) -> Result<Option<Local>> {
        if !self.el.a.is_closed(ty) || !self.el.a.is_closed(test) { return Ok(None) }
        if let Some(&l) = self.lawful.get(&(ty, test)) { return Ok(l) }
        for x in self.context.clone() {
            let N::Meta(m) = self.el.a.get(x) else { continue };
            let t = self.el.a.meta_type(m);
            let (N::Global(class, _), args) = self.el.a.head_args(t) else { continue };
            if self.el.module.known("LawfulEq") != Some(class) { continue }
            let args = args.into_iter().map(|x| self.value(x)).collect::<Result<Vec<_>>>()?;
            if args == [ty, test] { self.lawful.insert((ty, test), Some(x)); return Ok(Some(x)) }
        }
        let law = match self.el.module.known("LawfulEq") {
            Some(class) => self.instance(class, &[ty, test])?,
            None => None,
        };
        self.lawful.insert((ty, test), law);
        Ok(law)
    }

    fn law_field(&mut self, name: &str, ty: Local, test: Local, args: &[Local]) -> Result<Option<Local>> {
        let Some(law) = self.law(ty, test)? else { return Ok(None) };
        let class = self.el.module.known("LawfulEq").unwrap();
        let at = self.el.module.families[&class].projections.iter().position(|p| p == name).ok_or_else(|| err("ground: LawfulEq"))?;
        let f = self.global_for(class + 2 + at as u32, ty)?;
        let f = self.el.a.apply(f, &[ty, test, law])?;
        self.el.a.apply(f, args).map(Some)
    }

    // Consequences of equations between values.

    /// Empty, from a proof that two different constructors are equal.
    fn clash(&mut self, ty: Local, x: Local, y: Local, proof: Local) -> Result<Option<Local>> {
        if self.is_word(ty) || self.number(x) && self.number(y) {
            // Both are known, so a test tells them apart.
            if self.is_word(ty) {
                let Some(test) = self.test_for(ty)? else { return Ok(None) };
                let Some(same) = self.law_field("same", ty, test, &[x])? else { return Ok(None) };
                let place = self.place(ty)?;
                let (yes, bit) = (self.truth[1], self.boolean);
                let t = self.beq(ty, test, x, place)?;
                let claim = self.equal(bit, t, yes)?;
                let motive = self.motive(ty, place, x, claim)?;
                let p = self.el.a.put(N::J(motive, same, proof))?;
                return self.call("Ground::differ", &[p]).map(Some);
            }
            let refl = self.el.a.put(N::Refl(self.boolean, self.truth[0]))?;
            return self.call("Ground::apart", &[x, y, proof, refl]).map(Some);
        }
        let shape = self.shape(ty)?;
        let at = match self.el.a.get(x) {
            N::Lit(0) => 0,
            N::Succ(_) => 1,
            _ => { let N::Global(c, _) = self.el.a.head_of(x) else { return Ok(None) }; (c - self.el.module.families[&shape.family].nth(0)) as usize }
        };
        let sort = self.el.a.put(N::Sort(0))?;
        let (unit, empty) = (self.el.a.put(N::Unit(0))?, self.el.a.put(N::Empty(0))?);
        let test = self.by_case(&shape, sort, ty, |_, i, _| Ok(if i == at { unit } else { empty }))?;
        let place = self.place(ty)?;
        let body = self.el.a.put(N::App(test, place))?;
        let path = self.equal(ty, x, place)?;
        let inner = self.el.a.put(N::Lam(path, body))?;
        let motive = self.lambda(ty, place, inner)?;
        let triv = self.el.a.put(N::Triv(0))?;
        self.el.a.put(N::J(motive, triv, proof)).map(Some)
    }

    /// A function of a value that only looks at its constructor and fields.
    fn by_case(&mut self, shape: &Shape, result: Local, ty: Local, mut f: impl FnMut(&mut Self, usize, &[Local]) -> Result<Local>) -> Result<Local> {
        let motive = self.el.a.put(N::Lam(ty, result))?;
        let level = self.level(result)?;
        let mut minors = vec![];
        for i in 0..shape.constructors {
            let (_, binders, _) = self.fields(shape, i, None, |_, _| Ok(result))?;
            let args: Vec<_> = binders.iter().map(|b| b.0).collect();
            let body = f(self, i, &args)?;
            minors.push(self.binding(&binders, body)?);
        }
        self.recursor(shape, level, motive, &minors)
    }

    /// The equations between the fields of equal values.
    fn inject(&mut self, ty: Local, x: Local, p: &Parts, proof: Local, s: &mut State) -> Result<()> {
        for i in 0..p.left.len() {
            let (a, b) = (p.left[i], p.right[i]);
            let Some(field) = p.types[i].filter(|_| a != b) else { continue };
            let place = self.place(ty)?;
            let part = match (self.el.a.get(x), p.ctor) {
                (N::Pair(..), None) => self.el.a.put(if i == 0 { N::Fst(place) } else { N::Snd(place) })?,
                (_, None) => { let shape = self.shape(ty)?; let f = self.by_case(&shape, field, ty, |_, c, xs| Ok(if c == 1 { xs[0] } else { a }))?; self.el.a.put(N::App(f, place))? }
                (_, Some(ctor)) => {
                    let shape = self.shape(ty)?;
                    if self.el.module.families[&shape.family].eta {
                        let f = self.el.a.put(N::Global(shape.family + 2 + i as u32, shape.levels))?;
                        let f = self.el.a.apply(f, &shape.params)?;
                        self.el.a.put(N::App(f, place))?
                    } else {
                        let f = self.by_case(&shape, field, ty, |_, c, xs| Ok(if c == ctor { xs[i] } else { a }))?;
                        self.el.a.put(N::App(f, place))?
                    }
                }
            };
            let claim = self.equal(field, a, part)?;
            let motive = self.motive(ty, place, x, claim)?;
            let refl = self.el.a.put(N::Refl(field, a))?;
            let proof = self.el.a.put(N::J(motive, refl, proof))?;
            s.queue.push_back(Fact { prop: self.equal(field, a, b)?, proof });
        }
        Ok(())
    }

    // Facts.

    /// An equation whose left side is in `x`.
    pub(super) fn redex(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        let mut done = self.walks.start();
        self.next_redex(s, x, &mut done)
    }

    /// The same, if nothing is to be found in the `done` terms, which grow by
    /// what this walk finishes. They only hold for as long as `s` stays as it is.
    pub(super) fn next_redex(&mut self, s: &State, x: Local, done: &mut Seen) -> Result<Option<Equation>> { self.redex_within(s, x, None, done) }

    /// The same for a part of `whole`, where it may have to stay.
    fn redex_within(&mut self, s: &State, x: Local, whole: Option<Local>, done: &mut Seen) -> Result<Option<Equation>> {
        // With the calls around each part in which it may have to stay, and
        // whether one of them is a theorem.
        let mut guards: Vec<(Local, usize)> = whole.map(|w| (w, 0)).into_iter().collect();
        let mut todo = vec![(x, guards.len(), false)];
        // The terms that the walk is in.
        let mut within: Vec<Walked> = vec![];
        // For what was looked at under a guard, the outermost guard that kept something in it.
        let mut guarded: HashMap<(Local, usize), usize> = HashMap::default();
        loop {
            while let Some(w) = within.last() && w.rest == todo.len() {
                // If all that is kept here is kept by a guard inside, the ones around change nothing.
                if !w.theorem && w.kept_by > w.guards { done.insert(w.term); }
                let kept_by = w.kept_by;
                if w.around != 0 { guarded.insert((w.term, w.around), kept_by); }
                within.pop();
                if let Some(outer) = within.last_mut() { outer.kept_by = outer.kept_by.min(kept_by); }
            }
            let Some((x, around, theorem)) = todo.pop() else { break };
            // What has no place for an equation has none under a guard either.
            if done.contains(&x) { continue }
            if around != 0 && let Some(&kept_by) = guarded.get(&(x, around)) {
                if let Some(outer) = within.last_mut() { outer.kept_by = outer.kept_by.min(kept_by); }
                continue
            }
            within.push(Walked { term: x, rest: todo.len(), around, theorem, guards: guards.len(), kept_by: usize::MAX });
            self.el.a.tick(0)?;
            let found = match s.index.get(&x) {
                Some(&i) => Some(s.equations[i]),
                None if theorem => None,
                None => self.law_at(s, x)?,
            };
            if let Some(e) = found {
                let mut at = around;
                while at > 0 {
                    let (call, next) = guards[at - 1];
                    if self.is_fixed(call, x)? { break }
                    at = next;
                }
                if at == 0 { return Ok(Some(e)) }
                if let Some(w) = within.last_mut() { w.kept_by = w.kept_by.min(at); }
            }
            if theorem {
                todo.extend(self.el.a.get(x).children().map(|y| (y, around, true)));
                continue;
            }
            let mut inner = around;
            if self.is_guarded(x)? {
                guards.push((x, around));
                inner = guards.len();
            }
            // Only the value that goes along an equation says something. Its motive can hold others of
            // the same kind, each in many places.
            if let N::J(_, value, _) = self.el.a.get(x) { todo.push((value, inner, false)); continue }
            let theorem = matches!(self.el.a.get(x), N::App(..)) && self.is_opaque(x);
            // An equation is of no use inside a proof in bars.
            todo.extend(self.telling(x)?.map(|y| (y, inner, theorem)));
        }
        Ok(None)
    }

    /// An equation for `x` that isn't one of the facts: a law of the numbers
    /// or tests, or a rule.
    fn law_at(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        if !self.el.a.is_closed(x) { return Ok(None) }
        if let N::App(..) = self.el.a.get(x) {
            let (h, args) = self.el.a.head_args(x);
            if let N::Global(id, _) = h && self.known.get(&id) == Some(&Known::Beq) && let [ty, test, a, b] = args[..] && a == b
                && let Some(proof) = self.law_field("same", ty, test, &[a])?
            {
                return Ok(Some(Equation { ty: self.boolean, left: x, right: self.truth[1], proof }));
            }
            if let N::Global(id, _) = h && self.known.get(&id) == Some(&Known::Plus) && let [a, b] = args[..] {
                let zero = |g: &Self, x| matches!(g.el.a.get(x), N::Zero | N::Lit(0));
                let found = if zero(self, a) { Some((b, "Ground::zero_left")) } else if zero(self, b) { Some((a, "Ground::zero_right")) } else { None };
                if let Some((right, law)) = found {
                    let ty = self.el.a.put(N::Nat)?;
                    return Ok(Some(Equation { ty, left: x, right, proof: self.call(law, &[right])? }));
                }
            }
            // A constant factor comes first.
            if let N::Global(id, _) = h && self.known.get(&id) == Some(&Known::Times) && let [a, b] = args[..] {
                let constant = |g: &Self, x| matches!(g.el.a.get(x), N::Zero | N::Lit(_) | N::Big(_));
                if constant(self, b) && !constant(self, a) {
                    let ty = self.el.a.put(N::Nat)?;
                    let turned = self.operation(Known::Times, &[b, a])?;
                    return Ok(Some(Equation { ty, left: x, right: self.value(turned)?, proof: self.call("Ground::turned", &[a, b])? }));
                }
            }
            // Both compute on the first bit. The second can be the known one.
            if let N::Global(id, _) = h && let Some(k @ (Known::Or | Known::And)) = self.known.get(&id).copied()
                && let [a, b] = args[..] && self.truth.contains(&b)
            {
                let right = if (b == self.truth[1]) == (k == Known::Or) { b } else { a };
                let proof = self.call(if k == Known::Or { "Ground::or_right" } else { "Ground::and_right" }, &[a, b])?;
                return Ok(Some(Equation { ty: self.boolean, left: x, right, proof }));
            }
        }
        if let Some(e) = self.told_value(s, x)? { return Ok(Some(e)) }
        if let Some(e) = self.past_sum(x)? { return Ok(Some(e)) }
        if let Some(e) = self.number_of_word(x)? { return Ok(Some(e)) }
        if let Some(e) = self.word_sum(s, x)? { return Ok(Some(e)) }
        if let Some(e) = self.digits(s, x)? { return Ok(Some(e)) }
        if !self.rules.is_empty() && let Some(e) = self.rule_at(s, x)? { return Ok(Some(e)) }
        Ok(None)
    }

    /// `x` where a match in it waits for `n + 1`, which is `Succ(n)`.
    fn past_sum(&mut self, x: Local) -> Result<Option<Equation>> {
        let Some(sum) = self.waiting(x)? else { return Ok(None) };
        let (N::Global(id, _), args) = self.el.a.head_args(sum) else { return Ok(None) };
        let (Some(Known::Plus), &[a, b]) = (self.known.get(&id), &args[..]) else { return Ok(None) };
        let less = match self.el.a.get(b) {
            N::Lit(n) if n > 0 => self.el.a.put(N::Lit(n - 1))?,
            N::Succ(b) => b,
            _ => return Ok(None),
        };
        let Some(ty) = self.type_of(x)? else { return Ok(None) };
        let nat = self.el.a.put(N::Nat)?;
        let rest = self.operation(Known::Plus, &[a, less])?;
        let more = self.el.a.put(N::Succ(rest))?;
        let path = self.call("Ground::one_more", &[a, less])?;
        let right = self.swapped_along(x, sum, more, nat, path)?;
        if right == x { return Ok(None) }
        let motive = self.motive_of(nat, sum, |g, y, path| { let there = g.swapped_along(x, sum, y, nat, path)?; g.equal(ty, x, there) })?;
        let same = self.el.a.put(N::Refl(ty, x))?;
        Ok(Some(Equation { ty, left: x, right: self.value(right)?, proof: self.el.a.put(N::J(motive, same, path))? }))
    }

    /// `if h: c` for a `c` with a known value. The proof of that is `h`.
    fn told_value(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        let Some(c) = self.told(x)? else { return Ok(None) };
        let e = match s.index.get(&c) { Some(&i) => s.equations[i], None => match self.value_from_parts(s, c)? { Some(e) => e, None => return Ok(None) } };
        let (N::App(call, _), Some(ty)) = (self.el.a.get(x), self.type_of(x)?) else { return Ok(None) };
        let (N::App(f, _), (N::Rec(id, _), _)) = (self.el.a.get(call), self.el.a.head_args(call)) else { return Ok(None) };
        let Some((_, family)) = self.recursion(id) else { return Ok(None) };
        if self.made(family, e.right)?.is_none() { return Ok(None) }
        let motive = self.motive_of(e.ty, c, |g, y, path| {
            let there = g.el.a.apply(f, &[y, path])?;
            g.equal(ty, x, there)
        })?;
        let same = self.el.a.put(N::Refl(ty, x))?;
        let right = self.el.a.apply(f, &[e.right, e.proof])?;
        Ok(Some(Equation { ty, left: x, right: self.value(right)?, proof: self.el.a.put(N::J(motive, same, e.proof))? }))
    }

    /// What `x` is once everything known is put into its parts, as `a && b` for known `a` and `b`.
    fn value_from_parts(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        if self.redex(s, x)?.is_none() { return Ok(None) }
        let Some(ty) = self.type_of(x)? else { return Ok(None) };
        let left = self.variable(ty)?;
        let (prop, same) = (self.equal(ty, left, x)?, self.el.a.put(N::Refl(ty, x))?);
        let (prop, proof) = self.settled(s, prop, same)?;
        let N::Id(_, l, right) = self.el.a.get(prop) else { return Ok(None) };
        if l != left || right == x { return Ok(None) }
        let proof = self.filled(proof, &HashMap::from_iter([(left, x)]))?;
        self.became.insert(x, right);
        Ok(Some(Equation { ty, left: x, right, proof }))
    }

    /// The number of a word that was made from a number.
    fn number_of_word(&mut self, x: Local) -> Result<Option<Equation>> {
        let (N::Global(f, _), args) = self.el.a.head_args(x) else { return Ok(None) };
        let (Some(Known::Number), &[width, word]) = (self.known.get(&f), &args[..]) else { return Ok(None) };
        let (N::Global(g, _), made) = self.el.a.head_args(word) else { return Ok(None) };
        let (Some(Known::Word), &[_, n]) = (self.known.get(&g), &made[..]) else { return Ok(None) };
        let Some(law) = self.el.module.known("BitVec::toNat_ofNat_mod") else { return Ok(None) };
        let (law, two) = (self.global(law)?, self.el.a.put(N::Lit(2))?);
        let proof = self.el.a.apply(law, &[width, n])?;
        let limit = self.operation(Known::Arithmetic, &[two, width])?;
        let right = self.operation(Known::Rest, &[n, limit])?;
        Ok(Some(Equation { ty: self.el.a.put(N::Nat)?, left: x, right: self.value(right)?, proof }))
    }

    /// `whole` after a step of a call in it that no rule fits, though one looks for its function.
    pub(super) fn computing(&mut self, whole: Local) -> Result<Option<Local>> {
        if self.kept.is_empty() { return Ok(None) }
        let mut todo = vec![whole];
        let mut seen = self.walks.start();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            todo.extend(self.el.a.get(x).children());
            let (N::Global(id, levels), args) = self.el.a.head_args(x) else { continue };
            if !self.kept.contains(&id) || self.listed.contains(&id) || !self.el.a.is_closed(x) || self.may_fit(x)? { continue }
            if let Some(y) = self.progress(id, levels, &args, 0)? && y != x {
                // It can stand where everything has to stay as it is.
                let next = self.swapped(whole, x, y)?;
                if next != whole { return Ok(Some(next)) }
            }
        }
        Ok(None)
    }

    /// A call in `x` that waits for something an equation has a value for,
    /// where the call itself doesn't show it. The second term is its body.
    /// Rewriting can put the call back, so the `done` ones don't count.
    pub(super) fn unlocked(&mut self, s: &State, x: Local, done: &HashSet<Local>) -> Result<Option<(Local, Local)>> {
        if s.equations.is_empty() { return Ok(None) }
        self.unlocked_in(s, x, done, &mut HashMap::default(), &mut HashSet::default())
    }

    /// `memo` is for `mentions_too`. The `locked` terms have no value.
    fn unlocked_in(
        &mut self, s: &State, x: Local, done: &HashSet<Local>, memo: &mut HashMap<(Local, Local), bool>, locked: &mut HashSet<Local>,
    ) -> Result<Option<(Local, Local)>> {
        let mut todo = vec![x];
        let mut seen = self.walks.start();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            todo.extend(self.el.a.get(x).children());
            let Some(&on) = self.blocked.get(&x) else { continue };
            if on == x || done.contains(&x) || locked.contains(&on) || self.mentions_too(x, on, memo)? { continue }
            if self.redex(s, on)?.is_none() && self.unlocked_in(s, on, done, memo, locked)?.is_none() { locked.insert(on); continue }
            if let Some(y) = self.opened(x)? && y != x { return Ok(Some((x, y))) }
        }
        Ok(None)
    }

    fn rank(&mut self, x: Local) -> Result<(u8, u64, u32)> {
        let h = self.el.a.head_of(x);
        let class = match h {
            N::Meta(_) if !matches!(self.el.a.get(x), N::App(..)) => 2,
            N::Lit(_) | N::Big(_) | N::Zero | N::Succ(_) | N::Pair(..) | N::Lam(..) | N::Triv(_) | N::Refl(..) => 0,
            N::Global(id, _) if self.el.module.built_by(id).is_some() => 0,
            _ => 1,
        };
        Ok((class, self.size(x)?, x.index() as u32))
    }

    /// Learn from every queued fact. Returns a proof of Empty if there is one.
    pub(super) fn saturate(&mut self, s: &mut State) -> Result<Option<Local>> {
        loop {
            while let Some(f) = s.queue.pop_front() {
                let given = self.given.contains(&f.proof);
                if !given { self.plain.insert(f.proof); }
                let old = (s.queue.len(), s.facts.len());
                if let Some(bad) = self.learn(s, f)? { return Ok(Some(bad)) }
                if !given { continue }
                // What follows from a given fact counts as given.
                let new = s.queue.iter().skip(old.0).chain(s.facts.iter().skip(old.1)).map(|f| f.proof).chain(s.equations.last().map(|e| e.proof));
                for x in new { if !self.plain.contains(&x) { self.given.insert(x); } }
            }
            let more = self.discharge(s)?
                || (self.waiting_sums || self.rules.iter().any(|r| r.is_conditional())) && self.renewed(s)?
                || self.refresh_rules(s)? && self.renewed(s)?;
            if !more { return Ok(None) }
        }
    }

    /// A rule can come to fit what was looked at before.
    fn renewed(&mut self, s: &mut State) -> Result<bool> {
        let mut done = self.walks.start();
        for i in 0..s.facts.len() {
            if self.next_redex(s, s.facts[i].prop, &mut done)?.is_some() {
                let f = s.facts.remove(i);
                s.queue.push_back(f);
                return Ok(true);
            }
        }
        for i in 0..s.equations.len() {
            let Equation { ty, left, right, proof } = s.equations[i];
            let mut fits = self.next_redex(s, right, &mut done)?.is_some();
            for x in self.el.a.get(left).children().collect::<Vec<_>>() { fits = fits || self.redex_within(s, x, Some(left), &mut done)?.is_some(); }
            fits = fits || self.rule_at(s, left)?.is_some_and(|e| e.right != right);
            if !fits { continue }
            s.equations.remove(i);
            s.index = s.equations.iter().enumerate().map(|(i, e)| (e.left, i)).collect();
            s.queue.push_back(Fact { prop: self.equal(ty, left, right)?, proof });
            return Ok(true);
        }
        Ok(false)
    }

    /// Use an implication whose condition is known.
    fn discharge(&mut self, s: &mut State) -> Result<bool> {
        for i in 0..s.facts.len() {
            let f = s.facts[i];
            let N::Pi(p, q) = self.el.a.get(f.prop) else { continue };
            let known = self.obvious(s, p)?;
            let Some(x) = known else { continue };
            s.facts.remove(i);
            let prop = self.el.a.sub(q, x)?;
            let proof = self.el.a.put(N::App(f.proof, x))?;
            if self.given.contains(&f.proof) { self.given.insert(proof); }
            s.queue.push_back(Fact { prop, proof });
            return Ok(true);
        }
        Ok(false)
    }

    /// A fact in the form that it has once everything known is put in.
    pub(super) fn settled(&mut self, s: &State, mut prop: Local, mut proof: Local) -> Result<(Local, Local)> {
        let (mut opened, mut done) = (HashSet::default(), self.walks.start());
        loop {
            prop = self.value(prop)?;
            if let Some(e) = self.next_redex(s, prop, &mut done)? {
                let motive = self.motive(e.ty, e.left, e.left, prop)?;
                proof = self.el.a.put(N::J(motive, proof, e.proof))?;
                prop = self.swapped_along(prop, e.left, e.right, e.ty, e.proof)?;
                continue;
            }
            if let Some((call, body)) = self.unlocked(s, prop, &opened)? {
                opened.insert(call);
                prop = self.swapped(prop, call, body)?;
                continue
            }
            if let Some(next) = self.computing(prop)? { prop = next; continue }
            let shape = self.exposed_within(prop)?;
            let shape = self.value(shape)?;
            if shape == prop { break }
            prop = shape;
        }
        Ok((prop, proof))
    }

    fn learn(&mut self, s: &mut State, f: Fact) -> Result<Option<Local>> {
        self.el.a.tick(self.d)?;
        let Fact { mut prop, mut proof } = f;
        // Take a pair or an `∃` apart as it is. After a rewrite, its first part would be
        // that of another one.
        let whole = self.value(prop)?;
        // Before the claim that a rule looks for is opened.
        if self.say(s, whole, proof)? { return Ok(None) }
        let whole = self.exposed(whole)?;
        // `h: ∃ x, P(x)` says something of `h.witness`.
        if let Some(e) = self.existence(whole)? && let Some(f) = self.about_witness(whole, &e, proof)? { s.queue.push_back(f); return Ok(None) }
        if matches!(self.el.a.get(whole), N::Sigma(..)) { prop = whole }
        else {
            (prop, proof) = self.settled(s, prop, proof)?;
            if self.say(s, prop, proof)? { return Ok(None) }
        }
        // What computes to an `∃` takes another round.
        if self.existence(prop)?.is_some() { s.queue.push_back(Fact { prop, proof }); return Ok(None) }
        match self.el.a.get(prop) {
            N::Empty(0) => return Ok(Some(proof)),
            N::Empty(_) => { let empty = self.el.a.put(N::Empty(0))?; return self.absurd_at(empty, prop, proof).map(Some) }
            N::Unit(_) => return Ok(None),
            N::Sigma(a, b) => {
                let x = self.el.a.put(N::Fst(proof))?;
                let y = self.el.a.put(N::Snd(proof))?;
                if self.claims(a)? { s.queue.push_back(Fact { prop: a, proof: x }) }
                s.queue.push_back(Fact { prop: self.el.a.sub(b, x)?, proof: y });
                return Ok(None);
            }
            N::Id(ty, x, y) => return self.learn_equation(s, ty, x, y, proof),
            // An implication from what can't be says nothing.
            N::Pi(p, _) if let N::Id(ty, x, y) = self.el.a.get(p) && x != y && matches!(self.compare(ty, x, y)?, Compared::Different) => return Ok(None),
            _ => {}
        }
        if let Some(parts) = self.parts_of(prop, proof)? { s.queue.extend(parts); return Ok(None) }
        if let Some(same) = self.same_after_all(prop, proof)? { s.queue.push_back(same); return Ok(None) }
        if self.inductive(prop).is_some_and(|s| s.constructors == 0) {
            let shape = self.shape(prop)?;
            let empty = self.el.a.put(N::Empty(0))?;
            let motive = self.el.a.put(N::Lam(prop, empty))?;
            let rec = self.recursor(&shape, 0, motive, &[])?;
            return self.el.a.put(N::App(rec, proof)).map(Some);
        }
        if let Some(bad) = self.misfit(prop, proof)? { return Ok(Some(bad)) }
        if !s.facts.iter().any(|f| f.prop == prop) { s.facts.push(Fact { prop, proof }) }
        Ok(None)
    }

    /// Learn what a listed `P ↔ Q` says for this claim. Whether that is all of it.
    fn say(&mut self, s: &mut State, claim: Local, proof: Local) -> Result<bool> {
        if self.sides.is_empty() || s.said.contains(&claim) { return Ok(false) }
        // `f(x) ↔ P(x)` is about `f(x) = true`, so `f(x) = false` says `¬P(x)`.
        if let N::Id(ty, x, no) = self.el.a.get(claim) && ty == self.boolean && no == self.truth[0] && !self.truth.contains(&x) {
            let test = self.equal(ty, x, self.truth[1])?;
            if let Some((other, _, back)) = self.side_of(s, test)? {
                s.said.push(claim);
                let h = self.variable(other)?;
                let yes = self.el.a.put(N::App(back, h))?;
                let motive = self.motive_of(ty, x, |g, y, _| g.equal(ty, y, g.truth[1]))?;
                let both = self.el.a.put(N::J(motive, yes, proof))?;
                let bad = self.call("Ground::differ", &[both])?;
                let empty = self.el.a.put(N::Empty(0))?;
                s.queue.push_back(Fact { prop: self.el.a.put(N::Pi(other, empty))?, proof: self.lambda(other, h, bad)? });
            }
            return Ok(false)
        }
        let Some((other, there, _)) = self.side_of(s, claim)? else { return Ok(false) };
        s.said.push(claim);
        s.queue.push_back(Fact { prop: other, proof: self.el.a.put(N::App(there, proof))? });
        // A computation can wait for the value that an equation tells.
        Ok(!matches!(self.el.a.get(claim), N::Id(..)))
    }

    /// What a structure of claims says, field by field.
    pub(super) fn parts_of(&mut self, prop: Local, proof: Local) -> Result<Option<Vec<Fact>>> {
        let Some((ctor, params, fields)) = self.structure(prop)? else { return Ok(None) };
        let family = self.el.module.built_by(ctor).unwrap();
        if !self.el.module.families[&family].eta { return Ok(None) }
        let N::Global(_, levels) = self.el.a.head_of(prop) else { unreachable!() };
        let mut ty = self.constructor_type(ctor, prop, &params)?;
        let mut parts = vec![];
        for i in 0..fields {
            let N::Pi(field, rest) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
            let g = self.el.a.put(N::Global(family + 2 + i as u32, levels))?;
            let g = self.el.a.apply(g, &params)?;
            let x = self.el.a.put(N::App(g, proof))?;
            parts.push(Fact { prop: field, proof: x });
            ty = self.el.a.sub(rest, x)?;
        }
        Ok(Some(parts))
    }

    /// Empty, from a value of an indexed type whose index no constructor has,
    /// such as membership in the empty list.
    fn misfit(&mut self, prop: Local, proof: Local) -> Result<Option<Local>> {
        let (N::Global(family, levels), args) = self.el.a.head_args(prop) else { return Ok(None) };
        let Some(f) = self.el.module.families.get(&family) else { return Ok(None) };
        let params = self.el.module.modes.get(&family).map_or(0, Vec::len);
        if !f.has_index() || f.count() == 0 || args.len() != params + 1 { return Ok(None) }
        let ctors: Vec<_> = (0..f.count()).map(|i| (f.nth(i), f.contents(i))).collect();
        let rec = f.rec;
        let (params, index) = (args[..params].to_vec(), args[params]);
        let head = |g: &Self, x| match g.el.a.head_of(x) {
            N::Global(id, _) if g.el.module.built_by(id).is_some() => Some(id),
            _ => None,
        };
        let Some(own) = head(self, index) else { return Ok(None) };
        let sort = self.el.a.put(N::Sort(0))?;
        let (unit, empty, triv) = (self.el.a.put(N::Unit(0))?, self.el.a.put(N::Empty(0))?, self.el.a.put(N::Triv(0))?);
        let Some(ty) = self.type_of(index)? else { return Ok(None) };
        let shape = self.shape(ty)?;
        let own_case = (own - self.el.module.families[&shape.family].nth(0)) as usize;
        let test = self.by_case(&shape, sort, ty, |_, i, _| Ok(if i == own_case { empty } else { unit }))?;
        let mut minors = vec![];
        for (ctor, (count, children)) in ctors {
            if self.el.module.families[&family].simple_children(ctor).contains(&false) { return Ok(None) }
            let mut ty = self.constructor_type(ctor, prop, &params)?;
            let mut binders = vec![];
            for _ in 0..count {
                let N::Pi(field, rest) = self.el.a.get(ty) else { return Ok(None) };
                let x = self.variable(field)?;
                binders.push((x, field));
                ty = self.el.a.sub(rest, x)?;
            }
            let ty = self.value(ty)?;
            let index = *self.el.a.head_args(ty).1.last().unwrap();
            if head(self, index).is_none_or(|c| c == own) { return Ok(None) }
            for at in children {
                let smaller = self.value(binders[at].1)?;
                let Some(&index) = self.el.a.head_args(smaller).1.last() else { return Ok(None) };
                let ih = self.el.a.put(N::App(test, index))?;
                binders.push((self.variable(ih)?, ih));
            }
            minors.push(self.binding(&binders, triv)?);
        }
        let x = self.place(ty)?;
        let f = self.el.a.put(N::Global(family, levels))?;
        let f = self.el.a.apply(f, &params)?;
        let whole = self.el.a.put(N::App(f, x))?;
        let body = self.el.a.put(N::App(test, x))?;
        let inner = self.el.a.put(N::Lam(whole, body))?;
        let motive = self.lambda(ty, x, inner)?;
        let rec = self.el.a.levels.rec(rec, levels, 0)?;
        let rec = self.el.a.put(rec)?;
        let f = self.el.a.apply(rec, &params)?;
        let f = self.el.a.put(N::App(f, motive))?;
        let f = self.el.a.apply(f, &minors)?;
        self.el.a.apply(f, &[index, proof]).map(Some)
    }

    fn absurd_at(&mut self, goal: Local, empty: Local, proof: Local) -> Result<Local> {
        let motive = self.el.a.put(N::Lam(empty, goal))?;
        self.el.a.put(N::ElimEmpty(motive, proof))
    }

    fn learn_equation(&mut self, s: &mut State, ty: Local, x: Local, y: Local, proof: Local) -> Result<Option<Local>> {
        if x == y { return Ok(None) }
        match self.compare(ty, x, y)? {
            Compared::Different => if let Some(bad) = self.clash(ty, x, y, proof)? { return Ok(Some(bad)) },
            Compared::Parts(p) => { self.inject(ty, x, &p, proof, s)?; return Ok(None) }
            Compared::Unknown => {}
        }
        let (rx, ry) = (self.rank(x)?, self.rank(y)?);
        let (mut left, mut right) = (x, y);
        let mut proof = proof;
        // Replace a variable first, and never a value.
        let mut flip = ry > rx;
        // Of two that are as simple, keep the one that the type of a third value needs.
        if rx.0 != 0 && (rx.0, rx.1) == (ry.0, ry.1) {
            let (from, to) = if flip { (y, x) } else { (x, y) };
            if self.is_in_types(from)? && !self.is_in_types(to)? { flip = !flip }
        }
        if flip { proof = self.turned(ty, x, proof)?; (left, right) = (y, x); }
        // A call that waits for the left side brings it back when it is opened.
        if self.touches(right, left)? {
            // A record in terms of itself says something about each field.
            if let (Some(a), Some(b)) = (self.unpacked(ty, left)?, self.unpacked(ty, right)?)
                && let Compared::Parts(p) = self.compare(ty, a, b)?
            {
                self.inject(ty, left, &p, proof, s)?;
                return Ok(None);
            }
            if self.touches(left, right)? || self.rank(right)?.0 == 0 {
                let prop = self.equal(ty, left, right)?;
                if !s.facts.iter().any(|f| f.prop == prop) { s.facts.push(Fact { prop, proof }) }
                return Ok(None);
            }
            proof = self.turned(ty, left, proof)?;
            (left, right) = (right, left);
        }
        if ty == self.boolean { self.learn_bit(s, left, right, proof)?; }
        // Sums stay as they are for `omega`, which sees through them. One with
        // a simple value is replaced by it, since functions of the sum may be
        // known as functions of that value.
        let simple = self.stuck_parts(right)?.contains(&right) && self.stuck_parts(left)?.len() > 1;
        let sum = matches!(self.el.a.get(ty), N::Nat) && self.is_sum(left) && !simple;
        if sum && !(self.rank(right)?.0 != 0 && self.mentions(left, right)?) {
            let prop = self.equal(ty, left, right)?;
            if !s.facts.iter().any(|f| f.prop == prop) { s.facts.push(Fact { prop, proof }) }
            return Ok(None);
        }
        // What the new equation touches has to be looked at again.
        let mut facts = vec![];
        for f in std::mem::take(&mut s.facts) {
            if self.touches(f.prop, left)? { s.queue.push_back(f) } else { facts.push(f) }
        }
        s.facts = facts;
        let mut equations = vec![];
        for e in std::mem::take(&mut s.equations) {
            if self.touches(e.left, left)? || self.touches(e.right, left)? {
                s.queue.push_back(Fact { prop: self.equal(e.ty, e.left, e.right)?, proof: e.proof });
            } else { equations.push(e) }
        }
        equations.push(Equation { ty, left, right, proof });
        s.index = equations.iter().enumerate().map(|(i, e)| (e.left, i)).collect();
        s.equations = equations;
        Ok(None)
    }

    /// Whether the type of a value that isn't a proof has `part` in it.
    fn is_in_types(&mut self, part: Local) -> Result<bool> {
        for v in self.context.iter().chain(&self.scope).copied().collect::<Vec<_>>() {
            let N::Meta(m) = self.el.a.get(v) else { continue };
            let ty = self.el.a.meta_type(m);
            if self.occurs(ty, part)? && !self.el.a.one_value(self.el.module, ty) && !self.claims(ty)? { return Ok(true) }
        }
        Ok(false)
    }

    /// Whether `x` mentions `part`, or a call in it waits for something that does.
    fn touches(&mut self, x: Local, part: Local) -> Result<bool> {
        let mut todo = vec![x];
        let mut seen = self.walks.start();
        while let Some(x) = todo.pop() {
            if x == part { return Ok(true) }
            if !self.may_wait_for(x, part)? || !seen.insert(x) { continue }
            if let Some(c) = self.told(x)? {
                if self.occurs(c, part)? { return Ok(true) }
                if let Some(&now) = self.became.get(&c) && self.occurs(now, part)? { return Ok(true) }
            }
            if self.is_fixed(x, part)? { continue }
            self.el.a.tick(0)?;
            todo.extend(self.telling(x)?);
            todo.extend(self.blocked.get(&x));
        }
        Ok(false)
    }

    /// Whether `omega` sees through `x`: a sum, or a product with a constant.
    fn is_sum(&self, x: Local) -> bool {
        let (h, args) = self.el.a.head_args(x);
        match h {
            N::Succ(_) => true,
            N::Global(id, _) => match self.known.get(&id) {
                Some(Known::Plus) => true,
                Some(Known::Times) => args.iter().any(|&a| matches!(self.el.a.get(a), N::Zero | N::Lit(_) | N::Big(_))),
                _ => false,
            },
            _ => false,
        }
    }

    /// What a test says about the things it compares.
    fn learn_bit(&mut self, s: &mut State, left: Local, right: Local, proof: Local) -> Result<()> {
        let Some(bit) = self.truth.iter().position(|&t| t == right) else { return Ok(()) };
        let (N::Global(id, _), args) = self.el.a.head_args(left) else { return Ok(()) };
        let (yes, no, bits) = (self.truth[1], self.truth[0], self.boolean);
        match (self.known.get(&id), bit, &args[..]) {
            (Some(Known::And), 1, &[a, b]) | (Some(Known::Or), 0, &[a, b]) => {
                let (law, value) = if bit == 1 { ("Ground::both", yes) } else { ("Ground::neither", no) };
                let proof = self.call(law, &[a, b, proof])?;
                let (p, q) = (self.equal(bits, a, value)?, self.equal(bits, b, value)?);
                let and = self.el.module.known("std::core::logic::And").or_else(|| self.el.module.known("And")).ok_or_else(|| err("ground: `And` is missing"))?;
                let and = self.global(and)?;
                let prop = self.el.a.apply(and, &[p, q])?;
                s.queue.push_back(Fact { prop, proof });
            }
            (Some(Known::Not), _, &[a]) => {
                let (law, value) = if bit == 1 { ("Ground::not_true", no) } else { ("Ground::not_false", yes) };
                let proof = self.call(law, &[a, proof])?;
                s.queue.push_back(Fact { prop: self.equal(bits, a, value)?, proof });
            }
            (Some(Known::AtMost), _, &[a, b]) => {
                let (law, order, x, y) = if bit == 1 { ("Ground::at_most", Known::Le, a, b) } else { ("Ground::more", Known::Lt, b, a) };
                let proof = self.call(law, &[a, b, proof])?;
                let order = self.named(order).unwrap();
                let order = self.global(order)?;
                s.queue.push_back(Fact { prop: self.el.a.apply(order, &[x, y])?, proof });
            }
            // Without `DecidableEq` in reach, the test on numbers stays `same`.
            (Some(Known::Same), 1, &[a, b]) => {
                let Some(law) = self.el.module.known("same_sound") else { return Ok(()) };
                let (law, nat) = (self.global(law)?, self.el.a.put(N::Nat)?);
                s.queue.push_back(Fact { prop: self.equal(nat, a, b)?, proof: self.el.a.apply(law, &[a, b, proof])? });
            }
            (Some(Known::Same), 0, &[a, b]) => self.learn_distinct(s, a, b, proof)?,
            (Some(Known::Beq), 0, &[ty, _, a, b]) if matches!(self.el.a.get(ty), N::Nat) => self.learn_distinct(s, a, b, proof)?,
            (Some(Known::Beq), 0, &[ty, _, a, b]) if self.is_word(ty) => {
                let Some(law) = self.el.module.known("Ground::word_apart") else { return Ok(()) };
                let width = *self.el.a.head_args(ty).1.last().unwrap();
                let (nat, empty) = (self.el.a.put(N::Nat)?, self.el.a.put(N::Empty(0))?);
                let (x, y) = (self.operation(Known::Number, &[width, a])?, self.operation(Known::Number, &[width, b])?);
                let path = self.equal(nat, x, y)?;
                let law = self.global(law)?;
                s.queue.push_back(Fact { prop: self.el.a.put(N::Pi(path, empty))?, proof: self.el.a.apply(law, &[width, a, b, proof])? });
            }
            (Some(Known::Beq), 1, &[ty, test, a, b]) => {
                if let Some(proof) = self.law_field("sound", ty, test, &[a, b, proof])? {
                    s.queue.push_back(Fact { prop: self.equal(ty, a, b)?, proof });
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `a = b` for numbers or words, from `¬(a != b)`.
    fn same_after_all(&mut self, prop: Local, proof: Local) -> Result<Option<Fact>> {
        let N::Pi(not, empty) = self.el.a.get(prop) else { return Ok(None) };
        let N::Pi(same, inner) = self.el.a.get(not) else { return Ok(None) };
        let N::Id(ty, a, b) = self.el.a.get(same) else { return Ok(None) };
        if inner != empty || !matches!(self.el.a.get(empty), N::Empty(0)) { return Ok(None) }
        if matches!(self.el.a.get(ty), N::Nat) { return Ok(Some(Fact { prop: same, proof: self.call("Ground::same_after_all", &[a, b, proof])? })) }
        if !self.is_word(ty) { return Ok(None) }
        let Some(law) = self.el.module.known("BitVec::toNat_inj") else { return Ok(None) };
        let width = *self.el.a.head_args(ty).1.last().unwrap();
        let (nat, law) = (self.el.a.put(N::Nat)?, self.global(law)?);
        let (x, y) = (self.operation(Known::Number, &[width, a])?, self.operation(Known::Number, &[width, b])?);
        // If the numbers were different, the words would be.
        let path = self.equal(nat, x, y)?;
        let differ = self.el.a.put(N::Pi(path, empty))?;
        let (h, e) = (self.variable(differ)?, self.variable(same)?);
        let motive = self.motive_of(ty, a, |g, z, _| { let z = g.operation(Known::Number, &[width, z])?; g.equal(nat, x, z) })?;
        let refl = self.el.a.put(N::Refl(nat, x))?;
        let numbers = self.el.a.put(N::J(motive, refl, e))?;
        let bad = self.el.a.put(N::App(h, numbers))?;
        let bad = self.lambda(same, e, bad)?;
        let bad = self.el.a.put(N::App(proof, bad))?;
        let not = self.lambda(differ, h, bad)?;
        let numbers = self.call("Ground::same_after_all", &[x, y, not])?;
        Ok(Some(Fact { prop: same, proof: self.el.a.apply(law, &[width, a, b, numbers])? }))
    }

    fn learn_distinct(&mut self, s: &mut State, a: Local, b: Local, proof: Local) -> Result<()> {
        let nat = self.el.a.put(N::Nat)?;
        let (path, empty) = (self.equal(nat, a, b)?, self.el.a.put(N::Empty(0))?);
        let prop = self.el.a.put(N::Pi(path, empty))?;
        s.queue.push_back(Fact { prop, proof: self.call("Ground::distinct", &[a, b, proof])? });
        Ok(())
    }

    // Questions.

    /// The next value to split on.
    pub(super) fn waits(&mut self, s: &State) -> Result<Option<Wait>> {
        let goal = self.wait_in(s, s.goal)?;
        if goal.is_some_and(|w| !w.rank.0 && w.rank.1 == 0) { return Ok(goal) }
        let (facts, equations) = self.distances(s)?;
        let mut best = goal;
        let mut offer = |w: Wait| if best.is_none_or(|b| w.rank < b.rank) { best = Some(w) };
        let near = self.near.is_some();
        for (f, &far) in s.facts.iter().zip(&facts) {
            if near && !self.given.contains(&f.proof) { continue }
            // A short clause is close to being decided.
            let size = self.size(f.prop)? as usize;
            let cases = self.alternatives(f.prop)?.len();
            if cases > 0 { offer(Wait { term: f.proof, ty: f.prop, rank: (false, far, cases, size) }); continue }
            if let Some(mut w) = self.wait_in(s, f.prop)? {
                (w.rank.1, w.rank.3) = (w.rank.1.saturating_add(far), size);
                offer(w);
            }
        }
        for (e, &far) in s.equations.iter().zip(&equations) {
            if near && !self.given.contains(&e.proof) { continue }
            for x in [e.left, e.right] {
                let size = self.size(x)? as usize;
                if let Some(mut w) = self.wait_in(s, x)? {
                    (w.rank.1, w.rank.3) = (w.rank.1.saturating_add(far), size);
                    // `u ++ v` is known to be `[c, ..t]`, so each value of `u` says much about the rest.
                    if w.rank.0 && x == e.left && w.ty == e.ty && matches!(self.el.a.head_of(e.right), N::Global(id, _) if self.el.module.built_by(id).is_some()) {
                        (w.rank.1, w.rank.2) = (0, 0);
                    }
                    offer(w);
                }
            }
        }
        // An implication from a test waits for that test.
        for (f, &far) in s.facts.iter().zip(&facts) {
            if near && !self.given.contains(&f.proof) { continue }
            let N::Pi(p, _) = self.el.a.get(f.prop) else { continue };
            let N::Id(ty, x, y) = self.el.a.get(p) else { continue };
            if ty != self.boolean { continue }
            let Some(&term) = [x, y].iter().find(|t| !self.truth.contains(t)) else { continue };
            if !self.el.a.is_closed(term) { continue }
            offer(Wait { term, ty, rank: (false, far, 3, self.size(f.prop)? as usize) });
        }
        Ok(best)
    }

    /// How many facts lie between the goal and each fact and equation. Two are
    /// neighbours if they mention the same stuck part.
    fn distances(&mut self, s: &State) -> Result<(Vec<usize>, Vec<usize>)> {
        let mut near: HashSet<Local> = self.focus.iter().copied().collect();
        near.extend(self.stuck_parts(s.goal)?.iter());
        let mut facts = vec![];
        for f in &s.facts { facts.push(self.stuck_parts(f.prop)?) }
        let mut equations = vec![];
        for e in &s.equations {
            let (a, b) = (self.stuck_parts(e.left)?, self.stuck_parts(e.right)?);
            facts.push([&a[..], &b[..]].concat().into());
            equations.push((e.left, b));
        }
        let mut far = vec![usize::MAX; facts.len()];
        for step in 0.. {
            // What was replaced goes by its new name.
            loop {
                let before = near.len();
                for (left, right) in &equations { if near.contains(left) { near.extend(right.iter()) } }
                if near.len() == before { break }
            }
            let next: Vec<usize> = (0..facts.len()).filter(|&i| far[i] == usize::MAX && facts[i].iter().any(|x| near.contains(x))).collect();
            if next.is_empty() { break }
            for i in next { far[i] = step; near.extend(facts[i].iter()); }
        }
        let away = far.split_off(s.facts.len());
        Ok((far, away))
    }

    /// The parts of a term that computation is stuck on, without the values that
    /// it only looks into.
    pub(super) fn stuck_parts(&mut self, x: Local) -> Result<std::rc::Rc<[Local]>> {
        if let Some(a) = self.atoms.get(&x) { return Ok(a.clone()) }
        // A variable that a stuck part is about says little, since most mention
        // the same few.
        let (mut out, mut seen, mut todo) = (vec![], self.walks.start(), vec![(x, true)]);
        while let Some((x, top)) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            let node = self.el.a.get(x);
            if !top && matches!(node, N::Meta(_)) { continue }
            let (head, args) = self.el.a.head_args(x);
            let looks = match (head, node) {
                (N::Global(id, _), N::App(_, of)) if self.el.module.observations.contains_key(&id) => Some(of),
                (_, N::Fst(of) | N::Snd(of)) => Some(of),
                _ => None,
            };
            if let Some(of) = looks {
                if self.el.a.is_closed(x) { out.push(x) }
                // Only what the record is computed from.
                let mut of = of;
                loop {
                    let (head, args) = self.el.a.head_args(of);
                    match (head, self.el.a.get(of)) {
                        (N::Global(id, _), N::App(_, y)) if self.el.module.observations.contains_key(&id) => of = y,
                        (_, N::Fst(y) | N::Snd(y)) => of = y,
                        _ => { todo.extend(args.into_iter().map(|y| (y, false))); break }
                    }
                }
                continue;
            }
            let plain = match head {
                N::Global(id, _) => self.el.module.built_by(id).is_some() || self.el.module.families.contains_key(&id),
                N::Meta(_) | N::Rec(..) => false,
                _ => true,
            };
            if !plain && self.el.a.is_closed(x) { out.push(x) }
            if matches!(node, N::App(..)) {
                todo.extend(args.into_iter().map(|y| (y, top && plain)));
                if !matches!(head, N::Global(..) | N::Meta(_)) { todo.extend(head.children().map(|y| (y, false))) }
            } else {
                todo.extend(node.children().map(|y| (y, top && plain)));
            }
        }
        let out: std::rc::Rc<[Local]> = out.into();
        self.atoms.insert(x, out.clone());
        Ok(out)
    }

    /// What the fields of a record say about the others.
    pub(super) fn known_fields(&mut self, ty: Local, x: Local, depth: usize, queue: &mut VecDeque<Fact>) -> Result<()> {
        if depth > 3 { return Ok(()) }
        let ty = self.value(ty)?;
        let ty = self.exposed(ty)?;
        let ty = self.value(ty)?;
        let Some(shape) = self.inductive(ty) else { return Ok(()) };
        if shape.family == u32::MAX { return Ok(()) }
        let f = &self.el.module.families[&shape.family];
        if !f.eta || f.class { return Ok(()) }
        let (family, ctor, count) = (shape.family, f.nth(0), f.contents(0).0);
        let mut t = self.constructor_type(ctor, ty, &shape.params)?;
        for i in 0..count {
            let N::Pi(field, rest) = self.el.a.get(t) else { return Err(err("ground: field type")) };
            let g = self.el.a.put(N::Global(family + 2 + i as u32, shape.levels))?;
            let g = self.el.a.apply(g, &shape.params)?;
            let part = self.el.a.put(N::App(g, x))?;
            if self.claims(field)? { queue.push_back(Fact { prop: field, proof: part }) } else { self.known_fields(field, part, depth + 1, queue)? }
            t = self.el.a.sub(rest, part)?;
        }
        Ok(())
    }

    fn wait_in(&mut self, s: &State, x: Local) -> Result<Option<Wait>> {
        let mut todo = vec![x];
        let mut seen = self.walks.start();
        let mut best: Option<Wait> = None;
        let mut order = 0;
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            let (h, args) = self.el.a.head_args(x);
            match h {
                // The cases of a stuck match aren't evaluated yet.
                N::Rec(id, _) if let Some((at, _)) = self.recursion(id) && at < args.len() => todo.extend(&args[at..]),
                // No case of what a proof in bars waits for says anything.
                _ => todo.extend(self.telling(x)?),
            }
            let Some(mut t) = self.waiting(x)? else { continue };
            // Nobody asked to look into a function that isn't listed.
            let away = match self.el.a.head_of(x) {
                N::Global(id, _) if !self.listed.contains(&id) => UNLISTED,
                _ => 0,
            };
            // `if h: a && b` keeps `a` when that is known, and waits for `b`.
            if self.told(x)? == Some(t) && let Some(e) = self.value_from_parts(s, t)? { t = e.right }
            let mut call = None;
            while let Some(inner) = self.waiting(t)? { call = Some(t); t = inner }
            if !self.el.a.is_closed(t) { continue }
            let Some(mut ty) = self.type_of(t)? else { continue };
            let Some(mut shape) = self.inductive(ty) else { continue };
            let mut recursive = shape.family == u32::MAX || !self.el.module.families[&shape.family].is_flat();
            // `if List::contains(xs, y)` waits for the answer more than for `xs`.
            if recursive && let Some(call) = call && self.el.a.is_closed(call)
                && let Some(answer) = self.type_of(call)? && let Some(few) = self.inductive(answer)
                && few.family != u32::MAX && self.el.module.families[&few.family].is_flat()
            {
                (t, ty, shape, recursive) = (call, answer, few, false);
            }
            if recursive && s.depth >= DEEP { continue }
            // This branch has its value already, and it didn't help.
            if self.path.contains(&t) { continue }
            order += 1;
            let w = Wait { term: t, ty, rank: (recursive, away, shape.constructors, order) };
            if best.is_none_or(|b| w.rank < b.rank) { best = Some(w) }
        }
        Ok(best)
    }

    /// A proof of a claim that is known up to the equations.
    pub(super) fn evident(&mut self, s: &State, claim: Local) -> Result<Option<Local>> {
        let (mut moves, mut done) = (vec![], self.walks.start());
        let mut goal = self.value(claim)?;
        while let Some(e) = self.next_redex(s, goal, &mut done)? {
            let back = self.turned(e.ty, e.left, e.proof)?;
            moves.push((self.motive_back(&e, goal)?, back));
            goal = self.swapped_along(goal, e.left, e.right, e.ty, e.proof)?;
            goal = self.value(goal)?;
        }
        let proof = match self.el.a.get(goal) {
            N::Id(ty, a, b) if a == b => Some(self.el.a.put(N::Refl(ty, a))?),
            N::Unit(l) => Some(self.el.a.put(N::Triv(l))?),
            _ => match s.facts.iter().find(|f| f.prop == goal) {
                Some(f) => Some(f.proof),
                None if self.is_order(goal) || self.is_number_claim(goal) => { let part = State { goal, ..s.clone() }; self.arithmetic(&part)? }
                None => self.apart(s, goal)?,
            },
        };
        let Some(mut proof) = proof else { return Ok(None) };
        for (motive, back) in moves.into_iter().rev() { proof = self.el.a.put(N::J(motive, proof, back))? }
        Ok(Some(proof))
    }

    /// A proof that two values of different constructors aren't equal.
    fn apart(&mut self, s: &State, claim: Local) -> Result<Option<Local>> {
        let N::Pi(p, q) = self.el.a.get(claim) else { return Ok(None) };
        let (N::Id(ty, x, y), N::Empty(0)) = (self.el.a.get(p), self.el.a.get(q)) else { return Ok(None) };
        if x == y || !matches!(self.compare(ty, x, y)?, Compared::Different) { return Ok(None) }
        let h = self.variable(p)?;
        let Some(bad) = self.learn_equation(&mut s.clone(), ty, x, y, h)? else { return Ok(None) };
        self.lambda(p, h, bad).map(Some)
    }

    /// What the computation of `x` is stuck on.
    fn waiting(&mut self, x: Local) -> Result<Option<Local>> {
        if let Some(&t) = self.blocked.get(&x) { return Ok(Some(t)) }
        let (h, args) = self.el.a.head_args(x);
        Ok(match h {
            N::Rec(id, _) => self.recursion(id).and_then(|(at, _)| args.get(at).copied()),
            N::ElimNat(_, _, _, n) => Some(n),
            _ => None,
        })
    }

    pub(super) fn type_of(&mut self, x: Local) -> Result<Option<Local>> {
        if !self.el.a.is_closed(x) { return Ok(None) }
        let ctx = std::mem::take(self.el.ctx);
        let ty = self.el.neutral_type(x, self.d);
        *self.el.ctx = ctx;
        let Ok(ty) = ty else { return Ok(None) };
        let ty = self.copy(ty)?;
        let ty = self.value(ty)?;
        let ty = self.exposed(ty)?;
        self.value(ty).map(Some)
    }
}
