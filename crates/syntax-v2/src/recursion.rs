//! Which functions need a number that gets smaller, by their text alone.
//!
//! A call on a part of a parameter, as `k` in `match n { Succ(k) => f(k) }`,
//! needs none. Any other recursion does, and such a function comes with an
//! equation `f_eq`, which has to be known before anything is elaborated. So the
//! rule here only looks at names, and in doubt it says that there is a part.
use crate::*;
use crate::hash::{HashMap, HashSet};

/// What a name in the body stands for.
pub(crate) enum Bound {
    /// This many constructors inside of the value.
    Inside(ExprId, usize),
    /// `let` and assignments.
    Same(ExprId),
}

pub(crate) fn within(inner: Span, outer: Span) -> bool { outer.start <= inner.start && inner.end <= outer.end }

pub(crate) struct Body<'a, 's> {
    ast: &'a Ast<'s>,
    bound: HashMap<SymId, Vec<Bound>>,
}

impl Ast<'_> {
    /// Whether `f_eq` is declared with this function: it has `decreases`, or
    /// needs it.
    pub fn has_equation(&self, id: DeclId) -> bool {
        matches!(self[id].kind.item, Item::Fn(..)) && (self.has_measure(id) || self.needs_measure(id).is_some())
    }

    fn has_measure(&self, id: DeclId) -> bool { self.syntax.iter().any(|s| matches!(s, Surface::Decreases(root, _) if *root == id)) }

    /// The first call of itself, if this is a function without `decreases` that
    /// has no parameter whose parts all of its calls can be on.
    pub fn needs_measure(&self, id: DeclId) -> Option<ExprId> {
        let Item::Fn(h, _, body) = &self[id].kind.item else { return None };
        if self[id].kind.instance { return None }
        let own = h.name.kind;
        // A parameter with the function's own name hides it. An implicit one can
        // be what gets smaller, and no call shows it.
        if h.params.iter().any(|p| p.kind.name.kind == own || !p.kind.generic && matches!(p.kind.mode, Mode::Implicit)) { return None }
        let exprs: Vec<_> = self.places_of(self[id].span).map(|i| ExprId(i as u32)).filter(|&x| within(self[x].span, self[*body].span)).collect();
        // Most functions end here.
        if !exprs.iter().any(|&x| matches!(&self[x].kind, Expr::Path(p) if p.last().is_some_and(|n| n.kind == own))) { return None }
        if self.has_measure(id) { return None }
        let around = self.path_to(id, h);
        // `x ≈ y` is a call of `Same`, and in the definition of a `Same` it can be another one.
        let kind = |n: &Name| self.tokens.get(self.tokens.partition_point(|t| t.span.start < n.span.start)).map(|t| t.kind);
        let mine = |path: &[Name]| path.last().is_some_and(|n| n.kind == own && kind(n) == kind(&h.name)) && path.len() <= around.len()
            && path.iter().rev().zip(around.iter().rev()).all(|(a, b)| self[a.kind] == self[*b]);
        let uses = exprs.iter().filter(|&&x| matches!(&self[x].kind, Expr::Path(p) if mine(p))).count();
        if uses == 0 { return None }

        let mut calls: Vec<(ExprId, &[Node<Arg>])> = vec![];
        let mut bodies = Body::new(self);
        for &x in &exprs {
            if let Expr::Call(f, args) = &self[x].kind && let Expr::Path(p) = &self[self.callee(*f)].kind && mine(p) { calls.push((x, args)); }
            bodies.bind(&self[x].kind);
        }
        // `map(f, xs)` has no call to look at, and another `f` can be bound inside.
        if calls.len() != uses || bodies.bound.contains_key(&own) || exprs.iter().any(|&x| self.binds(x, own)) { return None }
        let params: Vec<_> = h.params.iter().filter(|p| !p.kind.generic && matches!(p.kind.mode, Mode::Explicit | Mode::Mut)).map(|p| p.kind.name.kind).collect();
        let part = |(i, &p): (usize, &SymId)| calls.iter().all(|(_, args)| {
            let given = args.iter().find(|a| a.kind.name.as_ref().is_some_and(|n| n.kind == p))
                .or_else(|| args.iter().filter(|a| a.kind.name.is_none()).nth(i));
            given.is_none_or(|a| bodies.depth(a.kind.value, p, &mut HashSet::default()).is_some_and(|d| d > 0))
        });
        if params.iter().enumerate().any(part) { return None }
        calls.iter().map(|c| c.0).min_by_key(|&x| self[x].span.start)
    }

    /// `f` in `f<A>` and `(f)`.
    fn callee(&self, f: ExprId) -> ExprId {
        match self[f].kind {
            Expr::Group(x) | Expr::Generic(x, ..) | Expr::Universes(x, _) => self.callee(x),
            _ => f,
        }
    }

    /// The names of the namespaces around a declaration, and its own.
    pub(crate) fn path_to(&self, id: DeclId, h: &Header) -> Vec<SymId> {
        let mut spaces: Vec<_> = self.decls.iter().filter_map(|d| match &d.kind.item {
            Item::Namespace(n, _) if within(self[id].span, d.span) && self[n.kind] != "section" => Some((d.span.start, n.kind)),
            _ => None,
        }).collect();
        spaces.sort_unstable_by_key(|s| s.0);
        let qualifier = self.syntax.iter().find_map(|s| match s {
            Surface::Qualifier(n, path) if *n == h.name => Some(path.as_slice()),
            _ => None,
        }).unwrap_or_default();
        spaces.into_iter().map(|s| s.1).chain(qualifier.iter().map(|n| n.kind)).chain([h.name.kind]).collect()
    }

    /// Whether this is a `λ` or a block with a loop that binds a name.
    fn binds(&self, x: ExprId, name: SymId) -> bool {
        match &self[x].kind {
            Expr::Lambda(params, _) => params.iter().any(|p| p.kind.name.kind == name),
            Expr::Block(ss, _) => ss.iter().any(|&s| {
                let mut cur = s;
                while let Stmt::Defer(inner) = self[cur].kind { cur = inner; }
                matches!(&self[cur].kind, Stmt::For { capture, .. } if capture.kind == name)
            }),
            _ => false,
        }
    }
}

impl<'a, 's> Body<'a, 's> {
    pub(crate) fn new(ast: &'a Ast<'s>) -> Self { Self { ast, bound: HashMap::default() } }

    pub(crate) fn names(&self) -> impl Iterator<Item = SymId> { self.bound.keys().copied() }

    pub(crate) fn bind(&mut self, x: &Expr) {
        match x {
            Expr::Match(x, _, _, arms) => for arm in arms {
                self.pattern(arm.kind.pat, *x, 0);
                // `with (ih)` binds names too, but not to a part of anything.
                for &p in arm.kind.ih.iter().flatten() {
                    if let Pattern::Path(path, None) = &self.ast[p].kind && let [name] = &path[..] { self.bound.entry(name.kind).or_default(); }
                }
            },
            Expr::Block(ss, _) => for &s in ss {
                let mut cur = s;
                while let Stmt::Defer(inner) = self.ast[cur].kind { cur = inner; }
                match &self.ast[cur].kind {
                    Stmt::Bind { name, value, .. } => self.bound.entry(name.kind).or_default().push(Bound::Same(*value)),
                    Stmt::Assign(place, value) => if let Expr::Path(p) = &self.ast[*place].kind && let [name] = &p[..] {
                        self.bound.entry(name.kind).or_default().push(Bound::Same(*value));
                    },
                    _ => {}
                }
            },
            _ => {}
        }
    }

    fn pattern(&mut self, p: PatId, of: ExprId, depth: usize) {
        match &self.ast[p].kind {
            Pattern::Path(path, None) => if let [name] = &path[..] { self.bound.entry(name.kind).or_default().push(Bound::Inside(of, depth)) },
            Pattern::Path(_, Some(inner)) => for &p in inner { self.pattern(p, of, depth + 1) },
            // `match xs, ys { (Cons(x, t), _) => … }`
            Pattern::Tuple(parts) => match &self.ast[of].kind {
                Expr::Tuple(values) if depth == 0 && values.len() == parts.len() =>
                    for (&p, &x) in parts.iter().zip(values) { self.pattern(p, x, 0) },
                _ => for &p in parts { self.pattern(p, of, depth + 1) },
            },
            Pattern::Field(_, p) => self.pattern(*p, of, depth),
            Pattern::Wild | Pattern::Nat(_) | Pattern::Rest => {}
        }
    }

    /// How many constructors deep a value is inside of the parameter `p`, if it
    /// comes from there.
    fn depth(&self, x: ExprId, p: SymId, seen: &mut HashSet<SymId>) -> Option<usize> {
        match &self.ast[x].kind {
            Expr::Group(x) => self.depth(*x, p, seen),
            Expr::Path(path) => {
                let [name] = &path[..] else { return None };
                let mut found = (name.kind == p).then_some(0);
                if seen.insert(name.kind) {
                    for b in self.bound.get(&name.kind).into_iter().flatten() {
                        found = found.max(match *b {
                            Bound::Inside(of, depth) => self.depth(of, p, seen).map(|d| d + depth),
                            Bound::Same(of) => self.depth(of, p, seen),
                        });
                    }
                    seen.remove(&name.kind);
                }
                found
            }
            Expr::Call(f, args) => {
                let f = self.ast.callee(*f);
                // `f(k(i))`, for a part that is a function.
                if let Some(d @ 1..) = self.depth(f, p, seen) { return Some(d) }
                let Expr::Path(path) = &self.ast[f].kind else { return None };
                if !self.ast[path.last()?.kind].starts_with(char::is_uppercase) { return None }
                // `Succ(k)` in an arm of `Succ(Succ(k))` is a part too.
                let mut least = None;
                for a in args {
                    if self.is_constant(a.kind.value) { continue }
                    let d = self.depth(a.kind.value, p, seen)?.checked_sub(1)?;
                    least = Some(least.map_or(d, |l: usize| l.min(d)));
                }
                least
            }
            Expr::Binary(Binary::Add, x, n) if self.is_constant(*n) => self.depth(*x, p, seen)?.checked_sub(1),
            _ => None,
        }
    }

    fn is_constant(&self, x: ExprId) -> bool {
        match &self.ast[x].kind {
            Expr::Nat(_) | Expr::Str(_) => true,
            Expr::Group(x) => self.is_constant(*x),
            Expr::Path(p) => p.last().is_some_and(|n| self.ast[n.kind].starts_with(char::is_uppercase) && !self.bound.contains_key(&n.kind)),
            _ => false,
        }
    }
}
