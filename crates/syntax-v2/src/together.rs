//! Which functions and theorems are defined together, because they call each other.
//!
//! ```heather
//! fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }
//! fn odd(n: Nat) → Bool { match n { Zero => false, Succ(k) => even(k) } }
//! ```
//!
//! Nothing says so in the text. A declaration can use only what is above it,
//! except for its neighbours: functions that stand next to each other, or
//! theorems that do. They become one [Item::Mutual], as if they were written in a
//! `mutual` block. The formatter works on the tree without that.
use crate::*;
use crate::hash::{HashMap, HashSet};

impl<'s> Ast<'s> {
    /// Whether this is a group of functions or of theorems, and not of types.
    pub fn is_recursion(&self, id: DeclId) -> bool {
        matches!(&self[id].kind.item, Item::Mutual(ids) if ids.first().is_some_and(|&id| matches!(self[id].kind.item, Item::Fn(..) | Item::Theorem(..))))
    }

    /// The functions whose arguments this type holds, if it was made for them.
    pub fn arguments_of(&self, id: DeclId) -> Option<&[DeclId]> {
        self.syntax.iter().find_map(|s| if let Surface::Arguments(ty, members) = s && *ty == id { Some(&members[..]) } else { None })
    }

    /// `f::#arguments` for a group that begins with `f`, with a constructor for
    /// each member. No one can write its name.
    fn arguments(&mut self, members: &[DeclId], span: Span, source: &'s str) -> DeclId {
        let qualifier = |ast: &Self, name: Name| ast.syntax.iter().find_map(|s| match s { Surface::Qualifier(n, path) if *n == name => Some(path.clone()), _ => None }).unwrap_or_default();
        let ctors: Vec<_> = members.iter().map(|&id| {
            let h = self.joins(id).unwrap().0;
            let (mut name, params) = (h.name, h.params.clone());
            // `Rose::size` and `Roses::size` can be in one group.
            if let Some(from) = qualifier(self, name).first() {
                self.symbols.push(&source[from.span.start as usize..name.span.end as usize]);
                name.kind = SymId(self.symbols.len() as u32 - 1);
            }
            Node { span: name.span, kind: Ctor { name, params, result: None } }
        }).collect();
        let first = self.joins(members[0]).unwrap().0.name;
        let mut path = qualifier(self, first);
        path.push(first);
        // The constructors are only known together with the type.
        self.shared.extend(ctors.iter().map(|c| c.kind.name.span.start));
        self.shared.sort_unstable();
        let name = Node { span: first.span, kind: SymId(self.symbols.len() as u32) };
        self.symbols.push("#arguments");
        let id = DeclId(self.decls.len() as u32);
        let item = Item::Inductive(Header { name, universes: vec![], params: vec![] }, None, ctors);
        self.decls.push(Node { span, kind: Decl { public: false, instance: false, item } });
        self.syntax.push(Surface::Qualifier(name, path));
        self.syntax.push(Surface::Arguments(id, members.to_vec()));
        id
    }

    /// Find the neighbours that call each other, and put each such group into
    /// one declaration. `source` is the text of this tree.
    pub fn join_recursions(&mut self, source: &'s str) {
        let roots = std::mem::take(&mut self.roots);
        self.roots = self.joined(roots, source);
        for i in 0..self.decls.len() {
            let Item::Namespace(_, ids) = &mut self.decls[i].kind.item else { continue };
            let ids = std::mem::take(ids);
            let joined = self.joined(ids, source);
            let Item::Namespace(_, ids) = &mut self.decls[i].kind.item else { unreachable!() };
            *ids = joined;
        }
    }

    /// The header and the body of what can be in a group, and whether it is a theorem.
    fn joins(&self, id: DeclId) -> Option<(&Header, ExprId, bool)> {
        let decl = &self[id].kind;
        let (h, body, theorem) = match &decl.item {
            Item::Fn(h, _, body) => (h, *body, false),
            Item::Theorem(h, _, body) => (h, *body, true),
            _ => return None,
        };
        if self.is_test(id) { return None }
        (!decl.instance && h.universes.is_empty()).then_some((h, body, theorem))
    }

    fn joined(&mut self, ids: Vec<DeclId>, source: &'s str) -> Vec<DeclId> {
        let mut out = Vec::with_capacity(ids.len());
        let mut rest = &ids[..];
        while let Some(&first) = rest.first() {
            let kind = self.joins(first).map(|x| x.2);
            let n = if kind.is_none() { 1 } else { rest.iter().take_while(|&&id| self.joins(id).map(|x| x.2) == kind).count() };
            let (run, after) = rest.split_at(n);
            rest = after;
            let mut next = 0;
            for (from, to) in self.circles(run) {
                out.extend(&run[next..from]);
                let span = Span { start: self[run[from]].span.start, end: self[run[to]].span.end };
                out.push(self.arguments(&run[from..=to], span, source));
                self.decls.push(Node { span, kind: Decl { public: false, instance: false, item: Item::Mutual(run[from..=to].to_vec()) } });
                out.push(DeclId(self.decls.len() as u32 - 1));
                next = to + 1;
            }
            out.extend(&run[next..]);
        }
        out
    }

    /// The paths in the body of a declaration.
    fn paths_in(&self, body: ExprId) -> impl Iterator<Item = &[Name]> {
        let span = self[body].span;
        self.exprs[self.places_of(span)].iter().filter(move |x| recursion::within(x.span, span))
            .filter_map(|x| if let Expr::Path(p) = &x.kind { Some(&p[..]) } else { None })
    }

    /// The first and the last of each group of neighbours that call each other.
    fn circles(&self, run: &[DeclId]) -> Vec<(usize, usize)> {
        if run.len() < 2 { return vec![] }
        let member = |i: usize| self.joins(run[i]).unwrap();
        let mut last = HashMap::default();
        for i in 0..run.len() { last.insert(member(i).0.name.kind, i); }
        // Most uses are of what stands above, and then there is no group.
        let ahead = |i: usize| self.paths_in(member(i).1).any(|p| p.last().is_some_and(|n| last.get(&n.kind).is_some_and(|&j| j > i)));
        if !(0..run.len()).any(ahead) { return vec![] }

        let names: Vec<_> = (0..run.len()).map(|i| self.path_to(run[i], member(i).0)).collect();
        let mut uses: Vec<HashSet<usize>> = (0..run.len()).map(|i| {
            let around = &names[i][..names[i].len() - 1];
            let bound = self.bound_in(run[i]);
            self.paths_in(member(i).1).filter(|p| last.contains_key(&p[p.len() - 1].kind) && !(p.len() == 1 && bound.contains(&p[0].kind))).filter_map(|p| {
                // The namespaces from the inside out, as for any other name.
                (0..=around.len()).rev().find_map(|n| names.iter().position(|full| full.len() == n + p.len()
                    && full[..n] == around[..n] && full[n..].iter().zip(p).all(|(a, b)| *a == b.kind)))
            }).collect()
        }).collect();
        // `x.f()` can be a function of any type. A circle has a call of something
        // further down, and one that is written out above can't mean anything
        // else. So these count only for what stands above.
        for (i, uses) in uses.iter_mut().enumerate() {
            let span = self[member(i).1].span;
            for x in self.exprs[self.places_of(span)].iter().filter(|x| recursion::within(x.span, span)) {
                let Expr::Project(_, name) = &x.kind else { continue };
                uses.extend((0..i).filter(|&j| names[j].len() > 1 && names[j].last() == Some(&name.kind)));
            }
        }
        let reached: Vec<HashSet<usize>> = (0..run.len()).map(|i| {
            let (mut seen, mut todo) = (HashSet::default(), vec![i]);
            while let Some(j) = todo.pop() { for &k in &uses[j] { if seen.insert(k) { todo.push(k); } } }
            seen
        }).collect();
        let mut found = vec![];
        let mut i = 0;
        while i < run.len() {
            let circle: Vec<_> = (0..run.len()).filter(|&j| j == i || reached[i].contains(&j) && reached[j].contains(&i)).collect();
            if circle[0] == i && circle.len() > 1 && circle[circle.len() - 1] - i + 1 == circle.len() {
                found.push((i, i + circle.len() - 1));
                i += circle.len();
            } else { i += 1 }
        }
        found
    }

    /// Every name that something in this declaration binds.
    fn bound_in(&self, id: DeclId) -> HashSet<SymId> {
        let (h, body, _) = self.joins(id).unwrap();
        let mut found: HashSet<_> = h.params.iter().map(|p| p.kind.name.kind).collect();
        let mut names = recursion::Body::new(self);
        let span = self[body].span;
        for x in self.exprs[self.places_of(span)].iter().filter(|x| recursion::within(x.span, span)) {
            names.bind(&x.kind);
            match &x.kind {
                Expr::Lambda(params, _) => found.extend(params.iter().map(|p| p.kind.name.kind)),
                Expr::Block(ss, _) => for &s in ss {
                    let mut cur = s;
                    while let Stmt::Defer(inner) = self[cur].kind { cur = inner; }
                    if let Stmt::For { capture, .. } = &self[cur].kind { found.insert(capture.kind); }
                },
                _ => {}
            }
        }
        found.extend(names.names());
        found
    }
}
