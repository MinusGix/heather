//! Expand only resolved class bounds. The rest of elaboration (including
//! recursive calls and publication) sees the ordinary dictionary telescope.
use super::*;
use std::borrow::Cow;

/// One class of a bound, with the arguments after the first. `at` is where it is
/// written, and its name there. If it isn't written, `of` is a class that needs it.
struct Bound { class: u32, at: Option<(Index, Index)>, args: Vec<s::Node<s::Arg>>, of: Option<u32> }

fn header(item: &Item) -> Option<&s::Header> {
    match item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
        | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => Some(h),
        _ => None,
    }
}

pub(super) fn push(ast: &mut s::Ast<'_>, span: Span, kind: X) -> Index {
    let id = s::ExprId(ast.exprs.len() as u32);
    ast.exprs.push(s::Node { span, kind });
    id
}

/// What an expansion added to the syntax. A file can have many declarations
/// with bounds, so they all share one tree and each one cleans up after itself.
pub(super) struct Expansion {
    exprs: usize,
    symbols: usize,
    params: Vec<(s::DeclId, Vec<s::Node<s::Param>>)>,
}

impl Expansion {
    pub fn undo(self, ast: &mut Cow<'_, s::Ast<'_>>) {
        if self.params.is_empty() { return }
        let ast = ast.to_mut();
        ast.exprs.truncate(self.exprs);
        ast.symbols.truncate(self.symbols);
        for (id, params) in self.params { *params_mut(ast, id) = params; }
    }
}

fn params_mut<'a>(ast: &'a mut s::Ast<'_>, id: s::DeclId) -> &'a mut Vec<s::Node<s::Param>> {
    match &mut ast.decls[id.0 as usize].kind.item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
        | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => &mut h.params,
        _ => unreachable!(),
    }
}

fn is_small_sort(ast: &s::Ast<'_>, i: Index) -> bool {
    matches!(&ast[i].kind, X::Sort(None))
        || matches!(&ast[i].kind, X::Path(path) if path.len() == 1 && ast[path[0].kind] == "Type")
}

impl Module {
    /// The classes, and whether it says `Type` (or `Sort`) alongside them.
    fn bounds(&self, ast: &s::Ast<'_>, ty: Index) -> Option<(Vec<(u32, Index)>, bool)> {
        let (mut todo, mut small) = (vec![ty], false);
        let mut bounds = Vec::new();
        while let Some(i) = todo.pop() {
            let head = match &ast[i].kind {
                _ if is_small_sort(ast, i) && i != ty => { small = true; continue }
                X::Binary(Binary::Add, a, b) => { todo.extend([*b, *a]); continue }
                X::Group(a) => { todo.push(*a); continue }
                X::Generic(f, ..) | X::Call(f, _) => *f,
                X::Path(_) => i,
                _ => return None,
            };
            let X::Path(path) = &ast[head].kind else { return None };
            let name = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            let id = self.call_head(&name)?;
            let count = match &ast[i].kind { X::Generic(_, args, _) | X::Call(_, args) => args.len(), _ => 0 };
            if !self.families.get(&id).is_some_and(|f| f.class) && !self.is_for_all(id, count + 1) { return None }
            bounds.push((id, i));
        }
        if bounds.is_empty() { return None }
        Some((bounds, small))
    }

    /// `<A: Order + Decidable(<)>` where `Decidable` isn't imported.
    #[cold]
    fn unknown_bound(&self, ast: &s::Ast<'_>, ty: Index) -> Option<Box<Error>> {
        let (mut todo, mut known, mut error) = (vec![ty], false, None);
        if !matches!(ast[ty].kind, X::Binary(Binary::Add, ..)) { return None }
        while let Some(i) = todo.pop() {
            let head = match &ast[i].kind {
                _ if is_small_sort(ast, i) => { known = true; continue }
                X::Binary(Binary::Add, a, b) => { todo.extend([*b, *a]); continue }
                X::Group(a) => { todo.push(*a); continue }
                X::Generic(f, ..) | X::Call(f, _) => *f,
                _ => i,
            };
            let X::Path(path) = &ast[head].kind else { continue };
            let name = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            match self.call_head(&name) {
                Some(id) => known |= self.families.get(&id).is_some_and(|f| f.class),
                None => error = error.or_else(|| self.withheld(&name).map(|e| e.at(ast[head].span))),
            }
        }
        error.filter(|_| known)
    }

    /// Whether this is a name for instances of a class, one for each `x` and `y`, as
    /// `Decidable(R)` is for `∀ x, y: A, Decide<R(x, y)>`.
    pub(super) fn is_for_all(&self, id: u32, args: usize) -> bool {
        let Some(&Some(body)) = self.definitions.get(id as usize) else { return false };
        let db = self.db.borrow();
        let mut at = db.view(body);
        let mut inside = |tag| {
            let mut n = 0;
            while let Some(node) = at.filter(|n| n.tag == tag) { n += 1; at = node.children().nth(1).and_then(|t| db.view(t)); }
            n
        };
        if inside(k1_arena::Tag::Lam) != args || inside(k1_arena::Tag::Pi) == 0 { return false }
        while let Some(node) = at.filter(|n| n.tag == k1_arena::Tag::App) { at = node.children().next().and_then(|t| db.view(t)); }
        at.is_some_and(|n| n.tag == k1_arena::Tag::Const && self.families.get(&n.operands[0]).is_some_and(|f| f.class))
    }

    /// The classes that this one needs, as in `class Order<A: Setoid>`. The list
    /// already has what those need in turn. In `class Safe<D: Drafts<F>, F>` the
    /// need has an argument, which is the second parameter of `Safe`.
    fn needs(&self, class: u32) -> Vec<(u32, Vec<Option<usize>>)> {
        let count = self.modes.get(&class).map_or(0, |ps| ps.iter().filter(|p| p.mode == Mode::Inst).count());
        if count == 0 { return vec![] }
        let db = self.db.borrow();
        let mut out = vec![];
        // Which one each parameter is among those that are written.
        let mut written = vec![];
        let mut count = 0;
        let mut ty = db.decl_type(class).ok();
        while let Some(node) = ty.and_then(|t| db.view(t)).filter(|n| n.tag == k1_arena::Tag::Pi) {
            let mut parts = node.children();
            let (mut head, rest) = (parts.next(), parts.next());
            let mut args = vec![];
            while let Some(node) = head.and_then(|t| db.view(t)) && node.tag == k1_arena::Tag::App {
                let mut parts = node.children();
                head = parts.next();
                let place = parts.next().and_then(|t| db.view(t)).filter(|n| n.tag == k1_arena::Tag::Var).map(|n| n.operands[0] as usize);
                args.push(place.and_then(|i| written.len().checked_sub(i + 1)).and_then(|i| written[i]));
            }
            let id = head.and_then(|t| db.view(t)).filter(|n| n.tag == k1_arena::Tag::Const).map(|n| n.operands[0]).filter(|id| self.families.get(id).is_some_and(|f| f.class));
            written.push(if id.is_none() { count += 1; Some(count - 1) } else { None });
            if let Some(id) = id {
                // The dictionaries in it are found.
                let modes = self.modes.get(&id);
                let args = args.into_iter().rev().enumerate().filter(|(i, _)| modes.and_then(|ps| ps.get(*i)).is_none_or(|p| p.mode != Mode::Inst));
                let args: Vec<_> = args.map(|a| a.1).collect();
                // `F: Attempts` in `class Safe<D: Drafts<F>, F: Attempts>` is about
                // another type, whose own bound has to say it.
                if !matches!(args.first(), Some(Some(1..))) { out.push((id, args)); }
            }
            ty = rest;
        }
        out
    }

    /// Whether a class is this one, or extends it.
    pub(super) fn gives(&self, class: u32, wanted: u32) -> bool {
        let mut todo = vec![class];
        while let Some(id) = todo.pop() {
            if id == wanted { return true }
            todo.extend(self.families.get(&id).into_iter().flat_map(|f| &f.parents));
        }
        false
    }

    /// The bounds in an order where each one comes after what it needs. A need
    /// that no bound gives is a bound too, so `K: Order` has an `≈`.
    ///
    /// One need can give another. `Compare` needs an `Order` and
    /// `JoinSemilattice` a `PartialOrder`, which is one. Then only the larger is
    /// added, so that `K` has one `<=`, whichever bound is written first.
    ///
    /// What isn't a class comes last. The `<` in `Decidable(<)` is that of the others.
    fn with_needs(&self, bounds: Vec<Bound>) -> Vec<Bound> {
        let mut out: Vec<Bound> = vec![];
        let (mut bounds, last): (Vec<_>, Vec<_>) = bounds.into_iter().partition(|b| self.families.contains_key(&b.class));
        while !bounds.is_empty() {
            let missing = |b: &Bound| self.needs(b.class).into_iter().filter(|(n, _)| !out.iter().any(|b| self.gives(b.class, *n))).collect::<Vec<_>>();
            if let Some(i) = bounds.iter().position(|b| missing(b).is_empty()) {
                let next = bounds.remove(i);
                out.push(next);
                continue
            }
            // Something else may still give it. If not, or if they need each
            // other, it comes from nowhere else.
            let needs: Vec<_> = bounds.iter().flat_map(|b| missing(b).into_iter().map(move |n| (b, n)))
                .filter(|(_, n)| !bounds.iter().any(|b| self.gives(b.class, n.0))).collect();
            let largest = needs.iter().find(|(_, n)| !needs.iter().any(|(_, m)| m.0 != n.0 && self.gives(m.0, n.0)));
            let need = largest.map(|(of, (class, args))| {
                // What it is about, in the words of the bound that needs it.
                let given = |i: Option<usize>| i.and_then(|i| of.args.get(i.checked_sub(1)?)).filter(|a| a.kind.name.is_none()).cloned();
                let args = args.iter().skip(1).map(|i| given(*i)).collect::<Option<_>>().unwrap_or_default();
                Bound { class: *class, at: None, args, of: Some(of.class) }
            });
            drop(needs);
            match need {
                Some(need) => bounds.insert(0, need),
                None => out.push(bounds.remove(0)),
            }
        }
        out.extend(last);
        out
    }

    /// The operators that a class and those it extends give a meaning to.
    pub(super) fn gives_operators(&self, class: u32) -> Vec<&str> {
        let (mut todo, mut out) = (vec![class], vec![]);
        while let Some(f) = todo.pop().and_then(|id| self.families.get(&id)) {
            out.extend(f.operators.iter().map(|o| &*o.0));
            todo.extend(&f.parents);
        }
        out
    }

    /// Each operator has one meaning on `K`. Two bounds that both bring a `<=`
    /// would give it two, and the laws of one say nothing about the other.
    fn one_meaning_each(&self, ast: &s::Ast<'_>, name: s::Name, bounds: &[Bound]) -> Result<()> {
        for (i, b) in bounds.iter().enumerate() {
            let own = self.gives_operators(b.class);
            for a in &bounds[..i] {
                let Some(op) = self.gives_operators(a.class).into_iter().find(|op| own.contains(op)) else { continue };
                let [of_a, of_b] = [a, b].map(|b| {
                    let class = self.declared_name(b.class).unwrap_or("a class");
                    b.of.and_then(|of| self.declared_name(of)).map_or_else(|| format!("`{class}`"), |of| format!("`{class}`, which `{of}` needs"))
                });
                let (k, op) = (ast[name.kind], declared::spelled(op));
                let larger = [(a, b), (b, a)].into_iter().find(|(x, y)| y.at.is_some() && self.gives(x.class, y.class));
                let hint = larger.map_or_else(|| "A class that extends both has one".to_owned(), |(_, y)|
                    format!("Leave out `{}`, since the other one has all of it", self.declared_name(y.class).unwrap_or("it")));
                let at = b.at.or(a.at).map_or(name.span, |(i, _)| ast[i].span);
                return Err(tactics::err(format!("`{op}` would have two meanings on `{k}`, one from {of_a}, and one from {of_b}. {hint}")).at(at))
            }
        }
        Ok(())
    }

    /// Expand the bounds of a declaration. The syntax is copied only if it is
    /// borrowed.
    pub(super) fn expand_bounds(&self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId) -> Result<Expansion> {
        let mut done = Expansion { exprs: ast.exprs.len(), symbols: ast.symbols.len(), params: vec![] };
        let members = match (&ast[root].kind.item, ast.arguments_of(root)) {
            (Item::Mutual(ids), _) => ids.clone(),
            (_, Some(ids)) => ids.to_vec(),
            _ => vec![root],
        };
        for id in members {
            if let Err(e) = self.expand_header(ast, id, &mut done) {
                done.undo(ast);
                return Err(e)
            }
        }
        Ok(done)
    }

    fn expand_header(&self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId, done: &mut Expansion) -> Result<()> {
        let Some(h) = header(&ast[root].kind.item) else { return Ok(()) };
        let n = h.params.partition_point(|p| p.kind.generic);
        let resolved: Vec<_> = h.params[..n].iter().enumerate().filter_map(|(i, p)| {
            if p.kind.mode != Mode::Annotated { return None }
            let (bounds, small) = self.bounds(ast, p.kind.ty)?;
            let bounds = bounds.into_iter().map(|(class, i)| match &ast[i].kind {
                X::Generic(f, args, _) | X::Call(f, args) => Bound { class, at: Some((i, *f)), args: args.clone(), of: None },
                _ => Bound { class, at: Some((i, i)), args: vec![], of: None },
            }).collect();
            Some((i, p.kind.name, self.with_needs(bounds), small))
        }).collect();
        for p in h.params[..n].iter().filter(|p| p.kind.mode == Mode::Annotated && resolved.iter().all(|r| r.1.span != p.kind.name.span)) {
            if let Some(e) = self.unknown_bound(ast, p.kind.ty) { return Err(e) }
        }
        if resolved.is_empty() { return Ok(()) }
        for (_, name, bounds, _) in &resolved { self.one_meaning_each(ast, *name, bounds)?; }
        let mut params = h.params.clone();
        let ast = ast.to_mut();
        let mut dictionaries = Vec::new();
        for (i, name, bounds, small) in resolved {
            params[i].kind.mode = Mode::Implicit;
            params[i].kind.ty = push(ast, name.span, if small { X::Sort(None) } else { X::InferredSort });
            let value = push(ast, name.span, X::Path(vec![name]));
            for Bound { class, at, mut args, .. } in bounds {
                let span = at.map_or(name.span, |(i, _)| ast[i].span);
                let head = match at { Some((_, f)) => f, None => push(ast, span, X::Known(class)) };
                args.insert(0, s::Node { span: name.span, kind: s::Arg { name: None, value } });
                let ty = push(ast, span, X::Generic(head, args, false));
                let kind = SymId(ast.symbols.len() as u32);
                ast.symbols.push("$bound");
                dictionaries.push(s::Node { span, kind: s::Param {
                    generic: false, braced: false, mode: Mode::Inst, name: s::Node { span, kind }, ty,
                } });
            }
        }
        params.splice(n..n, dictionaries);
        let written = std::mem::replace(params_mut(ast, root), params);
        done.params.push((root, written));
        Ok(())
    }
}

impl Elab<'_, '_> {
    pub(super) fn bound_receiver(&mut self, carrier: E, field: &str) -> Result<Option<(E, E)>> {
        let mut found = None;
        let member = |id: u32, f: &nominal::Family| f.projections.iter().any(|p| p == field)
            || self.module.method(Some(id), &format!("{}::{field}", f.owner)).is_some();
        for &i in &self.locals {
            let lift = (self.ctx.len() - i) as u32;
            let ty = self.a.shift(self.ctx[i].1, lift)?;
            let (Global(id, _), args) = self.a.head_args(ty) else { continue };
            let Some(f) = self.module.families.get(&id) else { continue };
            if !f.class || !matches!(args.first(), Some(a) if self.a.get(*a) == self.a.get(carrier)) { continue }
            let x = self.a.put(Var(lift - 1))?;
            let pair = if member(id, f) { (x, ty) }
                else if let Some(pair) = self.a.inherited(self.module, x, ty, member)? { pair }
                else { continue };
            if found.replace(pair).is_some() {
                return Err(tactics::err(format!("ambiguous dictionary projection `{field}`")));
            }
        }
        Ok(found)
    }

    /// The class that `K.f` means, for a type `K`.
    pub(super) fn class_receiver(&mut self, carrier: E, field: &str) -> Result<Option<(E, E)>> {
        if matches!(self.a.get(carrier), Var(_)) && let Some(pair) = self.bound_receiver(carrier, field)? { return Ok(Some(pair)) }
        self.instance_receiver(carrier, field)
    }

    /// The same for a type that has an instance, as `U.get(u)` with `instance Has<U>`.
    /// The classes behind `+` and `xs[i]` count only if no other has the name, and
    /// what they say has to be the same then.
    pub(super) fn instance_receiver(&mut self, carrier: E, field: &str) -> Result<Option<(E, E)>> {
        if let Some(d) = &self.module.names.demand { d.classes_with(field) }
        let kind = self.carrier_level(carrier, 0)?;
        let kind = self.a.put(Sort(kind))?;
        let mut classes: Vec<_> = self.module.families.iter()
            .filter(|(id, f)| f.class && !f.params.is_empty() && self.module.knows(**id) && (f.projections.iter().any(|p| p == field)
                || self.module.method(Some(**id), &format!("{}::{field}", f.owner)).is_some()))
            .map(|(&id, f)| (f.owner.starts_with("Operator::"), id)).collect();
        classes.sort_unstable();
        let mut found: Option<(u32, (E, E), Vec<u32>)> = None;
        for (operator, id) in classes {
            let mark = self.a.mark();
            let Some((pair, by)) = self.instance_for(id, carrier, kind)? else { self.a.rollback(mark); continue };
            if let Some((other, own, theirs)) = &found {
                if operator && (self.module.bring(&by, theirs) || self.same_field(*own, pair, field)?) { continue }
                let (a, b) = (self.module.global_name(*other), self.module.global_name(id));
                let of = self.format_local(carrier, self.ctx.len());
                return Err(instance::two_meanings(format!("`{field}` could be from `{a}` or from `{b}` here, since `{of}` has an instance of both. \
                    In a function for any `A: {a}`, `A.{field}` is the one of `{a}`")))
            }
            found = Some((id, pair, by));
        }
        Ok(found.map(|f| f.1))
    }

    fn same_field(&mut self, x: (E, E), y: (E, E), field: &str) -> Result<bool> {
        let mut values = [E::NAT; 2];
        for (value, (x, class)) in values.iter_mut().zip([x, y]) {
            let Global(id, _) = self.a.head_of(class) else { return Ok(false) };
            if !self.module.families[&id].projections.iter().any(|p| p == field) { return Ok(false) }
            *value = self.project(x, class, field)?.0;
        }
        Ok(self.a.equal_within(self.module, values[0], values[1]))
    }

    // An instance of a class at a type. It says what the other parameters are.
    #[allow(clippy::type_complexity)]
    fn instance_for(&mut self, class: u32, carrier: E, kind: E) -> Result<Option<((E, E), Vec<u32>)>> {
        let ls = self.a.levels.fresh_args(self.module.arity(class))?;
        let mut goal = self.a.put(Global(class, ls))?;
        let ty = self.module.db.borrow().decl_type(class).map_err(|_| "invalid class")?;
        let mut ty = self.a.import(self.module, ty, ls, 0)?;
        for i in 0..self.module.families[&class].params.len() {
            let Pi(dom, rest) = self.a.get(ty) else { return Ok(None) };
            let x = if i > 0 { self.a.fresh(self.ctx, dom)? } else {
                match self.a.attempt(self.module, kind, dom, true) {
                    Ok(()) => carrier,
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => return Ok(None),
                }
            };
            goal = self.a.put(App(goal, x))?;
            ty = self.a.sub(rest, x)?;
        }
        match self.instance_from(goal) {
            Ok((x, by)) => Ok(Some(((x, self.a.zonk(goal)?), by))),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }
}
