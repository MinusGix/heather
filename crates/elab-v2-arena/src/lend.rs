//! `&mut`: a function takes the value of a place and returns its new value
//! beside the answer, and the call puts that back in the place.
//!
//! A call that lends runs before the rest of its statement. From there on the
//! place has its new value, and the call stands for its answer. Statements of
//! programs, theorems and proofs all come through here.
use super::{condition::parts, leave::Ended, *};
use s::Stmt;


/// What a function or a field does with its explicit parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lends {
    /// The name of each, and whether it is lent.
    params: Vec<(String, bool)>,
    /// Without an answer only the new values come back.
    answers: bool,
}

impl Lends {
    /// Read them off a declaration. Without `&mut` there are none.
    pub fn of(ast: &s::Ast<'_>, params: &[s::Node<s::Param>], result: Index) -> Option<Self> {
        let params: Vec<_> = params.iter().filter(|p| matches!(p.kind.mode, Mode::Explicit | Mode::Mut))
            .map(|p| (ast[p.kind.name.kind].to_owned(), marked(ast, p.kind.ty).is_some())).collect();
        params.iter().any(|p| p.1).then(|| Self { params, answers: !is_unit(ast, result) })
    }

    /// The same for a field that is a function.
    pub fn of_field(ast: &s::Ast<'_>, ty: Index) -> Option<Self> {
        let (domains, end) = domains(ast, ty);
        let params: Vec<_> = domains.into_iter()
            .map(|(name, ty)| (name.map_or_else(|| "_".into(), |n| ast[n].to_owned()), marked(ast, ty).is_some())).collect();
        params.iter().any(|p| p.1).then(|| Self { params, answers: !is_unit(ast, end) })
    }

    /// For the interface of a module: what a caller can tell.
    pub fn facts(&self) -> Vec<u8> {
        self.params.iter().map(|p| p.1 as u8).chain([2 + self.answers as u8]).collect()
    }

    pub fn answers(&self) -> bool { self.answers }

    pub fn params(&self) -> &[(String, bool)] { &self.params }

    pub(super) fn lent(&self, i: usize) -> bool { self.params.get(i).is_some_and(|p| p.1) }
}

/// The explicit domains of a function type, and what follows them.
fn domains(ast: &s::Ast<'_>, mut end: Index) -> (Vec<(Option<SymId>, Index)>, Index) {
    let mut domains = vec![];
    loop {
        match &ast[end].kind {
            X::Group(x) => end = *x,
            X::Binary(Binary::Arrow, a, b) => { domains.push((None, *a)); end = *b }
            X::Call(f, args) if matches!(&ast[*f].kind, X::Path(p) if matches!(p.as_slice(), [n] if ast[n.kind] == "Pi"))
                && let [arg] = args.as_slice() && let X::Lambda(ps, body) = &ast[arg.kind.value].kind
                && ps.iter().all(|p| p.kind.mode == Mode::Explicit) =>
            {
                domains.extend(ps.iter().map(|p| (Some(p.kind.name.kind), p.kind.ty)));
                end = *body;
            }
            _ => return (domains, end),
        }
    }
}

/// The place or type after `&mut`.
pub(super) fn marked(ast: &s::Ast<'_>, i: Index) -> Option<Index> {
    match &ast[i].kind {
        X::Group(x) => marked(ast, *x),
        X::Call(h, args) if let [arg] = args.as_slice() && let X::Path(p) = &ast[*h].kind
            && let [name] = p.as_slice() && ast[name.kind] == "RefMut" => Some(arg.kind.value),
        _ => None,
    }
}

fn is_unit(ast: &s::Ast<'_>, i: Index) -> bool {
    matches!(&ast[strip_wrappers(ast, i)].kind, X::Path(p) if matches!(p.as_slice(), [n] if ast[n.kind] == "Unit"))
}

/// A variable and the fields from it to the place.
fn path(ast: &s::Ast<'_>, mut i: Index) -> Option<(Index, s::Name, Vec<s::Name>)> {
    let mut fields = vec![];
    loop {
        match &ast[i].kind {
            X::Group(x) => i = *x,
            X::Project(x, f) => { fields.push(*f); i = *x }
            X::Path(p) if let [name] = p.as_slice() => {
                fields.reverse();
                return Some((i, *name, fields))
            }
            _ => return None,
        }
    }
}

pub(super) fn text(ast: &s::Ast<'_>, i: Index) -> Option<String> {
    let (_, root, fields) = path(ast, i)?;
    Some(std::iter::once(root).chain(fields).map(|n| ast[n.kind]).collect::<Vec<_>>().join("."))
}

/// Where these expressions use a place, or something that it is part of.
pub(super) fn user_of(ast: &s::Ast<'_>, place: Index, inside: Index) -> Option<Index> {
    let (_, root, fields) = path(ast, place)?;
    let (mut todo, mut stmts) = (vec![inside], vec![]);
    while let Some(i) = todo.pop() {
        match path(ast, i) {
            Some((_, name, at)) => if name.kind == root.kind && at.iter().zip(&fields).all(|(a, b)| a.kind == b.kind) { return Some(i) },
            None => parts(ast, i, &mut todo, &mut stmts),
        }
    }
    None
}

/// The name of what is called, for a message.
fn callee_text(ast: &s::Ast<'_>, h: Index) -> String {
    match &ast[h].kind {
        X::Group(x) | X::Generic(x, ..) | X::Universes(x, _) | X::Unary(_, x) => callee_text(ast, *x),
        X::Project(_, f) => ast[f.kind].into(),
        X::Path(p) => p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"),
        _ => "this function".into(),
    }
}

/// The calls and `e?` that surely run when this expression does, in that order.
/// A call comes after those in its arguments.
pub(super) fn sure_steps(ast: &s::Ast<'_>, i: Index) -> Vec<Index> {
    let (mut todo, mut calls) = (vec![(i, false)], vec![]);
    while let Some((i, ready)) = todo.pop() {
        if ready { calls.push(i); continue }
        if marked(ast, i).is_some() { continue }
        let from = todo.len();
        let mut then = |i: Index| todo.push((i, false));
        match &ast[i].kind {
            X::Group(x) | X::Unary(_, x) | X::Project(x, _) | X::Generic(x, ..) | X::Universes(x, _) => then(*x),
            // The right side may not run.
            X::Binary(Binary::And | Binary::Or, a, _) => then(*a),
            X::Binary(Binary::Arrow, ..) => {}
            X::Binary(_, a, b) => { then(*a); then(*b) }
            X::Tuple(xs) => xs.iter().for_each(|&x| then(x)),
            X::Format(values, _) => values.iter().for_each(|v| then(v.1)),
            X::If { cond: x, .. } | X::Match(x, ..) => then(*x),
            X::Block(ss, Some(x)) if ss.is_empty() => then(*x),
            &X::Try(x) => { then(x); todo.push((i, true)) }
            X::Call(h, args) => {
                then(*h);
                args.iter().for_each(|a| then(a.kind.value));
                todo.push((i, true));
            }
            _ => {}
        }
        todo[from..].reverse();
    }
    calls
}

/// A variable of the block and the way from it to a part, with the name that
/// each record itself has for the field.
pub(super) struct Place {
    slot: usize,
    fields: Vec<String>,
    at: Index,
}

impl Place {
    /// The variable that it is in.
    pub(super) fn root(&self, slots: &[usize]) -> usize { slots[self.slot] }

    /// Whether it is the variable itself.
    pub(super) fn is_whole(&self) -> bool { self.fields.is_empty() }
}

/// A call that lends: the parameter and the place of each loan, in the order
/// of the parameters.
struct Loans {
    lends: Lends,
    places: Vec<Index>,
    /// Its arguments that are written `&mut`.
    marks: Vec<Index>,
}

/// How an expression ends: with the last values of the first `count` of the
/// slots, and before them its own value if it `answers`.
#[derive(Clone)]
pub(super) struct Ending {
    pub slots: Vec<usize>,
    pub count: usize,
    pub answers: bool,
    /// A function returns pairs of the library. Inside of one, a join of two
    /// branches is a plain tuple.
    pub inside: bool,
    /// Whether what it gives says that this goes on, where it could also leave.
    pub stays: Option<super::leave::Stays>,
    /// Depth of `self.defers` down to which `gathered` runs deferred cleanup.
    pub defer_base: usize,
}

impl Ending {
    /// The end of a branch that has no value of its own.
    pub(super) fn state(slots: &[usize], defer_base: usize) -> Self {
        Self { slots: slots.to_vec(), count: slots.len(), answers: false, inside: true, stays: None, defer_base }
    }
}

impl<'a> Elab<'a, '_> {
    pub(super) fn marked(&self, i: Index) -> Option<Index> { marked(self.ast, i) }

    // # Declarations

    /// What a function returns: the answer, and then the lent parameters, at
    /// these positions in the context.
    pub(super) fn returned(&mut self, answer: E, answers: bool, lent: &[usize]) -> Result<E> {
        let mut parts = vec![];
        if answers { parts.push(answer) }
        else { ensure(matches!(self.a.get(answer), Unit(_)), "`Unit` as the result of a function with `&mut` has to be the built-in one, and here the name means another type")? }
        for &i in lent { parts.push(self.a.shift(self.ctx[i].1, (self.ctx.len() - i) as u32)?) }
        let mut ty = parts.pop().ok_or("expected a lent parameter")?;
        for part in parts.into_iter().rev() {
            let mut given = [(part, part), (ty, ty)];
            for (t, sort) in &mut given {
                let level = self.carrier_level(*t, 0)?;
                *sort = self.a.put(Sort(level))?;
            }
            ty = self.known_call(PAIR, "Pair", &given)?.0;
        }
        Ok(ty)
    }

    /// The positions of the lent parameters in a header.
    pub(super) fn lent_params(&self, params: &[s::Node<s::Param>]) -> Vec<usize> {
        (0..params.len()).filter(|&i| self.marked(params[i].kind.ty).is_some()).collect()
    }

    /// The type of a field. In `write: &mut W → Text → Unit` the function
    /// takes a `W` and returns the new one, like a `fn` with that header.
    pub(super) fn field_type(&mut self, i: Index) -> Result<(E, u32, Option<Lends>)> {
        let (domains, end) = domains(self.ast, i);
        if !domains.iter().any(|&(_, t)| self.marked(t).is_some()) { return self.ty(i, 0).map(|(t, l)| (t, l, None)) }
        let start = self.ctx.len();
        let (mut params, mut lent, mut level) = (vec![], vec![], 0);
        for (name, ty) in domains {
            let mark = self.marked(ty);
            let (t, l) = self.ty(mark.unwrap_or(ty), 0)?;
            level = self.a.levels.max(level, l)?;
            if mark.is_some() { lent.push(self.ctx.len()) }
            params.push((name.map_or_else(|| "_".into(), |n| self.ast[n].to_owned()), mark.is_some()));
            self.ctx.push((name, t));
        }
        let lends = Lends { params, answers: !is_unit(self.ast, end) };
        let answer = self.ty(end, 0)?.0;
        let mut ty = self.returned(answer, lends.answers, &lent)?;
        let l = self.carrier_level(ty, 0)?;
        level = self.a.levels.max(level, l)?;
        while self.ctx.len() > start {
            let dom = self.ctx.pop().unwrap().1;
            ty = self.a.put(Pi(dom, ty))?;
        }
        Ok((ty, level, Some(lends)))
    }

    /// The body of a function. Its variables are the parameters written with
    /// `mut` or `&mut`.
    pub(super) fn check_body(&mut self, i: Index, ty: E, params: &[s::Node<s::Param>], lends: Option<&Lends>) -> Result<E> {
        let outer_defers = std::mem::take(&mut self.defers);
        let res = (|| -> Result<E> {
            let own = (0..params.len()).filter(|&j| params[j].kind.mode == Mode::Mut);
            let exits = self.ast.exits && super::leave::returns(self.ast, i);
            let Some(lends) = lends else {
                if exits {
                    let start = self.lets.len();
                    let slots = own.map(|j| self.variable(j)).collect::<Result<_>>()?;
                    let x = self.left_early(i, ty, &Ending { slots, count: 0, answers: true, inside: true, stays: None, defer_base: 0 }, 1);
                    self.lets.truncate(start);
                    return x
                }
                if let X::Block(ss, tail) = &self.ast[i].kind {
                    let own: Vec<_> = own.collect();
                    if !own.is_empty() {
                        let span = self.ast[i].span;
                        let prev = std::mem::replace(&mut self.block_end, span.end);
                        if self.module.record_info { self.note_expected(span, ty); }
                        let out = self.local_block(ss, *tail, Some(ty), &own, 1);
                        self.block_end = prev;
                        return out.map(|r| r.0).map_err(|e| e.at(span));
                    }
                }
                return self.check_at(i, ty, 0, true)
            };
            let lent = self.lent_params(params);
            let (count, start) = (lent.len(), self.lets.len());
            let slots = lent.into_iter().chain(own).map(|j| self.variable(j)).collect::<Result<_>>()?;
            let end = Ending { slots, count, answers: lends.answers, inside: false, stays: None, defer_base: 0 };
            let x = if exits { self.left_early(i, ty, &end, 1) } else { self.ending(i, ty, &end, 1) };
            // These only name the parameters.
            self.lets.truncate(start);
            x
        })();
        self.defers = outer_defers;
        res
    }

    /// Let a parameter change.
    pub(super) fn variable(&mut self, at: usize) -> Result<usize> {
        let (name, ty) = self.ctx[at];
        let by = (self.ctx.len() - at) as u32;
        let (v, ty) = (self.a.put(Var(by - 1))?, self.a.shift(ty, by)?);
        let name = name.ok_or("expected a named parameter")?;
        self.vars.push(name);
        let id = self.define(name, v, ty);
        if self.module.record_info {
            self.inherit_ctx_to_let(at, id, name);
        }
        Ok(id)
    }

    /// The parameters of a theorem that these statements change. Each of them
    /// may, since a theorem has no caller that would have to know.
    pub(super) fn changed_params(&mut self, block: Index, params: &[s::Node<s::Param>]) -> Result<Vec<usize>> {
        let (lets, vars) = (self.lets.len(), self.vars.len());
        let all: Vec<_> = (0..params.len()).filter(|&i| params[i].kind.mode == Mode::Explicit).collect();
        let slots = all.iter().map(|&i| self.variable(i)).collect::<Result<Vec<_>>>()?;
        let changed = self.assigned(vec![block], &slots);
        self.lets.truncate(lets);
        self.vars.truncate(vars);
        let changed = changed?;
        Ok(all.into_iter().zip(slots).filter(|(_, slot)| changed.contains(slot)).map(|(i, _)| i).collect())
    }

    /// A proof whose statements change parameters of the theorem.
    pub(super) fn changing_proof(&mut self, i: Index, ty: E, params: &[s::Node<s::Param>]) -> Result<Option<E>> {
        let X::Block(ss, tail) = &self.ast[i].kind else { return Ok(None) };
        let own = self.changed_params(i, params)?;
        if own.is_empty() { return Ok(None) }
        let span = self.ast[i].span;
        let before = std::mem::replace(&mut self.block_end, span.end);
        if self.module.record_info { self.note_expected(span, ty); }
        let out = self.local_block(ss, *tail, Some(ty), &own, 1);
        self.block_end = before;
        Ok(Some(out?.0))
    }

    /// What a theorem says, after the statements that lead up to it. Only the
    /// claim remains, with their values in it.
    pub(super) fn claimed(&mut self, i: Index, params: &[s::Node<s::Param>]) -> Result<E> {
        let (ss, tail) = match &self.ast[i].kind {
            X::Block(ss, tail) => (ss.as_slice(), tail.ok_or_else(|| tactics::err("expected a claim after these statements").at(self.ast[i].span))?),
            _ if self.module.lends.is_empty() => return Ok(self.ty(i, 0)?.0),
            _ => (&[][..], i),
        };
        let (lets, vars) = (self.lets.len(), self.vars.len());
        let changed = self.changed_params(i, params)?;
        let mut slots = changed.into_iter().map(|j| self.variable(j)).collect::<Result<Vec<_>>>()?;
        self.statements(ss, &mut slots, None, 1)?;
        let ty = self.lending(tail, &mut slots, 1, |el, _| Ok(el.ty(tail, 1)?.0))?;
        self.lets.truncate(lets);
        self.vars.truncate(vars);
        Ok(ty)
    }

    // # Which variables change

    /// The slots that these expressions give a new value, of those visible.
    pub(super) fn assigned(&mut self, inside: Vec<Index>, slots: &[usize]) -> Result<Vec<usize>> {
        self.assigned_in(inside, None, slots)
    }

    /// The slots that a slice of statements and optional tail expression give a new value, of those visible.
    pub(super) fn assigned_stmts(&mut self, ss: &[s::StmtId], tail: Option<Index>, slots: &[usize]) -> Result<Vec<usize>> {
        self.assigned_in(vec![], Some((ss, tail)), slots)
    }

    fn assigned_in(&mut self, inside: Vec<Index>, block: Option<(&[s::StmtId], Option<Index>)>, slots: &[usize]) -> Result<Vec<usize>> {
        enum Step { See(Index), Hide(SymId), Show(usize) }
        use Step::*;
        if slots.is_empty() { return Ok(vec![]) }
        let ast = self.ast;
        let (mut found, mut hidden) = (vec![], vec![]);
        let mut todo: Vec<_> = inside.into_iter().map(See).collect();
        if let Some((ss, tail)) = block {
            let mut change = |name: SymId| if !hidden.contains(&name) && !found.contains(&name) { found.push(name) };
            let from = todo.len();
            for &id in ss {
                let mut cur = id;
                while let Stmt::Defer(inner) = ast[cur].kind { cur = inner; }
                match ast[cur].kind {
                    Stmt::Bind { name, value, .. } => todo.extend([See(value), Hide(name.kind)]),
                    Stmt::Assign(lhs, rhs) => {
                        let mut root = lhs;
                        while let Some((xs, at)) = self.element(root) { root = xs; todo.push(See(at)) }
                        if let Some((_, name, _)) = path(ast, root) { change(name.kind) }
                        todo.push(See(rhs));
                    }
                    Stmt::While(cond, body) => todo.extend([See(cond), See(body)]),
                    Stmt::For { iter, capture, body } =>
                        todo.extend([See(iter), Hide(capture.kind), See(body), Show(usize::MAX)]),
                    Stmt::Return(x) => todo.extend(x.map(See)),
                    Stmt::Defer(_) => unreachable!(),
                    Stmt::Eval(x) => todo.push(See(x)),
                }
            }
            todo.extend(tail.map(See));
            todo.push(Show(hidden.len()));
            let mut depth = hidden.len();
            for step in &mut todo[from..] {
                match step {
                    Hide(_) => depth += 1,
                    Show(n) if *n == usize::MAX => { depth -= 1; *n = depth }
                    _ => {}
                }
            }
            todo[from..].reverse();
        }
        while let Some(step) = todo.pop() {
            let i = match step {
                See(i) => i,
                Hide(name) => { hidden.push(name); continue }
                Show(n) => { hidden.truncate(n); continue }
            };
            let mut change = |name: SymId| if !hidden.contains(&name) && !found.contains(&name) { found.push(name) };
            let from = todo.len();
            match &ast[i].kind {
                X::Block(ss, tail) => {
                    for &id in ss {
                        let mut cur = id;
                        while let Stmt::Defer(inner) = ast[cur].kind { cur = inner; }
                        match ast[cur].kind {
                            Stmt::Bind { name, value, .. } => todo.extend([See(value), Hide(name.kind)]),
                            Stmt::Assign(lhs, rhs) => {
                                let mut root = lhs;
                                while let Some((xs, at)) = self.element(root) { root = xs; todo.push(See(at)) }
                                if let Some((_, name, _)) = path(ast, root) { change(name.kind) }
                                todo.push(See(rhs));
                            }
                            Stmt::While(cond, body) => todo.extend([See(cond), See(body)]),
                            Stmt::For { iter, capture, body } =>
                                todo.extend([See(iter), Hide(capture.kind), See(body), Show(usize::MAX)]),
                            Stmt::Return(x) => todo.extend(x.map(See)),
                            Stmt::Defer(_) => unreachable!(),
                            Stmt::Eval(x) => todo.push(See(x)),
                        }
                    }
                    todo.extend(tail.map(See));
                    todo.push(Show(hidden.len()));
                    // A loop hides its item only in its body.
                    let mut depth = hidden.len();
                    for step in &mut todo[from..] {
                        match step {
                            Hide(_) => depth += 1,
                            Show(n) if *n == usize::MAX => { depth -= 1; *n = depth }
                            _ => {}
                        }
                    }
                }
                // What a function does when it is called changes nothing here.
                X::Lambda(..) => {}
                X::If { cond, capture, yes, no } => {
                    todo.push(See(*cond));
                    todo.extend(capture.map(|n| Hide(n.kind)));
                    todo.extend([See(*yes), See(*no), Show(hidden.len())]);
                }
                X::Match(x, _, _, arms) => {
                    todo.push(See(*x));
                    for arm in arms {
                        let mut pats = vec![arm.kind.pat];
                        pats.extend(arm.kind.ih.iter().flatten());
                        while let Some(p) = pats.pop() {
                            match &ast[p].kind {
                                Pattern::Path(p, None) if let [name] = p.as_slice() => todo.push(Hide(name.kind)),
                                Pattern::Path(_, Some(ps)) | Pattern::Tuple(ps) => pats.extend(ps),
                                Pattern::Field(_, p) => pats.push(*p),
                                _ => {}
                            }
                        }
                        todo.extend([See(arm.kind.body), Show(hidden.len())]);
                    }
                }
                _ if let Some(place) = marked(ast, i) => if let Some((_, name, _)) = path(ast, place) { change(name.kind) },
                X::Call(h, _) if let X::Project(obj, _) = ast[*h].kind && let Some((_, name, _)) = path(ast, obj)
                    && !hidden.contains(&name.kind) && !found.contains(&name.kind)
                    && slots.iter().any(|&s| self.lets[s].0 == Some(name.kind))
                    && matches!(self.callee(*h, 0)?, Some((Some(lends), Some(slot))) if lends.lent(slot)) =>
                {
                    found.push(name.kind);
                    todo.push(See(i));
                }
                _ => {
                    let mut inside = vec![];
                    parts(ast, i, &mut inside, &mut vec![]);
                    todo.extend(inside.into_iter().map(See));
                }
            }
            todo[from..].reverse();
        }
        Ok(slots.iter().copied().filter(|&id| self.lets[id].0.is_some_and(|n| found.contains(&n))).collect())
    }

    // # Calls

    /// What the function at the head of a call lends, and for a method, which
    /// parameter the value before the dot fills. Nothing for a name that isn't
    /// known, which has its own message.
    fn callee(&mut self, h: Index, d: usize) -> Result<Option<(Option<Lends>, Option<usize>)>> {
        match &self.ast[h].kind {
            X::Group(x) | X::Generic(x, ..) => self.callee(*x, d),
            X::Path(p) => {
                if let Some(group) = self.measured.and_then(|m| m.group) && let Some(which) = self.called(p) {
                    return Ok(Some((group.members[which].lends.clone(), None)))
                }
                if let Some(name) = p.last().filter(|_| p.len() == 1 || self.is_own(p)) {
                    let local = self.local(name.kind).map(|(i, _)| self.ctx.len() - 1 - i);
                    if self.lets.iter().any(|l| l.0 == Some(name.kind)) { return Ok(Some((None, None))) }
                    if let Some((own, lends)) = &self.own && *own == name.kind
                        && local.is_none_or(|l| self.is_callback(name.kind, l)) { return Ok(Some((Some(lends.clone()), None))) }
                    if local.is_some() { return Ok(Some((None, None))) }
                }
                let name = p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                Ok(self.module.lookup(&name).map(|id| (self.module.lends.get(&id).cloned(), None)))
            }
            &X::Project(obj, field) => {
                // An error here comes again when the call is elaborated.
                let found = self.undoing(|_| true, |el| el.member(obj, el.ast[field.kind], d))?;
                let Ok(Some((id, slot))) = found else { return Ok(None) };
                Ok(Some((self.module.lends.get(&id).cloned(), slot)))
            }
            _ => Ok(None),
        }
    }

    /// The declaration that `obj.field` means, and for a method, which parameter
    /// `obj` fills.
    fn member(&mut self, obj: Index, field: &str, d: usize) -> Result<Option<(u32, Option<usize>)>> {
        let (v, ty) = self.infer(obj, d)?;
        if let Some(m) = self.named_method(ty, field, d)? { return Ok(Some((m.id, Some(m.slot)))) }
        let written = ty;
        let ty = self.a.whnf(self.module, ty, d)?;
        if matches!(self.a.get(ty), Sort(_)) {
            let Some((v, ty)) = self.class_receiver(v, field)? else { return Ok(None) };
            return self.member_of((v, ty), field, None)
        }
        if matches!(self.a.head_of(ty), Var(_)) && let Some((v, ty)) = self.bound_receiver(ty, field)? { return self.member_of((v, ty), field, Some(0)) }
        if let Some(found) = self.member_of((v, ty), field, None)? { return Ok(Some(found)) }
        let Some((v, ty)) = self.instance_receiver(written, field)? else { return Ok(None) };
        self.member_of((v, ty), field, Some(0))
    }

    // `method` is where the value before the dot goes, if it isn't `v`: for an
    // operation of a class, `v` is the instance.
    fn member_of(&mut self, (v, ty): (E, E), field: &str, method: Option<usize>) -> Result<Option<(u32, Option<usize>)>> {
        let owner = match self.a.head_of(ty) {
            Global(id, _) => {
                let Some(f) = self.module.families.get(&id) else { return Ok(None) };
                let within = |f: &nominal::Family| f.projections.iter().position(|p| p == field);
                if let Some(i) = within(f) { return Ok(Some((id + if f.co { 1 } else { 2 } + i as u32, method))) }
                if !f.parents.is_empty() && let Some((_, ty)) = self.a.inherited(self.module, v, ty, |_, f| within(f).is_some())?
                    && let Global(id, _) = self.a.head_of(ty) && let Some(i) = within(&self.module.families[&id])
                { return Ok(Some((id + 2 + i as u32, method))) }
                if method.is_some() { return Ok(None) }
                return Ok(self.module.method(Some(id), &format!("{}::{field}", f.owner)).map(|m| (m, Some(self.module.receiver_slot(m, id).unwrap_or(0)))))
            }
            Nat => "Nat",
            Squash(_) => "Squash",
            _ => return Ok(None),
        };
        Ok(self.module.method(None, &format!("{owner}::{field}")).map(|id| (id, Some(0))))
    }

    /// Match the arguments of a call with what the function lends.
    fn loans(&mut self, call: Index, slots: &[usize], d: usize) -> Result<Option<Loans>> {
        let ast = self.ast;
        let X::Call(h, args) = &ast[call].kind else { return Ok(None) };
        let marks: Vec<_> = args.iter().map(|a| a.kind.value).filter(|&i| marked(ast, i).is_some()).collect();
        // Without a mark, only a method can change something.
        let receiver = match ast[*h].kind { X::Project(obj, _) => Some(obj), _ => None };
        if marks.is_empty() && !receiver.and_then(|obj| path(ast, obj))
            .is_some_and(|(_, name, _)| self.visible(name.kind).is_some_and(|id| slots.contains(&id))) { return Ok(None) }
        let name = callee_text(ast, *h);
        let Some((lends, slot)) = self.callee(*h, d)? else { return Ok(None) };
        let Some(lends) = lends else {
            let Some(&mark) = marks.first() else { return Ok(None) };
            let local = matches!(&ast[*h].kind, X::Path(p) if matches!(p.as_slice(), [n]
                if self.local(n.kind).is_some() || self.lets.iter().any(|l| l.0 == Some(n.kind))));
            return Err(tactics::err(if local {
                format!("`{name}` is a value here, and only a `fn` or a field says what it changes. \
                    Call it without `&mut` and use what it returns")
            } else { format!("`{name}` takes nothing as `&mut`") }).at(ast[mark].span))
        };
        if marks.is_empty() && !slot.is_some_and(|i| lends.lent(i)) { return Ok(None) }
        let mut given = vec![None; lends.params.len()];
        let mut next = 0;
        if let Some(own) = slot.and_then(|i| given.get_mut(i)) { *own = receiver; }
        for arg in args {
            let value = arg.kind.value;
            let at = match arg.kind.name {
                Some(n) => lends.params.iter().position(|p| p.0 == ast[n.kind]),
                None => { if slot == Some(next) { next += 1; } next += 1; Some(next - 1) }
            };
            let param = at.and_then(|i| lends.params.get(i));
            let about = param.filter(|p| p.0 != "_").map_or("this argument".into(), |p| format!("`{}`", p.0));
            let place = marked(ast, value);
            let shown = text(ast, place.unwrap_or(value));
            match (param.is_some_and(|p| p.1), place) {
                (true, None) => return Err(tactics::err(match shown {
                    Some(x) => format!("`{name}` changes {about}, so lend it: write `&mut {x}`"),
                    None => format!("`{name}` changes {about}, so this has to be a variable or a field of one, written with `&mut`"),
                }).at(ast[value].span)),
                (false, Some(_)) => return Err(tactics::err(format!("`{name}` doesn't change {about}. Write it without `&mut`"))
                    .at(ast[value].span)),
                _ => {}
            }
            if let Some(slot) = at.and_then(|i| given.get_mut(i)) { *slot = Some(place.unwrap_or(value)) }
        }
        let mut places = vec![];
        for (value, (param, lent)) in given.into_iter().zip(&lends.params) {
            if !lent { continue }
            places.push(value.ok_or_else(|| tactics::err(format!("this call of `{name}` lends nothing for `{param}`")).at(ast[call].span))?);
        }
        Ok(Some(Loans { lends, places, marks }))
    }

    /// Run the calls that lend, surely run and stand in `i`. Then elaborate
    /// `i` itself, where each of them is its answer.
    pub(super) fn lending<T>(&mut self, i: Index, slots: &mut [usize], d: usize,
        then: impl FnOnce(&mut Self, &mut [usize]) -> Result<T>) -> Result<T>
    {
        let known = self.ran.len();
        if !slots.is_empty() { self.lend_in(i, slots, d)? }
        let x = then(self, slots)?;
        self.ran.truncate(known);
        Ok(x)
    }

    fn lend_in(&mut self, i: Index, slots: &mut [usize], d: usize) -> Result<()> {
        let mut lent = vec![];
        for call in sure_steps(self.ast, i) {
            lent.extend(self.lend_one(call, slots, d).map_err(|e| e.at(self.ast[call].span))?);
        }
        self.read_before(i, &lent)
    }

    /// Run a call that lends, unless it did already. Return what it lends:
    /// the call, the place and the name of the variable.
    pub(super) fn lend_one(&mut self, call: Index, slots: &mut [usize], d: usize) -> Result<Vec<(Index, Index, SymId)>> {
        if self.ran.iter().any(|r| r.0 == call) { return Ok(vec![]) }
        let Some(loans) = self.loans(call, slots, d)? else { return Ok(vec![]) };
        let lent = loans.places.iter().filter_map(|&place| path(self.ast, place).map(|(at, name, _)| (call, at, name.kind))).collect();
        self.lend(call, loans, slots, d)?;
        Ok(lent)
    }

    /// The calls ran first. A value read before them would be the wrong one.
    pub(super) fn read_before(&self, i: Index, lent: &[(Index, Index, SymId)]) -> Result<()> {
        if lent.is_empty() { return Ok(()) }
        let mut todo = vec![i];
        while let Some(i) = todo.pop() {
            if let X::Path(p) = &self.ast[i].kind && let [name] = p.as_slice() && !lent.iter().any(|l| l.1 == i) {
                let at = self.ast[i].span;
                for &(call, _, root) in lent {
                    if root == name.kind && at.start < self.ast[call].span.start {
                        let x = self.ast[name.kind];
                        return Err(tactics::err(format!("`{x}` is read here before a call in the same statement changes it. \
                            Name the value first, as in `let before = {x};`")).at(at))
                    }
                }
            }
            let mut stmts = vec![];
            parts(self.ast, i, &mut todo, &mut stmts);
        }
        Ok(())
    }

    fn lend(&mut self, call: Index, loans: Loans, slots: &mut [usize], d: usize) -> Result<()> {
        let ast = self.ast;
        let places = loans.places.iter().map(|&at| self.place(at, slots, d, false).map_err(|e| e.at(ast[at].span)))
            .collect::<Result<Vec<_>>>()?;
        for (i, b) in places.iter().enumerate() {
            for a in &places[..i] {
                if a.slot != b.slot || !a.fields.iter().zip(&b.fields).all(|(x, y)| x == y) { continue }
                let (x, y) = (text(ast, a.at).unwrap(), text(ast, b.at).unwrap());
                return Err(tactics::err(if a.fields == b.fields && x == y {
                    format!("one call can't lend `{x}` twice, since only one of the new values could be kept")
                } else {
                    let (whole, part) = if a.fields.len() <= b.fields.len() { (x, y) } else { (y, x) };
                    format!("one call can't lend both `{whole}` and `{part}`, since `{part}` is part of `{whole}`")
                }).at(ast[b.at].span))
            }
        }
        let X::Call(h, _) = ast[call].kind else { unreachable!() };
        let open = self.open.len();
        self.open.extend(loans.marks);
        self.open.push(h);
        let mut rest = self.infer(call, d)?;
        self.open.truncate(open);
        let answer = if loans.lends.answers { self.next_part(&mut rest, d)? }
            else { (self.a.put(Triv(0))?, self.a.put(Unit(0))?) };
        for (i, place) in places.iter().enumerate() {
            let new = if i + 1 == places.len() { rest.0 } else { self.next_part(&mut rest, d)?.0 };
            self.give(place, new, slots, d)?;
        }
        self.ran.push((call, self.ctx.len(), answer));
        Ok(())
    }

    /// Take the first part off what a call returned.
    fn next_part(&mut self, rest: &mut (E, E), d: usize) -> Result<(E, E)> {
        let ty = self.a.whnf(self.module, rest.1, d)?;
        let first = self.part((rest.0, ty), "fst", d)?;
        *rest = self.part((rest.0, ty), "snd", d)?;
        Ok(first)
    }

    /// The answer of a call that ran already.
    pub(super) fn answered(&mut self, i: Index) -> Result<Option<(E, E)>> {
        let Some(&(_, depth, (x, ty))) = self.ran.iter().rev().find(|r| r.0 == i) else { return Ok(None) };
        let by = (self.ctx.len() - depth) as u32;
        Ok(Some((self.a.shift(x, by)?, self.a.shift(ty, by)?)))
    }

    /// `&mut place` where the call that lends it doesn't run as a statement.
    pub(super) fn lent_here(&mut self, i: Index, place: Index, d: usize) -> Result<(E, E)> {
        if self.open.contains(&i) { return self.infer_open(place, d) }
        let given = |e: &s::Node<X>| matches!(&e.kind, X::Call(_, args) if args.iter().any(|a| a.kind.value == i));
        if !self.ast.exprs.iter().any(given) {
            return Err(tactics::err("`&mut` goes on an argument of a call, which gives the new value back when it returns. Nothing else can hold what is lent"))
        }
        Err(self.unlendable(place).at(self.ast[place].span))
    }

    /// A method that changes its receiver may only run as a statement does.
    pub(super) fn may_change(&mut self, h: Index, id: u32, slot: usize) -> Result<()> {
        if self.open.contains(&h) || !self.module.lends.get(&id).is_some_and(|l| l.lent(slot)) { return Ok(()) }
        let mut at = h;
        while let X::Generic(x, ..) | X::Universes(x, _) | X::Group(x) = self.ast[at].kind { at = x }
        let X::Project(obj, field) = self.ast[at].kind else { return Ok(()) };
        if path(self.ast, obj).is_none() {
            return Err(tactics::err(format!("`{}` changes the value before the dot, so that has to be a variable or a field of one",
                self.ast[field.kind])).at(self.ast[obj].span))
        }
        Err(self.unlendable(obj).at(self.ast[obj].span))
    }

    /// Say why this can't be lent.
    fn unlendable(&self, place: Index) -> Box<Error> {
        let ast = self.ast;
        let Some((_, name, _)) = path(ast, place) else {
            let mut i = place;
            let element = loop {
                match &ast[i].kind {
                    X::Group(x) | X::Project(x, _) => i = *x,
                    X::Call(h, _) => break self.name(*h) == Some("Index"),
                    _ => break false,
                }
            };
            return tactics::err(if element {
                "an element can't be lent yet. Copy it with `let mut`, lend the copy, and put it back"
            } else { "only a variable or a field of one can be lent, and this is neither. Name it first with `let mut`" })
        };
        let x = ast[name.kind];
        let bound = self.lets.iter().any(|l| l.0 == Some(name.kind));
        tactics::err(if self.vars.contains(&name.kind) && bound {
            format!("`{x}` can't be changed here, since this may run later, more than once or not at all. \
                Make the call a statement of the block, or of an `if`, `match` or loop in it")
        } else if bound {
            format!("`{x}` can't be lent, since it isn't `mut`. Declare it with `let mut {x}`")
        } else if self.local(name.kind).is_some() {
            format!("`{x}` can't be lent, since it isn't `mut`. Copy it with `let mut {x} = {x};`, or if it is a parameter, take it as `{x}: &mut …`")
        } else { format!("unknown name `{x}`") })
    }

    // # Places

    pub(super) fn place(&mut self, at: Index, slots: &[usize], d: usize, assigned: bool) -> Result<Place> {
        let fail = |el: &Self| if assigned {
            Box::<Error>::from("assignment requires a local var in this block").at(el.ast[at].span)
        } else { el.unlendable(at) };
        let Some((_, name, fields)) = path(self.ast, at) else { return Err(fail(self)) };
        let slot = self.visible(name.kind).and_then(|id| slots.iter().position(|&s| s == id))
            .ok_or_else(|| fail(self))?;
        if self.module.record_info {
            self.note_let_ref(name.span, slots[slot], name.kind);
        }
        let (mut v, mut ty) = self.read_slot(slots[slot])?;
        let mut names = vec![];
        for field in fields {
            let key = self.ast[field.kind];
            loop {
                ty = self.a.whnf(self.module, ty, d)?;
                let (step, last) = match self.a.get(ty) {
                    Sigma(..) => match key {
                        "fst" | "0" => ("fst".to_owned(), true),
                        "snd" | "1" => ("snd".to_owned(), true),
                        _ => return Err(tactics::err("unknown projection").at(field.span)),
                    },
                    _ => {
                        let family = match self.a.head_of(ty) { Global(id, _) => self.module.families.get(&id).map(|f| (id, f)), _ => None };
                        let (family_id, f) = family.filter(|(_, f)| f.eta)
                            .ok_or_else(|| tactics::err(format!("`{key}` can't be lent: only a record has fields that can change")).at(field.span))?;
                        if f.projections.iter().any(|p| p == key) {
                            if self.module.record_info { self.note_member(field.span, family_id); }
                            (key.to_owned(), true)
                        } else {
                            let parent = self.module.parent_with(f, key)
                                .ok_or_else(|| tactics::err(format!("unknown field `{key}` on `{}`", f.owner)).at(field.span))?;
                            (f.projections[parent].clone(), false)
                        }
                    }
                };
                (v, ty) = self.part((v, ty), &step, d)?;
                names.push(step);
                if last { break }
            }
        }
        Ok(Place { slot, fields: names, at })
    }

    pub(super) fn place_type(&mut self, place: &Place, slots: &[usize], d: usize) -> Result<E> {
        let mut found = self.read_slot(slots[place.slot])?;
        for field in &place.fields { found = self.part(found, field, d)?; }
        Ok(found.1)
    }

    /// Give a place a new value.
    pub(super) fn give(&mut self, place: &Place, new: E, slots: &mut [usize], d: usize) -> Result<()> {
        let (old, ty) = self.read_slot(slots[place.slot])?;
        let value = self.with_part((old, ty), &place.fields, new, d).map_err(|e| e.at(self.ast[place.at].span))?;
        let old_slot = slots[place.slot];
        let name = self.lets[old_slot].0;
        let new_slot = self.lets.len();
        self.now(old_slot, new_slot);
        slots[place.slot] = new_slot;
        self.lets.push((name, self.ctx.len(), value, ty));
        if self.module.record_info && let Some(sym) = name {
            self.inherit_let_span(old_slot, new_slot, sym);
        }
        Ok(())
    }

    /// A field of a value. One that was just put in comes out as it is.
    pub(super) fn part(&mut self, (x, ty): (E, E), field: &str, d: usize) -> Result<(E, E)> {
        if let Some(found) = self.named_part(x, ty, field, d)? { return Ok(found) }
        let ty = self.a.whnf(self.module, ty, d)?;
        if let Sigma(a, b) = self.a.get(ty) {
            let fst = if let Pair(_, x, _) = self.a.get(x) { x } else { self.a.put(Fst(x))? };
            if field == "fst" { return Ok((fst, a)) }
            let snd = if let Pair(_, _, y) = self.a.get(x) { y } else { self.a.put(Snd(x))? };
            return Ok((snd, self.a.sub(b, fst)?))
        }
        let (value, ty) = self.project(x, ty, field)?;
        if let (Global(id, _), args) = self.a.head_args(x) && let Some(owner) = self.module.built_by(id) {
            let f = &self.module.families[&owner];
            if f.eta && args.len() == f.params.len() + f.projections.len()
                && let Some(i) = f.projections.iter().position(|p| p == field) { return Ok((args[f.params.len() + i], ty)) }
        }
        Ok((value, ty))
    }

    /// The whole with another value for one of its parts.
    fn with_part(&mut self, (x, ty): (E, E), fields: &[String], new: E, d: usize) -> Result<E> {
        let Some((field, inner)) = fields.split_first() else { return Ok(new) };
        self.a.tick(d)?;
        if let Some((names, ty)) = self.a.part_names(self.module, ty)? && let Some(i) = names.iter().position(|n| n == field) {
            let path: Vec<_> = named::steps(i, names.len()).map(str::to_owned).chain(inner.iter().cloned()).collect();
            return self.with_part((x, ty), &path, new, d + 1)
        }
        let ty = self.a.whnf(self.module, ty, d)?;
        let old = self.part((x, ty), field, d)?;
        let new = self.with_part(old, inner, new, d + 1)?;
        if let Sigma(_, b) = self.a.get(ty) {
            ensure(field == "snd" || !self.a.depends_on(b, 0, d)?, "the first part can't be lent by itself, since the type of the second depends on it")?;
            let [a, b] = ["fst", "snd"].map(|f| if f == field { Ok(new) } else { self.part((x, ty), f, d).map(|p| p.0) });
            return self.a.put(Pair(ty, a?, b?))
        }
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Err("expected record".into()) };
        let f = &self.module.families[&id];
        let ctor = f.constructor()?;
        let head = self.a.put(Global(ctor, ls))?;
        let mut whole = self.a.apply(head, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for other in &f.projections {
            let Pi(dom, cod) = self.a.get(t) else { return Err("expected field".into()) };
            let arg = if other == field { new } else {
                let (value, actual) = self.part((x, ty), other, d)?;
                self.a.attempt(self.module, actual, dom, true).map_err(|e| {
                    if e.is_resource_error() { return e }
                    tactics::err(format!("`{field}` can't be lent by itself, since `{other}` of `{}` says something about it. \
                        Lend the whole record", f.owner))
                })?;
                value
            };
            whole = self.a.put(App(whole, arg))?;
            t = self.a.sub(cod, arg)?;
        }
        Ok(whole)
    }

    // # Ends

    /// The slots inside an arm of a `match`. One that the match generalized is
    /// another variable there.
    fn entered(&mut self, slots: &[usize]) -> Result<Vec<usize>> {
        let mut inside = vec![];
        for &slot in slots {
            let (name, depth, value, _) = self.lets[slot];
            let mut now = slot;
            if let Var(i) = self.a.get(value) {
                let first = depth - 1 - i as usize;
                let mut level = first;
                for &(old, new) in &self.moved { if old == level || old == first { level = new } }
                if level != first {
                    let by = (self.ctx.len() - level) as u32;
                    let (v, ty) = (self.a.put(Var(by - 1))?, self.a.shift(self.ctx[level].1, by)?);
                    // A binder of the pattern can hide the variable.
                    let name = name.filter(|&n| self.visible(n) == Some(slot) || self.ctx[level].0 == Some(n));
                    now = self.lets.len();
                    self.lets.push((name, self.ctx.len(), v, ty));
                    if self.module.record_info && let Some(sym) = name {
                        self.inherit_let_span(slot, now, sym);
                    }
                }
            }
            inside.push(now);
        }
        Ok(inside)
    }

    /// An expression whose value goes on together with those of the slots.
    pub(super) fn ending(&mut self, i: Index, goal: E, end: &Ending, d: usize) -> Result<E> {
        let before = self.left_slots();
        let x = self.ending_inner(i, goal, end, d + 1).map_err(|e| e.at(self.ast[i].span));
        self.put_back(before);
        x
    }

    fn ending_inner(&mut self, i: Index, goal: E, end: &Ending, d: usize) -> Result<E> {
        self.a.tick(d)?;
        if let X::Group(x) = self.ast[i].kind { return self.ending(x, goal, end, d) }
        let (start, guesses, defer_base) = (self.lets.len(), self.guessed.len(), self.defers.len());
        let mut slots = end.slots.clone();
        let within = |slots: &[usize]| Ending { slots: slots.to_vec(), ..end.clone() };
        let leaves = self.can_leave(i);
        let joins = end.answers || !end.inside || leaves;
        let ran = (|| -> Result<E> {
            Ok(match &self.ast[i].kind {
                _ if leaves && let Some(x) = self.leaving_end(i, goal, end, d)? => x,
                X::Block(ss, tail) => {
                    let answer = if end.answers { Some(self.answer_type(goal, end, d)?) } else { None };
                    self.statements(ss, &mut slots, tail.zip(answer), d)?;
                    if let Some(tail) = tail { self.ending(*tail, goal, &within(&slots), d)? } else {
                        let unit = self.a.put(Unit(0))?;
                        if let Some(t) = answer { self.a.attempt(self.module, unit, t, true).map_err(|e| self.mismatch(e, t, unit))?; }
                        let value = self.a.put(Triv(0))?;
                        self.gathered(value, goal, &within(&slots), d)?
                    }
                }
                &X::If { cond, capture, yes, no } if joins => self.lending(cond, &mut slots, d, |el, slots| {
                    let c = el.condition(cond, d)?;
                    let end = within(slots);
                    el.choose(&c, goal, [yes, no], capture,
                        &mut |el, b, goal| el.ending(if b { yes } else { no }, goal, &end, d), d)
                })?,
                &X::Match(x, ..) if joins => self.lending(x, &mut slots, d, |el, slots| el.arms(i, goal, within(slots), d))?,
                _ if end.answers => {
                    let ty = self.answer_type(goal, end, d)?;
                    self.lending(i, &mut slots, d, |el, slots| {
                        let value = el.check(i, ty, d)?;
                        el.gathered(value, goal, &within(slots), d)
                    })?
                }
                _ => {
                    self.effect(i, &mut slots, true, d)?;
                    self.gathered(E::NAT, goal, &within(&slots), d)?
                }
            })
        })();
        self.defers.truncate(defer_base);
        let x = ran?;
        // The arm `{ t := t + 1; }` is `t + 1`, which is checked with the arm's type.
        let goal = self.a.zonk(goal)?;
        if let [(_, _, value, ty)] = self.lets[start..] && (value, ty) == (x, goal) { self.lets.pop(); }
        let x = self.closed_block(start, x, goal)?;
        self.lets.truncate(start);
        self.guessed.truncate(guesses);
        Ok(x)
    }

    /// A `match` whose arms all end like this.
    pub(super) fn arms(&mut self, i: Index, goal: E, end: Ending, d: usize) -> Result<E> { self.arms_to(i, goal, Ended { end, rest: None }, d) }

    pub(super) fn arms_to(&mut self, i: Index, goal: E, end: Ended<'a>, d: usize) -> Result<E> {
        let X::Match(_, _, _, arms) = &self.ast[i].kind else { unreachable!() };
        let known = self.ends.len();
        let end = std::rc::Rc::new(end);
        self.ends.extend(arms.iter().map(|a| (a.kind.body, end.clone())));
        let x = self.cases(i, Some(goal), d)?.0;
        self.ends.truncate(known);
        Ok(x)
    }

    /// The body of an arm.
    pub(super) fn arm_body(&mut self, i: Index, goal: E, d: usize) -> Result<E> {
        let Some(end) = self.ends.iter().rev().find(|e| e.0 == i).map(|e| e.1.clone()) else { return self.check(i, goal, d) };
        let (lets, before) = (self.lets.len(), self.left_slots());
        let slots = self.entered(&end.end.slots)?;
        // Those that this match doesn't change can be other variables in it too.
        for (&old, &new) in end.end.slots.iter().zip(&slots) { self.now(old, new) }
        for old in before.iter().flatten().filter(|id| !end.end.slots.contains(id)) {
            let new = self.entered(&[*old])?[0];
            self.now(*old, new);
        }
        let now = Ending { slots, ..end.end.clone() };
        let x = self.with_arm_goal(goal, |el| match &end.rest {
            Some(rest) => el.value_to(i, rest, goal, &now, d),
            None => el.ending(i, goal, &now, d),
        });
        self.put_back(before);
        self.lets.truncate(lets);
        x
    }

    pub(super) fn answer_type(&mut self, goal: E, end: &Ending, d: usize) -> Result<E> {
        if let Some(stays) = &end.stays {
            let state = self.staying(stays)?;
            let Sigma(a, _) = self.a.get(state) else { return Err("expected Pair".into()) };
            return Ok(a)
        }
        if end.count == 0 { return Ok(goal) }
        let goal = self.a.whnf(self.module, goal, d)?;
        match self.a.get(goal) {
            Sigma(a, _) if end.inside => Ok(a),
            _ if let [a, _] = self.a.head_args(goal).1[..] && !end.inside => Ok(a),
            _ => Err("expected Pair".into()),
        }
    }

    pub(super) fn gathered(&mut self, answer: E, goal: E, end: &Ending, d: usize) -> Result<E> {
        if self.defers.len() > end.defer_base {
            let (start, before) = (self.lets.len(), self.left_slots());
            let mut slots = end.slots.clone();
            let res = (|| -> Result<E> {
                if end.answers && !matches!(self.a.get(answer), Triv(_)) {
                    let ty = self.answer_type(goal, end, d)?;
                    self.lets.push((None, self.ctx.len(), answer, ty));
                }
                self.run_defers(end.defer_base, &mut slots, d)?;
                let end = Ending { slots, ..end.clone() };
                self.gathered_inner(answer, goal, &end, d)
            })();
            self.put_back(before);
            let x = res.and_then(|x| self.closed_block(start, x, goal));
            self.lets.truncate(start);
            return x
        }
        self.gathered_inner(answer, goal, end, d)
    }

    fn gathered_inner(&mut self, answer: E, goal: E, end: &Ending, d: usize) -> Result<E> {
        if let Some(stays) = &end.stays {
            let slots = &end.slots[..end.count];
            let ty = self.staying(stays)?;
            let x = if end.answers {
                let x = self.pack(slots)?.0;
                self.a.put(Pair(ty, answer, x))?
            } else { self.pack_as(slots, ty)? };
            return self.stayed(stays, slots, x, d)
        }
        if end.count == 0 { return if end.answers { Ok(answer) } else { self.a.put(Triv(0)) } }
        if end.inside {
            let slots = &end.slots[..end.count];
            if !end.answers { return self.pack_as(slots, goal) }
            let values = self.pack(slots)?.0;
            let goal = self.a.whnf(self.module, goal, d)?;
            return self.a.put(Pair(goal, answer, values))
        }
        let mut values = vec![];
        if end.answers { values.push(answer) }
        for &slot in &end.slots[..end.count] { values.push(self.read_slot(slot)?.0) }
        let (mut heads, mut goal) = (vec![], goal);
        for _ in 1..values.len() {
            goal = self.a.whnf(self.module, goal, d)?;
            let (Global(id, ls), args) = self.a.head_args(goal) else { return Err("expected Pair".into()) };
            let ctor = self.module.families.get(&id).ok_or("expected Pair")?.constructor()?;
            let head = self.a.put(Global(ctor, ls))?;
            heads.push(self.a.apply(head, &args)?);
            goal = *args.last().ok_or("expected Pair")?;
        }
        let mut x = values.pop().unwrap();
        while let Some(value) = values.pop() {
            let head = heads.pop().unwrap();
            x = match self.halves(value, x)? {
                Some(whole) => whole,
                None => self.a.apply(head, &[value, x])?,
            };
        }
        Ok(x)
    }

    /// The pair that these are the two parts of. A body that ends with a call
    /// that lends returns what the call does, and goals show it that way.
    pub(super) fn halves(&mut self, x: E, y: E) -> Result<Option<E>> {
        let ((Global(i, _), xs), (Global(j, _), ys)) = (self.a.head_args(x), self.a.head_args(y)) else { return Ok(None) };
        let (Some(&of), Some(&same)) = (xs.last(), ys.last()) else { return Ok(None) };
        let Some((id, 0)) = self.module.projection(i) else { return Ok(None) };
        let pair = Some(id) == self.module.library(PAIR, "Pair")
            && self.module.projection(j) == Some((id, 1))
            && self.module.families.get(&id).is_some_and(|f| f.eta && f.projections == ["fst", "snd"] && xs.len() == f.params.len() + 1 && ys.len() == xs.len());
        Ok((pair && self.a.same(of, same)?).then_some(of))
    }

    // # Statements

    /// Give a value that changes variables on the way, as `if c { f(&mut x) }
    /// else { 0 }` does, and leave those variables changed.
    pub(super) fn joined_value(&mut self, i: Index, expected: Option<E>, slots: &mut [usize], d: usize) -> Result<Option<(E, E)>> {
        let mut at = i;
        while let X::Group(x) = self.ast[at].kind { at = x }
        let branches = match &self.ast[at].kind {
            X::If { yes, no, .. } => vec![*yes, *no],
            X::Match(_, _, _, arms) => arms.iter().map(|a| a.kind.body).collect(),
            X::Block(ss, _) if !ss.is_empty() => vec![at],
            _ => return Ok(None),
        };
        if self.assigned(branches, slots)?.is_empty() { return Ok(None) }
        let mut inner = self.assigned(vec![at], slots)?;
        inner.retain(|&id| self.shown(id));
        let Some(ty) = expected else {
            let x = self.lets[inner[0]].0.unwrap();
            return Err(tactics::err(format!("this gives a value and also changes `{}`. Write the type of the value, as in `let r: T = …`",
                self.ast[x])).at(self.ast[i].span))
        };
        let joined = self.pack(&inner)?.1;
        let state = self.a.shift(joined, 1)?;
        let whole = self.a.put(Sigma(ty, state))?;
        let end = Ending { count: inner.len(), slots: inner.clone(), answers: true, inside: true, stays: None, defer_base: self.defers.len() };
        let x = self.ending(at, whole, &end, d)?;
        let rest = self.a.put(Snd(x))?;
        self.unpack((rest, joined), &inner, slots)?;
        Ok(Some((self.a.put(Fst(x))?, ty)))
    }

    /// An expression that stands as a statement, or `last` in a block that has
    /// no value to give.
    pub(super) fn effect(&mut self, i: Index, slots: &mut [usize], last: bool, d: usize) -> Result<()> {
        match self.ast[i].kind {
            X::Group(x) => return self.effect(x, slots, last, d),
            X::If { .. } => return self.if_statement(i, slots, d),
            X::Block(..) => return self.update(slots, vec![i], None,
                |el, inner, ty| el.ending(i, ty, &Ending::state(inner, el.defers.len()), d + 1)).map_err(|e| e.at(self.ast[i].span)),
            X::Path(ref p) if let [name] = p.as_slice() && matches!(self.ast[name.kind], "break" | "continue") && self.visible(name.kind).is_none() =>
                return Err(self.cannot_leave(self.ast[name.kind]).at(self.ast[i].span)),
            X::Match(x, ..) => return self.lending(x, slots, d, |el, slots| el.update(slots, vec![i], None,
                |el, inner, ty| el.arms(i, ty, Ending::state(inner, el.defers.len()), d + 1))).map_err(|e| e.at(self.ast[i].span)),
            _ => {}
        }
        let span = self.ast[i].span;
        self.lending(i, slots, d, |el, _| {
            if let Some((_, ty)) = el.answered(i)? {
                let ty = el.a.whnf(el.module, ty, d)?;
                if matches!(el.a.get(ty), Unit(_)) { return Ok(()) }
                let mut from = i;
                while let X::Try(x) | X::Group(x) = el.ast[from].kind { from = x }
                return Err(tactics::err(format!("{} also gives an answer, which would be lost here. Use it, or write `let _ = …`",
                    if let X::Call(h, _) = el.ast[from].kind { format!("`{}`", callee_text(el.ast, h)) } else { "this".into() })))
            }
            let callee = if let X::Call(h, args) = &el.ast[i].kind {
                // A place that can't be lent has its own reason, and so has a name that isn't known.
                let callee = el.callee(*h, d)?;
                if callee.is_none() || args.iter().any(|a| el.marked(a.kind.value).is_some()) { el.infer(i, d)?; }
                callee
            } else { None };
            if let Some((Some(lends), slot)) = &callee && !slot.is_some_and(|i| lends.lent(i)) {
                let lent: Vec<_> = lends.params.iter().filter(|p| p.1).map(|p| format!("`{}`", p.0)).collect();
                return Err(tactics::err(format!("this call returns the new value of {}, which would be lost here. Lend it with `&mut`",
                    if lent[0] == "`_`" { "what it takes".into() } else { lent.join(" and ") })))
            }
            let unit = el.a.put(Unit(0))?;
            if !last {
                // A better reason than the kind of expression comes first.
                if matches!(callee, Some((Some(_), _))) { el.check(i, unit, d)?; }
                if matches!(el.ast[i].kind, X::Call(..)) {
                    match el.tried(|el| el.infer(i, d))? {
                        Ok((v, ty)) => {
                            let ty = el.a.whnf(el.module, ty, d)?;
                            if matches!(el.a.get(ty), Unit(_)) {
                                el.lets.push((None, el.ctx.len(), v, unit));
                                return Ok(())
                            }
                        }
                        Err(e) if e.is_resource_error() || e.wants_more() || e.message.starts_with("omega:") => return Err(e),
                        Err(_) => {}
                    }
                }
                return Err(if let X::Call(h, _) = el.ast[i].kind {
                    tactics::err(format!("`{}` changes nothing that is lent to it, and what it gives would be lost here. Name it with `let`", callee_text(el.ast, h)))
                } else { "expected an `if` statement".into() })
            }
            let v = el.check(i, unit, d)?;
            el.lets.push((None, el.ctx.len(), v, unit));
            Ok(())
        }).map_err(|e| e.at(span))
    }
}
