//! A slot points at the latest immutable let for a mutable local. Branches
//! copy the indices, then return only the slots they inherited.
use super::{lend::Ending, *};
use s::Stmt;
use heather_k1::hash::HashSet;

impl Arena {
    /// The `let`s of a block and its value, if `x` is one as `closed_block` writes it.
    pub(super) fn block(&self, x: E) -> Option<(E, E)> {
        let App(f, lets) = self.get(x) else { return None };
        let App(f, value) = self.get(f) else { return None };
        (self.starts_block(f) && self.a_let(lets).is_some()).then_some((lets, value))
    }

    /// Whether this is `λ x: T. λ _: Unit. x`.
    pub(super) fn starts_block(&self, f: E) -> bool {
        let Lam(_, body) = self.get(f) else { return false };
        matches!(self.get(body), Lam(unit, x) if matches!(self.get(unit), Unit(_)) && self.get(x) == Var(1))
    }

    /// The first `let` of a block and those after it: the function
    /// `λ _: T. λ u: Unit. u`, the value, and the others.
    pub(super) fn a_let(&self, x: E) -> Option<(E, E, E)> {
        let App(f, rest) = self.get(x) else { return None };
        let App(f, value) = self.get(f) else { return None };
        let Lam(_, body) = self.get(f) else { return None };
        let Lam(unit, same) = self.get(body) else { return None };
        (matches!(self.get(unit), Unit(_)) && self.get(same) == Var(0)).then_some((f, value, rest))
    }
}

/// The value of each `let`, and its type.
type Lets = Vec<(E, E)>;

/// Where the values of some `let`s are used.
#[derive(Default)]
struct Uses {
    values: Vec<E>,
    /// Whether to look for it. A type or a function costs nothing to compute.
    wanted: Vec<bool>,
    /// Whether it needs a variable.
    bound: Vec<bool>,
    /// The values as they are written under so many binders.
    shifted: Vec<HashMap<E, usize>>,
    seen: HashSet<(E, u32, Runs)>,
}

/// How often a place in a function runs each time that the function does.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Runs { Once, Often }

impl Arena {
    /// The value `x: ty` of a block with these `let`s, each with its value and its
    /// type: `(λ x: ty. λ _: Unit. x)(x)(lets)`, where `lets` is
    /// `(λ _: T1. λ u: Unit. u)(v1)(…)` and ends with `triv`. So neither `x` nor any
    /// value is under a binder, and `ty` is written once.
    /// If `x` is the last of them, as in `{ let y: T = v; y }` and in `(v: T)`, its
    /// `let` is left out, and the block has the type that this names. Without others
    /// it is `(λ y: T. y)(v)`.
    ///
    /// Why that matters: a value is written out at every use. In a row of `if`s,
    /// each has the one before it in its `let`s and in its result. Terms at two
    /// depths would be two for the kernel, and it would look at the first one
    /// `2ⁿ` times. And `x` comes first, since `rw` takes the first place that fits.
    fn after_lets(&mut self, mut lets: &[(E, E)], x: E, ty: E) -> Result<E> {
        // Uses share the actual value. Keep even discarded versions and
        // unused proofs in the term so K1 checks deferred conversions.
        let mut ty = ty;
        match lets.split_last() {
            None => return Ok(x),
            Some((last, before)) if last.0 == x => (ty, lets) = (last.1, before),
            _ => {}
        }
        let ty = self.zonk(ty)?;
        if lets.is_empty() {
            let same = self.put(Var(0))?;
            let same = self.put(Lam(ty, same))?;
            return self.put(App(same, x))
        }
        self.has_lets = true;
        let [unit, same, first] = [Unit(0), Var(0), Var(1)].map(|n| self.put(n));
        let (unit, mut all) = (unit?, self.put(Triv(0))?);
        let rest = self.put(Lam(unit, same?))?;
        for &(v, t) in lets.iter().rev() {
            let g = self.put(Lam(t, rest))?;
            let g = self.put(App(g, v))?;
            all = self.put(App(g, all))?;
        }
        let f = self.put(Lam(unit, first?))?;
        let f = self.put(Lam(ty, f))?;
        let f = self.put(App(f, x))?;
        self.put(App(f, all))
    }

    /// The `let`s of a block as [Self::after_lets] writes it, its value, and its type.
    fn lets_before(&self, x: E) -> Option<(Lets, E, E)> {
        let (mut rest, value) = self.block(x)?;
        let App(f, _) = self.get(x) else { return None };
        let App(f, _) = self.get(f) else { return None };
        let Lam(ty, _) = self.get(f) else { return None };
        let mut lets = vec![];
        while let Some((f, v, others)) = self.a_let(rest) {
            let Lam(ty, _) = self.get(f) else { return None };
            lets.push((v, ty));
            rest = others;
        }
        Some((lets, value, ty))
    }

    /// `x` with a variable for each `let` that is used where it runs often, such
    /// as in `λ i => rows[i]`. The kernel remembers a value only for the same
    /// variables around it, so it would compute it again for each `i`.
    pub(super) fn bind_lets(&mut self, module: &Module, x: E, memo: &mut HashMap<E, E>, d: usize) -> Result<E> {
        self.tick(d)?;
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        // Each value is part of those after it. From the first one on, none is deep.
        let before = self.lets_before(x);
        if let Some((lets, ..)) = &before {
            for &(v, _) in lets { self.bind_lets(module, v, memo, d + 1)?; }
        }
        let node = self.get(x).map(|y, _| self.bind_lets(module, y, memo, d + 1))?;
        let mut y = self.put(node)?;
        let now = if y == x { before } else { self.lets_before(y) };
        if let Some((lets, body, of)) = now {
            let mut uses = Uses { bound: vec![false; lets.len()], ..Uses::default() };
            for &(v, ty) in &lets {
                uses.values.push(v);
                uses.wanted.push(self.loose(v) != 0 && matches!(self.get(v), App(..)) && !matches!(self.get(ty), Sort(_)));
            }
            if uses.wanted.contains(&true) {
                for &(v, _) in &lets { self.note_uses(module, v, 0, Runs::Once, &mut uses)?; }
                self.note_uses(module, body, 0, Runs::Once, &mut uses)?;
            }
            if uses.bound.contains(&true) {
                let (mut after, mut rest) = (vec![], body);
                for (&(v, ty), &bound) in lets.iter().zip(&uses.bound).rev() {
                    if !bound { after.insert(0, (v, ty)); continue }
                    rest = self.after_lets(&after, rest, of)?;
                    after.clear();
                    let body = self.in_place_of(v, rest)?;
                    let f = self.put(Lam(ty, body))?;
                    rest = self.put(App(f, v))?;
                }
                y = self.after_lets(&after, rest, of)?;
            }
        }
        memo.insert(x, y);
        Ok(y)
    }

    /// Whether an arm of this match runs once each time that the match does.
    /// Those of a recursion run for each part of the value.
    fn runs_arms_once(&self, module: &Module, head: solve::Node) -> bool {
        matches!(head, Rec(id, _) if module.recursors.get(&id).is_some_and(|f| !module.families[f].co && !module.families[f].recursive()))
    }

    /// Whether anything in `x` can run more than once: a function that isn't an
    /// arm of a match or given its argument right there.
    pub(super) fn repeats(&mut self, module: &Module, x: E) -> Result<bool> {
        let mut seen = HashSet::default();
        // With whether the body of the first `λ`s runs once.
        let mut todo = vec![(x, true)];
        while let Some((mut x, once)) = todo.pop() {
            while once && let Lam(_, body) = self.get(x) { x = body; }
            if !seen.insert(x) { continue }
            self.tick(0)?;
            match self.get(x) {
                Lam(..) => return Ok(true),
                App(..) => {
                    let (head, args) = self.head_args(x);
                    let arms = self.runs_arms_once(module, head);
                    todo.extend(args.into_iter().map(|y| (y, arms)));
                    let mut f = x;
                    while let App(g, _) = self.get(f) { f = g; }
                    todo.push((f, true));
                }
                node => { node.map(|y, _| { todo.push((y, false)); Ok(y) })?; }
            }
        }
        Ok(false)
    }

    /// Find the `wanted` values in `x` that are at a place that can run often.
    fn note_uses(&mut self, module: &Module, x: E, depth: u32, runs: Runs, uses: &mut Uses) -> Result<()> {
        self.tick(depth as usize)?;
        // The values have variables from outside, so a term without one has none of them.
        if self.loose(x) <= depth || !uses.seen.insert((x, depth, runs)) { return Ok(()) }
        if runs == Runs::Often {
            while uses.shifted.len() <= depth as usize {
                let k = uses.shifted.len() as u32;
                let mut here = HashMap::default();
                for (i, &v) in uses.values.iter().enumerate().filter(|&(i, _)| uses.wanted[i]) { here.insert(self.shift(v, k)?, i); }
                uses.shifted.push(here);
            }
            // It will be computed once, with everything in it.
            if let Some(&i) = uses.shifted[depth as usize].get(&x) { uses.bound[i] = true; return Ok(()) }
        }
        match self.get(x) {
            App(..) => {
                let (head, args) = self.head_args(x);
                let args = args.to_vec();
                let arms = self.runs_arms_once(module, head);
                for y in args { self.note_part(module, y, arms, depth, runs, uses)? }
                // `(λ y. b)(v)` runs `b` once.
                let mut f = x;
                while let App(g, _) = self.get(f) { f = g; }
                self.note_part(module, f, true, depth, runs, uses)
            }
            _ => self.note_part(module, x, false, depth, runs, uses),
        }
    }

    /// A part of a call. If it runs `once`, that holds for the bodies of its first `λ`s.
    fn note_part(&mut self, module: &Module, mut x: E, once: bool, mut depth: u32, runs: Runs, uses: &mut Uses) -> Result<()> {
        while once && let Lam(ty, body) = self.get(x) {
            self.note_uses(module, ty, depth, runs, uses)?;
            (x, depth) = (body, depth + 1);
        }
        match self.get(x) {
            App(..) => self.note_uses(module, x, depth, runs, uses),
            Lam(ty, body) => {
                self.note_uses(module, ty, depth, runs, uses)?;
                self.note_uses(module, body, depth + 1, Runs::Often, uses)
            }
            node => node.map(|y, under| { self.note_uses(module, y, depth + under, runs, uses)?; Ok(y) }).map(|_| ()),
        }
    }

    /// `x` one binder further in, with that variable in the place of `v`.
    pub(super) fn in_place_of(&mut self, v: E, x: E) -> Result<E> {
        fn go(a: &mut Arena, v: E, x: E, depth: u32, memo: &mut HashMap<(E, u32), E>) -> Result<E> {
            a.tick(depth as usize)?;
            if a.loose(x) <= depth { return Ok(x) }
            if a.loose(x) == a.loose(v) + depth && matches!(a.get(x), App(..) | Pair(..)) && a.shift(v, depth)? == x { return a.put(Var(depth)) }
            if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
            let y = match a.get(x) {
                Var(i) => a.put(Var(i + 1))?,
                node => { let node = node.map(|y, under| go(a, v, y, depth + under, memo))?; a.put(node)? }
            };
            memo.insert((x, depth), y);
            Ok(y)
        }
        go(self, v, x, 0, &mut HashMap::default())
    }
}

impl Elab<'_, '_> {
    pub(super) fn define(&mut self, name: SymId, value: E, ty: E) -> usize {
        let id = self.lets.len();
        self.lets.push((Some(name), self.ctx.len(), value, ty));
        id
    }

    pub(super) fn read_slot(&mut self, id: usize) -> Result<(E, E)> {
        let (_, depth, value, ty) = self.lets[id];
        let lift = (self.ctx.len() - depth) as u32;
        Ok((self.a.shift(value, lift)?, self.a.shift(ty, lift)?))
    }

    pub(super) fn visible(&self, name: SymId) -> Option<usize> {
        let id = self.lets.iter().rposition(|l| l.0 == Some(name))?;
        let depth = self.lets[id].1;
        (!self.ctx[depth..].iter().any(|x| x.0 == Some(name))).then_some(id)
    }

    /// Whether a slot is still what its name means here.
    pub(super) fn shown(&self, id: usize) -> bool { self.lets[id].0.is_some_and(|name| self.visible(name) == Some(id)) }

    fn close_block(&mut self, start: usize, (x, ty): (E, E)) -> Result<(E, E)> {
        let x = self.closed_block(start, x, ty);
        self.lets.truncate(start);
        Ok((x?, ty))
    }

    /// The value `x: ty` of a block with its `let`s, as [Arena::after_lets] writes it.
    pub(super) fn closed_block(&mut self, start: usize, x: E, ty: E) -> Result<E> {
        let lets: Vec<_> = self.lets[start..].iter().map(|&(_, _, value, ty)| (value, ty)).collect();
        self.a.after_lets(&lets, x, ty)
    }

    /// A block with a value. The parameters at `own` may change in it.
    pub(super) fn local_block(&mut self, ss: &[s::StmtId], tail: Option<Index>, goal: Option<E>,
        own: &[usize], d: usize) -> Result<(E, E)>
    {
        let (start, guesses) = (self.lets.len(), self.guessed.len());
        let mut slots = own.iter().map(|&j| self.variable(j)).collect::<Result<Vec<_>>>()?;
        // After a `have`, its name is a variable. A tactic would otherwise copy
        // the whole proof into each place that uses the name.
        let fact = ss.iter().position(|&id| matches!(self.ast[id].kind, Stmt::Bind { binding: s::Binding::Have, .. }));
        if let Some(at) = fact && slots.is_empty() {
            self.statements(&ss[..at], &mut slots, None, d)?;
            if slots.is_empty() {
                let (x, ty) = self.after_fact(&ss[at..], tail, goal, d)?;
                self.guessed.truncate(guesses);
                return self.close_block(start, (x, ty))
            }
            self.statements(&ss[at..], &mut slots, tail.zip(goal), d)?;
        } else { self.statements(ss, &mut slots, tail.zip(goal), d)?; }
        let (x, ty) = match (tail, goal) {
            (Some(i), Some(t)) if !self.assigned(vec![i], &slots)?.is_empty() => {
                let end = Ending { slots, count: 0, answers: true, inside: true, stays: None };
                (self.ending(i, t, &end, d)?, t)
            }
            (Some(i), Some(t)) => (self.check(i, t, d)?, t),
            (Some(i), None) => self.lending(i, &mut slots, d, |el, _| el.infer(i, d))?,
            (None, _) => {
                let unit = self.a.put(Unit(0))?;
                if let Some(t) = goal { self.a.attempt(self.module, unit, t, true)?; }
                (self.a.put(Triv(0))?, unit)
            }
        };
        self.guessed.truncate(guesses);
        self.close_block(start, (x, ty))
    }

    /// A block that starts with `have h: T := v;`, as `(λ h: T. …)(v)`.
    fn after_fact(&mut self, ss: &[s::StmtId], tail: Option<Index>, goal: Option<E>, d: usize) -> Result<(E, E)> {
        let Stmt::Bind { name, ty, value, .. } = self.ast[ss[0]].kind else { unreachable!() };
        let ty = ty.map(|ty| self.ty(ty, d).map_err(|e| self.one_part(e, (name, value), ty))).transpose()?.map(|ty| ty.0);
        let (v, ty) = self.right_side(value, ty, &mut [], d)?;
        let (v, ty) = (self.a.zonk(v)?, self.a.zonk(ty)?);
        let goal = goal.map(|t| self.a.shift(t, 1)).transpose()?;
        self.ctx.push((Some(name.kind), ty));
        if self.module.record_info {
            self.note_inferred(name.span, ty);
            self.note_scope(self.ast[ss[0]].span.end, self.block_end);
        }
        let rest = self.local_block(&ss[1..], tail, goal, &[], d + 1);
        self.ctx.pop();
        let (x, found) = rest?;
        let x = self.a.put(Lam(ty, x))?;
        Ok((self.a.put(App(x, v))?, self.a.sub(found, v)?))
    }

    /// `let (a, b) := v; …` in a proof, where `a` is the first part of `v` and
    /// `b` the second. A match would forget that. It still is one if the pair is
    /// from a theorem, as nothing more is known about that, and for other types.
    pub(super) fn named_parts(&mut self, (x, ty): (E, E), arm: &s::Arm, goal: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        let (x, ty) = (self.a.zonk(x)?, self.a.zonk(ty)?);
        if let Global(id, _) = self.a.head_of(x) && self.module.built_by(id).is_none() && self.proves(id) { return Ok(None) }
        let mut parts = vec![];
        if !self.parts_of(arm.pat, (x, ty), &mut parts, d)? { return Ok(None) }
        let start = self.lets.len();
        // The kernel sees all of the value, also where a part has no name.
        self.lets.push((None, self.ctx.len(), x, ty));
        for (name, x, ty) in parts {
            self.define(name.kind, x, ty);
            if self.module.record_info { self.note_inferred(name.span, ty); }
        }
        let (body, ty) = match goal {
            Some(goal) => (self.check(arm.body, goal, d)?, goal),
            None => self.infer(arm.body, d)?,
        };
        self.close_block(start, (body, ty)).map(Some)
    }

    /// The names in a pattern, with what each one is. False if the pattern
    /// can fail, or if a type isn't a record.
    fn parts_of(&mut self, pat: s::PatId, (x, ty): (E, E), out: &mut Vec<(s::Name, E, E)>, d: usize) -> Result<bool> {
        let ast = self.ast;
        let pats = match &ast[pat].kind {
            s::Pattern::Wild | s::Pattern::Rest => return Ok(true),
            s::Pattern::Path(path, None) if let &[name] = &path[..] => {
                let free = matches!(self.field_constructor(ty, ast[name.kind], d), Ok(false));
                if free { out.push((name, x, ty)); }
                return Ok(free)
            }
            s::Pattern::Tuple(pats) => pats,
            _ => return Ok(false),
        };
        let (mut x, mut ty) = (x, ty);
        let ordered;
        let mut left = &pats[..];
        if let Some(parts) = self.order_parts(pat, ty)? {
            ordered = parts.to_vec();
            left = &ordered;
        } else if self.by_name(pats) {
            ty = self.a.whnf(self.module, ty, d)?;
            let Global(id, _) = self.a.head_of(ty) else { return Ok(false) };
            let Some(family) = self.module.families.get(&id).filter(|f| f.eta) else { return Ok(false) };
            ordered = self.in_order(("mk", &family.projections), family.projections.len(), pats).map_err(|e| e.at(ast[pat].span))?;
            left = &ordered;
        }
        // In `(a, b, c)` the last part is itself `(b, c)`.
        while !left.is_empty() {
            self.a.tick(d)?;
            let Some(fields) = self.record_parts(x, ty, d)? else { return Ok(false) };
            if fields.len() < 2 || left.len() < fields.len() { return Ok(false) }
            let last = fields.len() - 1;
            let more = left.len() > fields.len();
            for (&pat, &field) in left.iter().zip(&fields[..if more { last } else { last + 1 }]) {
                if !self.parts_of(pat, field, out, d)? { return Ok(false) }
            }
            if !more { break }
            left = &left[last..];
            (x, ty) = fields[last];
        }
        Ok(true)
    }

    /// The parts of a pair or of another record, with their types.
    fn record_parts(&mut self, x: E, ty: E, d: usize) -> Result<Option<Vec<(E, E)>>> {
        let ty = self.a.whnf(self.module, ty, d)?;
        if let Sigma(first, second) = self.a.get(ty) {
            let (a, b) = match self.a.get(x) { Pair(_, a, b) => (a, b), _ => (self.a.put(Fst(x))?, self.a.put(Snd(x))?) };
            let second = self.a.supply(self.module, second, a)?;
            return Ok(Some(vec![(a, first), (b, second)]))
        }
        let Global(id, _) = self.a.head_of(ty) else { return Ok(None) };
        let Some(family) = self.module.families.get(&id).filter(|f| f.eta && f.indices == 0) else { return Ok(None) };
        // The parts of a record that is written out are those written there.
        let (head, args) = self.a.head_args(x);
        let written = matches!(head, Global(id, _) if family.has_constructor(id)) && args.len() == family.params.len() + family.projections.len();
        let mut fields = vec![];
        for (i, name) in family.projections.iter().enumerate() {
            let (part, ty) = self.a.projection(self.module, x, ty, name)?;
            fields.push((if written { args[family.params.len() + i] } else { part }, ty));
        }
        Ok(Some(fields))
    }

    pub(super) fn statements(&mut self, ss: &[s::StmtId], slots: &mut Vec<usize>, tail: Option<(Index, E)>,
        d: usize) -> Result<()>
    {
        for (j, &id) in ss.iter().enumerate() {
            self.a.tick(d)?;
            let stmt = &self.ast[id];
            match stmt.kind {
                Stmt::Bind { name, ty, value, .. } => {
                    let guessed = if ty.is_none() { self.guessed_type(id, d)? } else { None };
                    let expected = if let Some(i) = ty { Some(self.ty(i, d).map_err(|e| self.one_part(e, (name, value), i))?.0) }
                        else if guessed.is_some() { guessed }
                        else { tail.filter(|&(i, _)| j + 1 == ss.len()
                            && self.name(i) == Some(self.ast[name.kind])).map(|t| t.1) };
                    let (v, t) = self.right_side(value, expected, slots, d)?;
                    // Each use would fill in the solved holes of the value again,
                    // and of the values before it.
                    let (v, t) = (self.a.zonk(v)?, self.a.zonk(t)?);
                    self.bound(id, (v, t), expected.is_some(), value, slots);
                }
                Stmt::Assign(lhs, rhs) => {
                    let op = self.ast.syntax.iter().find_map(|x| match x { s::Surface::CompoundAssign(at, op) if *at == id => Some(self.ast[op.kind]), _ => None });
                    self.assign(lhs, &mut |el, ty, slots| match op {
                        Some(op) => el.lending(rhs, slots, d, |el, _| el.compound(op, lhs, rhs, ty, d)),
                        None => if let Some(x) = el.telling(lhs, rhs, d)? { Ok(x) } else { el.right_side(rhs, Some(ty), slots, d).map(|v| v.0) },
                    }, slots, d)?;
                    if self.module.record_info { self.note_scope(stmt.span.end, self.block_end); }
                }
                Stmt::Return(_) => return Err(self.cannot_leave("return").at(stmt.span)),
                Stmt::While(cond, body) => {
                    let measure = decreases::loop_measure(self.ast, id);
                    self.unchanging(cond, slots)?;
                    self.update(slots, vec![body], None, |el, inner, _| el
                        .library_loop(id, loops::Head::While(cond, measure), body, inner, None, d + 1)
                        .map_err(|e| e.at(stmt.span)))?;
                }
                Stmt::For { iter, capture, body } if let Some(from) = self.marked(iter) => {
                    self.source_loop(id, from, capture.kind, body, slots, d).map_err(|e| e.at(stmt.span))?;
                }
                Stmt::For { iter, capture, body } => {
                    self.lending(iter, slots, d, |el, slots| el.update(slots, vec![body], Some(capture.kind),
                        |el, inner, _| el.counted(iter, capture.kind, d + 1)
                            .and_then(|head| el.library_loop(id, head, body, inner, None, d + 1))
                            .map_err(|e| e.at(stmt.span))))?;
                }
                Stmt::Eval(i) => self.effect(i, slots, false, d)?,
            }
        }
        Ok(())
    }

    /// The name that a `let` gives to its value.
    pub(super) fn bound(&mut self, id: s::StmtId, (v, t): (E, E), typed: bool, value: Index, slots: &mut Vec<usize>) {
        let stmt = &self.ast[id];
        let Stmt::Bind { binding, name, .. } = stmt.kind else { unreachable!() };
        self.note_guess(id, name.kind, typed, value);
        let id = self.define(name.kind, v, t);
        if binding == s::Binding::Var { slots.push(id); self.vars.push(name.kind); }
        if self.module.record_info {
            self.note_inferred(name.span, t);
            self.note_scope(stmt.span.end, self.block_end);
        }
    }

    /// The condition of a loop only looks.
    pub(super) fn unchanging(&mut self, cond: Index, slots: &[usize]) -> Result<()> {
        let Some(&x) = self.assigned(vec![cond], slots)?.first() else { return Ok(()) };
        Err(tactics::err(format!("the condition of a loop can't change `{}`. Change it in the body", self.ast[self.lets[x].0.unwrap()])).at(self.ast[cond].span))
    }

    /// Give a place its new value: a variable, a field of one, or an element of
    /// either, as in `to.bytes[i] := v`.
    #[allow(clippy::type_complexity)]
    fn assign(&mut self, lhs: Index, value: &mut dyn FnMut(&mut Self, E, &mut [usize]) -> Result<E>, slots: &mut [usize], d: usize) -> Result<()> {
        self.a.tick(d)?;
        if let Some((xs, i)) = self.element(lhs) {
            let new = self.stored(xs, i, &mut |el, ty| value(el, ty, slots), d)?;
            return self.assign(xs, &mut |_, _, _| Ok(new), slots, d + 1)
        }
        let place = self.place(lhs, slots, d, true)?;
        let ty = self.place_type(&place, slots, d)?;
        let v = value(self, ty, slots)?;
        self.give(&place, v, slots, d)
    }

    /// `x op= v`.
    fn compound(&mut self, op: &str, lhs: Index, rhs: Index, ty: E, d: usize) -> Result<E> {
        let op = match op { "+" => Binary::Add, "-" => Binary::Sub, "*" => Binary::Mul, "/" => Binary::Div, _ => return Err("unsupported operator".into()) };
        let (x, found) = self.arithmetic(op, lhs, rhs, Some(ty), d)?;
        self.a.attempt(self.module, found, ty, true)?;
        Ok(x)
    }

    /// The value of a variable, after the calls in it that lend.
    pub(super) fn right_side(&mut self, i: Index, expected: Option<E>, slots: &mut [usize], d: usize) -> Result<(E, E)> {
        if let Some(found) = self.joined_value(i, expected, slots, d)? { return Ok(found) }
        // What a `let` binds has to make sense by itself, unless it has a type
        // with something unknown in it.
        let waiting = self.waiting && if let Some(t) = expected { self.a.unsolved(t)? != 0 } else { false };
        self.lending(i, slots, d, |el, _| el.while_waiting(waiting, |el| match expected {
            Some(t) => Ok((el.check(i, t, d)?, t)),
            None => el.infer(i, d),
        }))
    }

    /// An `if` as a statement.
    pub(super) fn if_statement(&mut self, i: Index, slots: &mut [usize], d: usize) -> Result<()> {
        let span = self.ast[i].span;
        let X::If { cond, .. } = self.ast[i].kind else { unreachable!() };
        self.lending(cond, slots, d, |el, slots| el.update(slots, vec![i], None,
            |el, inner, ty| el.branches(i, inner, ty, d + 1).map_err(|e| e.at(span))))
    }

    /// Give the variables that `inside` assigns new values, from a term for
    /// all of them together. One named `hidden` is another variable there.
    pub(super) fn update(&mut self, slots: &mut [usize], inside: Vec<Index>, hidden: Option<SymId>,
        state: impl FnOnce(&mut Self, &[usize], E) -> Result<E>) -> Result<()>
    {
        let mut inner = self.assigned(inside, slots)?;
        inner.retain(|&id| self.shown(id) && self.lets[id].0 != hidden);
        let ty = self.pack_named(&inner)?.1;
        let state = state(self, &inner, ty)?;
        // Even an empty state must check both branches.
        if inner.is_empty() { self.lets.push((None, self.ctx.len(), state, ty)); }
        self.unpack((state, ty), &inner, slots)
    }

    pub(super) fn pack(&mut self, slots: &[usize]) -> Result<(E, E)> {
        let Some((&last, rest)) = slots.split_last() else {
            return Ok((self.a.put(Triv(0))?, self.a.put(Unit(0))?))
        };
        let (mut value, mut ty) = self.read_slot(last)?;
        for &slot in rest.iter().rev() {
            let (x, a) = self.read_slot(slot)?;
            let b = self.a.shift(ty, 1)?;
            ty = self.a.put(Sigma(a, b))?;
            value = self.a.put(Pair(ty, x, value))?;
        }
        Ok((value, ty))
    }

    /// The same for a state that people see, after a loop, an `if` or a `match`: a pair of the
    /// library, with a type that says what the variables are called.
    pub(super) fn pack_named(&mut self, slots: &[usize]) -> Result<(E, E)> {
        let Some((&last, rest)) = slots.split_last().filter(|x| !x.1.is_empty()) else { return self.pack(slots) };
        let mut whole = self.read_slot(last)?;
        for &slot in rest.iter().rev() {
            let part = self.read_slot(slot)?;
            let both = self.paired(part, whole)?;
            whole = (self.halves(part.0, whole.0)?.unwrap_or(both.0), both.1);
        }
        let (value, ty) = whole;
        let names: Vec<_> = slots.iter().map(|&i| self.lets[i].0.map_or("_", |n| self.ast[n])).collect();
        Ok((value, self.with_names(&names, ty)?))
    }

    /// The values of the variables as a `ty`, which is one of these two.
    pub(super) fn pack_as(&mut self, slots: &[usize], ty: E) -> Result<E> {
        Ok(if matches!(self.a.get(ty), Sigma(..)) { self.pack(slots)? } else { self.pack_named(slots)? }.0)
    }

    /// `first` and `rest` of what `pack` or `pack_named` made.
    pub(super) fn first_and_rest(&mut self, state: E, ty: E) -> Result<[(E, E); 2]> {
        let ty = self.a.part_names(self.module, ty)?.map_or(ty, |t| t.1);
        Ok([self.part((state, ty), "fst", 0)?, self.part((state, ty), "snd", 0)?])
    }

    pub(super) fn unpack(&mut self, (mut state, mut whole): (E, E), visible: &[usize], slots: &mut [usize]) -> Result<()> {
        let mut remaining = visible.iter().peekable();
        for slot in slots {
            if remaining.peek().copied() != Some(&*slot) { continue }
            remaining.next();
            let last = remaining.peek().is_none();
            let ty = self.read_slot(*slot)?.1;
            let (value, more) = if last { (state, None) } else {
                let [first, rest] = self.first_and_rest(state, whole)?;
                (first.0, Some(rest))
            };
            let new = self.define(self.lets[*slot].0.unwrap(), value, ty);
            self.now(*slot, new);
            *slot = new;
            let Some(more) = more else { break };
            (state, whole) = more;
        }
        Ok(())
    }

    fn branches(&mut self, i: Index, slots: &[usize], ty: E, d: usize) -> Result<E> {
        let X::If { cond, capture, yes, no } = self.ast[i].kind else {
            return Err(Box::<Error>::from("expected an `if` statement").at(self.ast[i].span))
        };
        let c = self.condition(cond, d)?;
        self.choose(&c, ty, [yes, no], capture.map(|n| n.kind),
            &mut |el, b, goal| el.ending(if b { yes } else { no }, goal, &Ending::state(slots), d), d)
    }
}
