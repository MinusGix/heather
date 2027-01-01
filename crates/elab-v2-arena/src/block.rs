//! A slot points at the latest immutable let for a mutable local. Branches
//! copy the indices, then return only the slots they inherited.
use super::{lend::Ending, *};
use s::Stmt;

impl Arena {
    /// The `let`s of a block and its value, if `x` is one as `closed_block` writes it.
    pub(super) fn block(&self, x: E) -> Option<(E, E)> {
        let App(f, lets) = self.get(x) else { return None };
        let App(f, value) = self.get(f) else { return None };
        (self.starts_block(f) && self.a_let(lets).is_some()).then_some((lets, value))
    }

    /// The value and the type in `(x: T)`, which is a `let` for its own value: `(λ y: T. y)(x)`.
    pub(super) fn typed(&self, t: E) -> Option<(E, E)> {
        let App(f, x) = self.get(t) else { return None };
        let Lam(ty, body) = self.get(f) else { return None };
        (self.get(body) == Var(0)).then_some((x, ty))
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

    /// `x` one binder further in, with that variable in the place of `v`.
    pub(super) fn in_place_of(&mut self, v: E, x: E) -> Result<E> {
        fn go(a: &mut Arena, v: E, x: E, depth: u32, memo: &mut HashMap<(E, u32), E>) -> Result<E> {
            a.tick(depth as usize)?;
            let closed = a.is_closed(v);
            if a.loose(x) <= depth && !closed { return Ok(x) }
            if a.loose(x) == (if closed { 0 } else { a.loose(v) + depth }) && matches!(a.get(x), App(..) | Pair(..)) && a.shift(v, depth)? == x { return a.put(Var(depth)) }
            if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
            let y = match a.get(x) {
                Var(i) => a.put(Var(if i < depth { i } else { i + 1 }))?,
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
        let id = self.lets.iter().rposition(|l| l.0 == Some(name) && l.1 <= self.ctx.len())?;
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
        let (start, guesses, defer_base) = (self.lets.len(), self.guessed.len(), self.defers.len());
        let mut slots = own.iter().map(|&j| self.variable(j)).collect::<Result<Vec<_>>>()?;
        // After a `have`, its name is a variable. A tactic would otherwise copy
        // the whole proof into each place that uses the name.
        let fact = ss.iter().position(|&id| matches!(self.ast[id].kind, Stmt::Bind { binding: s::Binding::Have, .. }));
        let result = (|| -> Result<(E, E)> {
            if let Some(at) = fact && slots.is_empty() {
                self.statements(&ss[..at], &mut slots, None, d)?;
                if slots.is_empty() && self.defers.len() == defer_base {
                    return self.after_fact(&ss[at..], tail, goal, d)
                }
                self.statements(&ss[at..], &mut slots, tail.zip(goal), d)?;
            } else { self.statements(ss, &mut slots, tail.zip(goal), d)?; }
            let mut ran_defers = false;
            let (x, ty) = match (tail, goal) {
                (Some(i), Some(t)) if !self.assigned(vec![i], &slots)?.is_empty() => {
                    ran_defers = true;
                    let end = Ending { slots: slots.clone(), count: 0, answers: true, inside: true, stays: None, defer_base };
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
            if !ran_defers && self.defers.len() > defer_base {
                if tail.is_some() && !matches!(self.a.get(x), Triv(_)) {
                    self.lets.push((None, self.ctx.len(), x, ty));
                }
                self.run_defers(defer_base, &mut slots, d)?;
            }
            Ok((x, ty))
        })();
        self.defers.truncate(defer_base);
        self.guessed.truncate(guesses);
        let (x, ty) = result?;
        self.close_block(start, (x, ty))
    }

    /// A block that starts with `have h: T := v;`, as `(λ h: T. …)(v)`.
    /// Consecutive `have` bindings are batched so `goal` is zonked and shifted once
    /// rather than shifted up and substituted down at every `have`.
    fn after_fact(&mut self, ss: &[s::StmtId], tail: Option<Index>, goal: Option<E>, d: usize) -> Result<(E, E)> {
        let orig_goal = goal.map(|t| self.a.zonk(t)).transpose()?;
        let outer = self.ctx.len();
        let mut facts = Vec::new();
        let mut next = 0usize;
        let run = (|| -> Result<(E, E)> {
            while next < ss.len()
                && let Stmt::Bind { binding: s::Binding::Have, name, ty, value } = self.ast[ss[next]].kind
            {
                let ty = ty.map(|ty| self.ty(ty, d).map_err(|e| self.one_part(e, (name, value), ty))).transpose()?.map(|ty| ty.0);
                let (v, ty) = self.right_side(value, ty, &mut [], d)?;
                let (v, ty) = (self.a.zonk(v)?, self.a.zonk(ty)?);
                self.ctx.push((Some(name.kind), ty));
                if self.module.record_info {
                    self.bind_ctx_span(self.ctx.len() - 1, name.kind, name.span);
                    self.note_inferred(name.span, ty);
                    self.note_scope(self.ast[ss[next]].span.end, self.block_end);
                }
                facts.push((v, ty));
                next += 1;
            }
            let shifted_goal = orig_goal.map(|t| self.a.shift(t, facts.len() as u32)).transpose()?;
            let (mut x, mut found) = self.local_block(&ss[next..], tail, shifted_goal, &[], d + 1)?;
            let keep_orig = orig_goal.is_some() && shifted_goal == Some(found);
            for (v, ty) in facts.into_iter().rev() {
                x = self.a.put(Lam(ty, x))?;
                x = self.a.put(App(x, v))?;
                if !keep_orig {
                    found = self.a.sub(found, v)?;
                }
            }
            Ok((x, if keep_orig { orig_goal.unwrap() } else { found }))
        })();
        self.ctx.truncate(outer);
        run
    }

    /// `let (a, b) := v; …` in a proof, where `a` is the first part of `v` and
    /// `b` the second. A match would forget that. It still is one if the pair is
    /// from a theorem, as nothing more is known about that, and for other types.
    pub(super) fn named_parts(&mut self, (x, ty): (E, E), arm: &s::Arm, goal: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        let (x, ty) = (self.a.zonk(x)?, self.a.zonk(ty)?);
        if let Global(id, _) = self.a.head_of(self.a.state_shown(self.module, x, false)) && self.module.built_by(id).is_none() && self.proves(id) { return Ok(None) }
        let mut parts = vec![];
        if !self.parts_of(arm.pat, (x, ty), &mut parts, d)? { return Ok(None) }
        let start = self.lets.len();
        // The kernel sees all of the value, also where a part has no name.
        self.lets.push((None, self.ctx.len(), x, ty));
        for (name, x, ty) in parts {
            let let_id = self.define(name.kind, x, ty);
            self.record_binder_ty(name.span, ty);
            if self.module.record_info {
                self.bind_let_span(let_id, name.kind, name.span, true);
                self.note_inferred(name.span, ty);
            }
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
            if self.module.record_info {
                for &p in pats {
                    if let s::Pattern::Field(field_name, _) = ast[p].kind {
                        self.note_member(field_name.span, id);
                    }
                }
            }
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
                Stmt::Defer(inner) => {
                    if let Some((word, span)) = super::leave::defer_exit(self.ast, inner) {
                        return Err(tactics::err(format!("`{word}` is not allowed inside `defer`")).at(span))
                    }
                    self.defers.push(inner);
                }
                Stmt::Eval(i) => {
                    self.stays_here(i)?;
                    self.effect(i, slots, false, d)?;
                }
            }
        }
        Ok(())
    }

    /// Run deferred statements from `from` in LIFO order, updating `slots` and
    /// propagating slot changes to active leaving targets.
    pub(super) fn run_defers(&mut self, from: usize, slots: &mut [usize], d: usize) -> Result<()> {
        if self.defers.len() <= from { return Ok(()) }
        let to_run: Vec<s::StmtId> = self.defers[from..].iter().rev().copied().collect();
        let saved_defers = std::mem::take(&mut self.defers);
        let orig_slots = slots.to_vec();
        let mut active = slots.to_vec();
        // Also expose currently visible `let mut` local slots so deferred statements
        // can mutate local mutable variables (e.g. `pop(&mut files)`).
        for id in (0..self.lets.len()).rev() {
            if let Some(name) = self.lets[id].0
                && self.vars.contains(&name)
                && self.shown(id)
                && !active.contains(&id)
            {
                active.push(id);
            }
        }
        let res = self.outside(|el| el.statements(&to_run, &mut active, None, d));
        self.defers = saved_defers;
        res?;
        slots.copy_from_slice(&active[..orig_slots.len()]);
        for (&old, &new) in orig_slots.iter().zip(slots.iter()) {
            if old != new { self.now(old, new) }
        }
        Ok(())
    }

    /// The name that a `let` gives to its value.
    pub(super) fn bound(&mut self, id: s::StmtId, (v, t): (E, E), typed: bool, value: Index, slots: &mut Vec<usize>) {
        let stmt = &self.ast[id];
        let Stmt::Bind { binding, name, .. } = stmt.kind else { unreachable!() };
        self.note_guess(id, name.kind, typed, value);
        let id = self.define(name.kind, v, t);
        self.record_binder_ty(name.span, t);
        if binding == s::Binding::Var { slots.push(id); self.vars.push(name.kind); }
        if self.module.record_info {
            self.bind_let_span(id, name.kind, name.span, true);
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
            let sym = self.lets[*slot].0.unwrap();
            let new = self.define(sym, value, ty);
            if self.module.record_info {
                self.inherit_let_span(*slot, new, sym);
            }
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
        self.choose(&c, ty, [yes, no], capture,
            &mut |el, b, goal| el.ending(if b { yes } else { no }, goal, &Ending::state(slots, el.defers.len()), d), d)
    }
}
