use super::*;

impl<'a> Elab<'a, '_> {
    /// Infer what this is, and compare it with what is expected.
    pub(crate) fn check_inferred(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let led = self.led == Some(i);
        if (led || self.module.forward.get()) && matches!(self.ast[i].kind, X::Call(..)) { self.aim = Some((t, led)); }
        let found = self.infer_open(i, d + 1)?;
        let found = self.with_rest(i, t, found, d)?;
        self.fits_goal(i, found, t, d, body)
    }

    /// Compare what this is with what is expected.
    pub(crate) fn fits_goal(&mut self, i: Index, (x, u): (E, E), t: E, d: usize, body: bool) -> Result<E> {
        if self.crossed(u, t)? && let Ok(Some(x)) = self.tried_bounded(200_000, |el| el.turned_to((x, u), t, d))? { return Ok(x) }
        if self.waiting && self.half_crossed(u, t)? { return Err(self.mismatch("type mismatch".into(), t, u)) }
        if let Some(state) = self.a.kept_state_type(self.module, t) && self.a.kept_state_type(self.module, u).is_none() && !self.a.open_head(u) {
            self.equate(u, state.plain).map_err(|e| self.mismatch(e, t, u).at(self.ast[i].span))?;
            return self.state_from(x, state, d)
        }
        if let Some(x) = self.on_states(x, u, t)? { return Ok(x) }
        // A solved declaration body is checked against this exact signature
        // by K1. Avoid normalizing both equality endpoints twice. Nested
        // checks and comparisons that could solve implicits still run here.
        if body && !self.module.explaining && matches!(self.a.get(t), Id(..)) && matches!(self.a.get(u), Id(..))
            && self.arms.is_empty() && self.a.finish().is_ok() && self.a.levels.finish().is_ok()
        {
            return Ok(x);
        }
        // An explicit reflexivity proof can have convertible endpoints
        // (e.g. a projection of a constructed record). Check its carrier
        // here and leave endpoint reduction to the kernel. A name says what
        // it proves, so that has to fit.
        if self.module.has_parents && let Global(from, _) = self.a.head_of(u)
            && self.module.families.get(&from).is_some_and(|f| !f.parents.is_empty())
            && let Global(to, _) = self.a.head_of(t) && from != to
            && let Some((parent, ty)) = self.a.inherited(self.module, x, u, |id, _| id == to)? {
            self.equate(ty, t)?;
            return Ok(parent);
        }
        // It may need the operations that instances supply.
        if !self.pending.is_empty() { self.resolve_known()?; }
        self.same_names(u, t).map_err(|e| e.at(self.ast[i].span))?;
        let waiting = self.a.waiting_count();
        const FIT_TRIAL: usize = 500_000;
        let capped = self.cap_fit == Some(i) && self.led != Some(i)
            && !self.module.forward.get() && !self.waiting
            && self.a.levels.fuel > FIT_TRIAL * 2;
        let run_fit = |el: &mut Self| -> Result<()> {
            let told = !el.pending.is_empty() && el.tried(|el| {
                ensure(el.instances_of_sides(u, t)?, "nothing new")?;
                el.equate(u, t)
            })?.is_ok();
            if told { Ok(()) } else { el.equate(u, t) }
        };
        let mut comparison = if capped {
            let kept = self.a.allot(FIT_TRIAL);
            let res = run_fit(self);
            self.a.give_back(kept);
            match res {
                Err(e) if e.message == "fuel" && !self.a.levels.stop.as_ref().is_some_and(Stop::asked) => {
                    self.fit_starved = true;
                    return Err(e);
                }
                other => other,
            }
        } else {
            run_fit(self)
        };
        if comparison.as_ref().is_err_and(|e| e.message == "type mismatch") && self.resolve_known()? {
            comparison = self.equate(u, t);
        }
        if comparison.is_ok() {
            let (ctx, span) = (&*self.ctx, self.ast[i].span);
            self.a.note_waiting(waiting, || solve::Awaited { span, expected: t, found: u, ctx: ctx.clone() });
        }
        // Nothing around this call can still say which type `≈` is about.
        if comparison.is_ok() && !self.waiting && !self.pending.is_empty() && self.a.types_from_equations(self.module)? { self.resolve_known()?; }
        if comparison.as_ref().is_err_and(|e| e.message == "type mismatch") {
            let goal = self.a.whnf(self.module, t, d)?;
            if matches!(self.a.get(goal), Sort(_)) && let Some(claim) = self.as_claim(i, x, u, d)? {
                let level = self.carrier_level(claim, d)?;
                let sort = self.a.put(Sort(level))?;
                self.equate(sort, goal)?;
                return Ok(claim)
            }
            self.refuse_claim(i, goal)?;
            if let Some(x) = self.fitted(x, u, t, d)? { return Ok(x) }
            if let Some(x) = self.turned_to((x, u), t, d)? { return Ok(x) }
            if let Some(x) = self.across_bars((x, u), t, d)? { return Ok(x) }
        }
        if !matches!(self.ast[i].kind, X::Path(_)) && let Refl(carrier, _) = self.a.get(x)
            && let Id(expected, _, _) = self.a.get(t)
            && comparison.as_ref().is_err_and(|e| e.message == "type mismatch")
        {
            self.equate(carrier, expected)?;
        } else {
            comparison.map_err(|e| {
                let mut e = self.mismatch(e, t, u);
                if e.message == "type mismatch" && self.module.tells_all() && let Some(way) = self.could_go_up(i, t, u) && let Some(shown) = &e.shown {
                    e.shown = Some(format!("{shown}\n{way}").into());
                }
                e
            })?;
        }
        Ok(x)
    }

    /// Find the instances that one side of an equation tells and the other needs. In
    /// `fold(op, xs) == fold_by(op, laws.unit, xs)`, the left side says what `op` is, and only
    /// its laws say what `laws.unit` is. Without them the right side would be unfolded.
    /// Whether there were any.
    pub(crate) fn instances_of_sides(&mut self, u: E, t: E) -> Result<bool> {
        let (u, t) = (self.a.solved(u), self.a.solved(t));
        let (Id(_, a, b), Id(_, x, y)) = (self.a.get(u), self.a.get(t)) else { return Ok(false) };
        for (a, x) in [(a, x), (b, y)] {
            if self.a.unsolved(a)? + self.a.unsolved(x)? == 0 { continue }
            self.a.scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
            let compared = self.a.within(|solver| {
                if !self.module.certain.get() && let Some((l, r)) = solver.projected_calls(self.module, a, x) {
                    let rest = solver.hold_back();
                    let guess = solver.attempt(self.module, l, r, false);
                    solver.give_back(rest);
                    if guess.is_ok() {
                        self.module.presumed.set(true);
                        return Ok(())
                    }
                }
                solver.attempt(self.module, a, x, true)
            });
            self.a.scope.clear();
            if compared.is_ok() && self.resolve_known()? { return Ok(true) }
        }
        Ok(false)
    }

    /// `_(first = x, second = y)`, a value of the record that is expected here.
    pub(crate) fn expected_record(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let (head, params) = self.a.head_args(goal);
        let family = if let Global(id, _) = head { self.module.families.get(&id).filter(|f| f.eta) } else { None };
        let (Some(family), Global(family_id, ls)) = (family, head) else {
            return Err(self.report_goal("`_(field = …)` needs an expected record type", goal));
        };
        let (ctor, fields) = (family.constructor()?, family.projections.clone());
        for (i, arg) in args.iter().enumerate() {
            let Some(name) = arg.kind.name else { return Err(tactics::err("expected `field = value`").at(arg.span)) };
            let key = self.ast[name.kind];
            if !fields.iter().any(|f| f == key) { return Err(tactics::err(format!("unknown field `{key}`")).at(name.span)) }
            if args[..i].iter().any(|a| a.kind.name.is_some_and(|n| self.ast[n.kind] == key)) {
                return Err(tactics::err(format!("duplicate field `{key}`")).at(name.span));
            }
            if self.module.record_info {
                self.note_member(name.span, family_id);
            }
        }
        let mut x = self.a.put(Global(ctor, ls))?;
        x = self.a.apply(x, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for field in &fields {
            let arg = args.iter().find(|a| a.kind.name.is_some_and(|n| self.ast[n.kind] == field.as_str()))
                .ok_or_else(|| tactics::err(format!("missing required field `{field}`")))?;
            let Pi(dom, rest) = self.a.get(t) else { return Err("bad record fields".into()) };
            let value = self.argument(arg.kind.value, (dom, rest.into()), d)?;
            x = self.a.put(App(x, value))?;
            t = self.a.sub(rest, value)?;
        }
        Ok(x)
    }

    /// The constructor of the library's `Pair` at a type's parameters, with
    /// its type, if the type is one.
    pub(crate) fn library_pair(&mut self, ty: E) -> Result<Option<(E, E)>> {
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Ok(None) };
        if self.module.known("Pair") != Some(id) || params.len() != 2 { return Ok(None) }
        let Some(ctor) = self.module.families.get(&id).filter(|f| f.eta).and_then(|f| f.constructor().ok()) else { return Ok(None) };
        let make = self.a.put(Global(ctor, ls))?;
        let make = self.a.apply(make, &params)?;
        let ty = self.a.fields(self.module, ctor, ls, &params)?;
        Ok(Some((make, ty)))
    }

    // Recover the universe of an already elaborated carrier. A neutral
    // carrier gets its sort from the head signature instantiated at its spine.
    /// A type found for a hole says which universe the hole is in.
    pub(crate) fn link_universes(&mut self) -> Result<()> {
        if self.a.levels.finish().is_ok() { return Ok(()) }
        let depth = self.ctx.len();
        for m in (0..self.a.hole_count()).rev() {
            let Some((mut ty, mut value)) = self.a.open_sort_hole(m)? else { continue };
            while let (Pi(a, b), Lam(_, body)) = (self.a.get(ty), self.a.get(value)) {
                self.ctx.push((None, a));
                (ty, value) = (b, body);
            }
            let unified = if let Sort(level) = self.a.get(ty) && !self.a.levels.is_closed(level)?
                && let Ok(actual) = self.carrier_level(value, 0)
            {
                self.a.levels.unify(actual, level)
            } else { Ok(()) };
            self.ctx.truncate(depth);
            unified?;
        }
        Ok(())
    }

    pub(crate) fn carrier_level(&mut self, t: E, d: usize) -> Result<u32> {
        self.a.tick(d)?;
        let t = self.a.whnf(self.module, t, d)?;
        match self.a.get(t) {
            Nat => Ok(0),
            Empty(l) | SEmpty(l) | Unit(l) => Ok(l),
            Squash(a) => self.carrier_level(a, d + 1),
            Sort(l) => self.a.levels.add(l, 1),
            Id(a, ..) | SEq(a, ..) => self.carrier_level(a, d + 1),
            Pi(a, b) | Sigma(a, b) => {
                let l = self.carrier_level(a, d + 1)?;
                self.ctx.push((None, a));
                let r = self.carrier_level(b, d + 1);
                self.ctx.pop();
                self.a.levels.max(l, r?)
            }
            _ => {
                let ty = self.neutral_type(t, d + 1)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                match self.a.get(ty) {
                    Sort(l) => Ok(l),
                    _ => Err("expected type".into()),
                }
            }
        }
    }
    pub(crate) fn neutral_type(&mut self, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        match self.a.get(t) {
            Var(i) => {
                let (_, ty) = self.ctx.iter().rev().nth(i as usize).ok_or("scope")?;
                self.a.shift(*ty, i + 1)
            }
            Global(id, ls) | Rec(id, ls) => {
                // Pending arithmetic has a checked signature in the staging
                // arena before its slots are committed to `db`.
                if id as usize >= self.module.len() && self.module.has_staged() && ls == 0 {
                    use heather_k1_tactics::KernelEnv;
                    let entry = self.module.decl(id)?;
                    return self.a.proof(self.module, &entry.ty, &mut HashMap::default(), d);
                }
                let ty = self.module.db.borrow().decl_type(id).map_err(|_| "invalid global")?;
                self.a.import(self.module, ty, ls, d)
            }
            Meta(m) => Ok(self.a.meta_type(m)),
            ElimNat(motive, _, _, x) | ElimEmpty(motive, x) | ElimSEmpty(motive, x) =>
                self.a.put(App(motive, x)),
            J(motive, _, proof) => {
                let path = self.neutral_type(proof, d + 1)?;
                let path = self.a.whnf(self.module, path, d)?;
                let Id(_, _, right) = self.a.get(path) else { return Err("expected Id proof".into()) };
                self.a.apply(motive, &[right, proof])
            }
            App(f, x) => {
                let ty = self.neutral_type(f, d + 1)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                let Pi(_, b) = self.a.get(ty) else { return Err("expected function".into()) };
                self.a.sub(b, x)
            }
            Fst(pair) | Snd(pair) => {
                let ty = self.neutral_type(pair,d+1)?;
                let ty = self.a.whnf(self.module,ty,d)?;
                let Sigma(a,b) = self.a.get(ty) else { return Err("expected Sigma".into()) };
                if matches!(self.a.get(t), Fst(_)) { return Ok(a) }
                let fst = self.a.put(Fst(pair))?;
                self.a.sub(b,fst)
            }
            _ => Err("expected type".into()),
        }
    }
    pub(crate) fn identity(&mut self, carrier: Option<Index>, x: Index, y: Index, d: usize) -> Result<(E, E)> {
        let (a, x, l) = if let Some(i) = carrier {
            let (a, l) = self.ty(i, d)?;
            (a, self.check(x, a, d)?, l)
        } else if self.second_tells(x, y) && let Ok((y, a)) = self.tried(|el| el.infer(y, d))? {
            let x = self.check(x, a, d)?;
            let level = self.carrier_level(a, d)?;
            return Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(level))?));
        } else {
            let (i, (x, a)) = (x, self.infer(x, d)?);
            // The other side can tell the type of a number.
            if a == E::NAT && self.guess_of(i).is_some() && !self.only_numbers(y) && self.guess_of(y).is_none()
                && let Ok((_, other)) = self.tried(|el| el.infer(y, d))? { self.reconsider(i, other, d)? }
            (a, x, self.carrier_level(a, d)?)
        };
        let y = self.check(y, a, d)?;
        Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(l))?))
    }
    pub(crate) fn infer(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let base = (self.late.len(), self.guesses.len());
        let x = self.infer_open(i, d);
        if let Ok((x, _)) = x { self.wrote(x, i) }
        self.close(base, x, d)
    }

    // Infer, leaving open arguments to a caller that knows the expected type.
    pub(crate) fn infer_open(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let res = if trace::watched() {
            self.traced("infer", Some(i), String::new(), |el| el.infer_inner(i, d).map_err(|e| e.at(el.ast[i].span)))
        } else {
            self.infer_inner(i, d).map_err(|e| e.at(self.ast[i].span))
        };
        let res = match res { Ok((x, ty)) if let Some(state) = self.a.kept_state_type(self.module, ty) => self.variables_of(x, state), res => res };
        if let Ok((_, ty)) = &res {
            if self.module.record_info {
                self.note_inferred(self.ast[i].span, *ty);
            }
            self.record_expr_ty(i, *ty);
        }
        res
    }
    pub(crate) fn infer_inner(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.a.tick(d)?;
        let d = d + 1;
        if matches!(self.ast[i].kind, X::Call(..) | X::Try(_)) {
            if !self.ran.is_empty() && let Some(answer) = self.answered(i)? { return Ok(answer) }
            if let Some(place) = self.marked(i) { return self.lent_here(i, place, d) }
        }
        let (x, t) = match &self.ast[i].kind {
            X::By(block) => return self.by_alone(*block, d),
            X::Hole(_) => return Err("unsolved hole (its type is not known here)".into()),
            X::Try(_) => return Err(self.cannot_leave("?")),
            &X::Group(x) => {
                let found = self.infer_open(x, d)?;
                if self.is_named_goal(i, x) { self.only_a_proof(i, found.1)?; }
                return Ok(found)
            }
            X::Block(ss, tail) => {
                let prev = std::mem::replace(&mut self.block_end, self.ast[i].span.end);
                let out = self.local_block(ss, *tail, None, &[], d);
                self.block_end = prev;
                return out;
            }
            X::Match(_, n, ..) if n.is_empty() => {
                return self.cases(i, None, d);
            }
            &X::If { cond, capture, yes, no } => return self.conditional((cond, capture, yes, no), None, d),
            X::Project(..) | X::Generic(..) | X::Universes(..) | X::Unary(s::Unary::Explicit, _) => return self.call(i, &[], false, d),
            X::Sort(None) => (Sort(0), Sort(1)),
            X::Sort(Some(i)) => {
                let l = self.level(*i, d)?;
                (Sort(l), Sort(self.a.levels.add(l, 1)?))
            }
            X::Tuple(xs) if xs.is_empty() => (Triv(0), Unit(0)),
            X::Tuple(xs) if let Some(names) = self.ast.labels_of(i) => return self.named_tuple(xs, names, d),
            X::Tuple(xs) if xs.len() == 2 => {
                let (x, a) = self.infer(xs[0], d)?;
                let (y, b) = self.infer(xs[1], d)?;
                // The library's pair, or the kernel's where that isn't imported.
                if self.module.library(PAIR, "Pair::mk").is_some() { return self.paired((x, a), (y, b)) }
                let b = self.a.shift(b, 1)?;
                let t = self.a.put(Sigma(a, b))?;
                return Ok((self.a.put(Pair(t, x, y))?, t));
            }
            X::Tuple(xs) if xs.len() > 2 && self.module.library(PAIR, "Pair::mk").is_some() => {
                let parts = xs.iter().map(|&x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
                let mut parts = parts.into_iter().rev();
                let last = parts.next().unwrap();
                return parts.try_fold(last, |rest, x| self.paired(x, rest));
            }
            X::Nat(n) => (self.a.number(literal(self.ast[*n])?)?, Nat),
            X::Str(s) => return self.text(self.ast[*s], d),
            X::Format(values, end) => return self.formatted(values, *end, d),
            X::Unary(s::Unary::Not, a) if let Some((class, method)) = self.module.operator("!") => {
                return self.linked_call(class, method, [*a], d);
            }
            X::Binary(op, a, b) if let Some((class, method)) = self.module.designated(op) => {
                return self.linked_call(class, method, [*a, *b], d);
            }
            X::Unary(s::Unary::Neg, a) => return self.negated(*a, None, d),
            &X::Binary(op @ (Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Rem | Binary::Lt | Binary::Le
                | Binary::Gt | Binary::Ge | Binary::Divides), a, b) => return self.arithmetic(op, a, b, None, d),
            &X::Binary(Binary::Compose, g, f) => return self.composed(g, f, d),
            &X::Ranged(test) => {
                let t = self.ranged(test, d)?;
                (self.a.get(t), Sort(self.carrier_level(t, d)?))
            }
            X::Binary(Binary::Ne, a, b) => {
                let (eq, sort) = self.identity(None, *a, *b, d)?;
                let empty = self.a.put(Empty(0))?;
                return Ok((self.a.put(Pi(eq, empty))?, sort));
            }
            X::Unary(s::Unary::Not, _) | X::Binary(Binary::And | Binary::Or, ..) => return self.bits(i, d),
            X::Binary(Binary::Arrow, a, b) => {
                let (a, l) = self.ty(*a, d)?;
                let (b, r) = self.ty(*b, d)?;
                (Pi(a, self.a.shift(b, 1)?), Sort(self.a.levels.max(l, r)?))
            }
            &X::Within(family) => return self.within_range(family, d),
            X::Binary(op @ (Binary::Conj | Binary::Disj | Binary::Iff), a, b)
                if let Some(term) = self.connective(*op, *a, *b, d)? => return Ok(term),
            X::Binary(Binary::Iff, a, b) => {
                // Both directions, as a pair.
                let (a, i) = self.ty(*a, d)?;
                let (b, j) = self.ty(*b, d)?;
                let (under_a, under_b) = (self.a.shift(b, 1)?, self.a.shift(a, 1)?);
                let there = self.a.put(Pi(a, under_a))?;
                let back = self.a.put(Pi(b, under_b))?;
                let back = self.a.shift(back, 1)?;
                (Sigma(there, back), Sort(self.a.levels.max(i, j)?))
            }
            X::Binary(Binary::Eq, a, b) => return self.identity(None, *a, *b, d),
            X::Lambda(ps, b) => {
                let n = self.ctx.len();
                self.params(ps, d)?;
                let (mut x, mut t) = self.outside(|el| el.infer(*b, d))?;
                for &(name, a) in self.ctx[n..].iter().rev() {
                    x = self.a.binder(Lam(a, x), name)?;
                    t = self.a.binder(Pi(a, t), name)?;
                }
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                return Ok((x, t));
            }
            X::Path(_) => return self.call(i, &[], false, d),
            X::Call(h, args) if let Some(steps) = self.steps(*h, args) => return self.calculation(steps, d),
            X::Call(h, args) if self.name(*h) == Some(":rw_in") => return self.rw_hypothesis(args, d + 1),
            X::Call(h, _) if matches!(self.name(*h), Some(":apply" | ":rw")) =>
                return Err(tactics::err(format!("`{}` works on a goal, and nothing here says what to prove", &self.name(*h).unwrap()[1..]))),
            X::Call(h, args) if let [a, b] = args.as_slice()
                && let Some((class, method)) = self.module.designated_call(self.ast, *h) => {
                return self.linked_call(class, method, [a.kind.value, b.kind.value], d);
            }
            X::Call(h, args) if self.has_declared() && let [a, b] = args.as_slice() && self.written_approx(*h) => {
                return match self.similar(a.kind.value, b.kind.value, d)? {
                    Ok(term) => Ok(term),
                    Err(missing) => self.call(*h, args, true, d).map_err(|e| missing.unwrap_or(e)),
                }
            }
            X::Call(h, args) if let [a, b] = args.as_slice() && self.name(*h) == Some("#") => {
                return self.declared_binary("#", a.kind.value, b.kind.value, d);
            }
            X::Call(..) if let Some((symbol, a, b)) = self.bit_operator(i) => return self.bitwise(symbol, a, b, None, d),
            X::Call(..) if self.raised(i).is_some() => return Err(self.nowhere(i)),
            X::Call(..) if let Some(w) = self.notated(i) => return self.notation(i, w, None, d),
            X::Call(h, args) if self.name(*h) == Some(PRODUCT) => return self.product([args[0].kind.value, args[1].kind.value], d),
            X::Call(..) if let Some((xs, at)) = self.element(i) => return self.indexed(xs, at, d),
            X::Call(h, args) if let [a] = args.as_slice() && self.unbound(*h, declared::INVERSE) => {
                let x = self.infer(a.kind.value, d)?;
                return match self.inverse(x, a.kind.value, d)? {
                    Some(found) => Ok(found),
                    None => Err(self.meaningless(declared::INVERSE, x.1)),
                }
            }
            X::Call(h, args) => return self.call(*h, args, true, d),
            _ => return Err("unsupported expression".into()),
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
    pub(crate) fn unbound(&self, i: Index, name: &str) -> bool {
        let X::Path(path) = &self.ast[i].kind else { return false };
        let [head] = path.as_slice() else { return false };
        self.ast[head.kind] == name && self.local(head.kind).is_none()
            && !self.lets.iter().any(|l| l.0 == Some(head.kind))
            && !self.is_own(path) && self.module.lookup(name).is_none()
    }
    /// Whether this is `Squash::mk` of the built-in `Squash`.
    pub(crate) fn packs(&self, i: Index) -> bool {
        let X::Path(path) = &self.ast[i].kind else { return false };
        let [owner, make] = path.as_slice() else { return false };
        self.ast[owner.kind] == "Squash" && self.ast[make.kind] == "mk" && self.module.lookup("Squash").is_none()
    }
    pub(crate) fn unbound_tactic(&self, i: Index) -> Option<&'a str> {
        let X::Path(path) = &self.ast[i].kind else { return None };
        let [head] = path.as_slice() else { return None };
        let name = self.ast[head.kind];
        ((tactics::is_tactic(name) || self.module.producers.contains_key(name))
            && self.unbound(i, name)).then_some(name)
    }

    pub(crate) fn name(&self, i: Index) -> Option<&str> {
        if let X::Path(p) = &self.ast[i].kind
            && p.len() == 1
        {
            Some(self.ast[p[0].kind])
        } else {
            None
        }
    }
    pub(crate) fn local(&self, sym: SymId) -> Option<(usize, E)> {
        self.ctx.iter().rev().enumerate()
            .find_map(|(i, &(name, ty))| (name == Some(sym)).then_some((i, ty)))
    }
}

