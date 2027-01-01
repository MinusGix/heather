//! What a source expression is, once its definitions are opened far enough.
use super::*;

pub(super) enum View {
    /// Already in scope.
    Held(Held),
    /// Nothing the reader can open, such as a proof or a number of the context.
    Opaque(Local),
    /// A constructor with its fields.
    Make { head: Local, params: Vec<Local>, fields: Vec<Src> },
    /// A number that is a constant or a sum with one.
    Number(Local),
    ToNat(Local, Src),
    /// One operation, by its theorem.
    Op(Rc<Rule>, forms::Found),
    /// A number that a word holds, by its theorem.
    Word(Rc<Rule>, forms::Found),
    /// Nothing gets here: a proof of `Empty`, and the value it stands for.
    Never(Local, Local),
    /// Code has to run before this value or a field of it can be used. The key
    /// is how the source writes it. Once it has run, `known` has the value
    /// under that key, so the same expression never runs twice.
    Run(Key, Run),
}

/// What there is to run.
pub(super) enum Run {
    /// Another way to write it.
    Same(Rc<Rule>, forms::Found),
    /// A match on something that is only known at run time.
    Cases(Box<Cases>),
    /// `Loop::run<S, R>(l, s)`
    Loop { s: Local, r: Local, l: Src, start: Src },
    /// `J(motive, base, proof)`: `base`, with a type that says the same about
    /// something equal.
    Cast { motive: Local, base: Src, proof: Local },
    /// A function that has code to call.
    Call { f: Local, by: Callee, args: Vec<Src> },
}

#[derive(Clone)]
pub(super) enum Callee {
    /// Another function, by the declaration with its native code.
    Native(u32),
    /// An `extern C fn` declaration, by its axiom decl id.
    ExternC(u32),
    /// The function being read, with the proof that the arguments are smaller.
    Itself(Src),
}

pub(super) struct Cases {
    pub family: u32,
    /// The recursor with its parameters and motive.
    pub head: Local,
    pub motive: Local,
    pub arms: Vec<Src>,
    pub on: View,
    pub extra: Vec<Src>,
}

const REST: &str = "this goes through a list, one item after the other, with a call for the rest. Use a loop over its places";

/// What comes after a `let`: a body, whose innermost variable is the value. In a
/// block the value is written out instead, in the `let`s that follow and in the
/// value of the block, which is then the body.
#[derive(Clone, Copy)]
struct Later { value: Option<(Local, Local)>, body: Local }

impl Reader<'_, '_, '_> {
    fn type_of_run(&mut self, run: &Run) -> Result<Local> {
        let ty = match run {
            Run::Loop { r, .. } => return Ok(*r),
            Run::Same(rule, found) => {
                let forms::Does::Same { ty, .. } = rule.does else { unreachable!() };
                let env = self.filled(found);
                self.t.term(&Src { x: ty, ..env })?
            }
            Run::Cases(c) => {
                let on = self.view_term(&c.on)?;
                let mut ty = self.t.apply(c.motive, &[on])?;
                for x in &c.extra {
                    ty = self.t.whnf(ty)?;
                    let N::Pi(_, b) = self.t.el.a.get(ty) else { return Err(err("`read`: a match has too many arguments")) };
                    let x = self.t.term(x)?;
                    ty = self.t.sub(b, x)?;
                }
                ty
            }
            Run::Cast { motive, proof, .. } => {
                // Its type has the other end of the equation in it.
                let N::Var(i) = self.t.el.a.get(*proof) else { return self.refuse(*proof, "a value that this equation changes the type of is matched on. Give it a name with `let` first") };
                let says = self.t.ctx[self.t.level() - 1 - i as usize];
                let says = self.t.shift(says, i as usize + 1)?;
                let says = self.t.whnf(says)?;
                let N::Id(_, _, end) = self.t.el.a.get(says) else { return Err(err("`read`: this isn't an equation")) };
                self.t.apply(*motive, &[end, *proof])?
            }
            Run::Call { by, args, .. } => {
                let mut ty = match by {
                    Callee::Native(id) => self.native_of(*id)?.1,
                    Callee::ExternC(id) => self.type_of(*id)?,
                    Callee::Itself(_) => self.recursion.as_ref().unwrap().ty,
                };
                for x in args {
                    ty = self.t.whnf(ty)?;
                    let N::Pi(_, b) = self.t.el.a.get(ty) else { return Err(err("`read`: a call has too many arguments")) };
                    let x = self.t.term(x)?;
                    ty = self.t.sub(b, x)?;
                }
                ty
            }
        };
        self.t.whnf(ty)
    }

    /// The view as a term again, for messages and for proofs.
    pub(super) fn view_term(&mut self, view: &View) -> Result<Local> {
        let (mut x, args) = match view {
            View::Held(h) => return self.held(h.term),
            View::Opaque(x) | View::Number(x) | View::Never(_, x) => return Ok(*x),
            View::Make { head, params, fields } => (self.t.apply(*head, params)?, fields.clone()),
            View::ToNat(n, x) => { let f = self.t.global_id(self.to_nat)?; (self.t.apply(f, &[*n])?, vec![x.clone()]) }
            View::Op(rule, found) | View::Word(rule, found) | View::Run(_, Run::Same(rule, found)) => {
                let mut x = self.t.global_id(rule.head)?;
                let env = self.filled(found);
                for &a in &rule.args { let a = self.t.term(&Src { x: a, ..env.clone() })?; x = self.t.apply(x, &[a])?; }
                (x, vec![])
            }
            View::Run(_, Run::Cases(c)) => {
                let mut args = c.arms.clone();
                let on = self.view_term(&c.on)?;
                args.push(self.t.src(on));
                args.extend(c.extra.iter().cloned());
                (c.head, args)
            }
            View::Run(_, Run::Loop { s, r, l, start }) => (self.t.call("Loop::run", &[*s, *r])?, vec![l.clone(), start.clone()]),
            View::Run(_, Run::Cast { motive, base, proof }) => { let base = self.t.term(base)?; (self.t.put(N::J(*motive, base, *proof))?, vec![]) }
            View::Run(_, Run::Call { f, args, .. }) => (*f, args.clone()),
        };
        for a in args { let a = self.t.term(&a)?; x = self.t.apply(x, &[a])?; }
        Ok(x)
    }

    fn definition(&mut self, id: u32, ls: u32) -> Result<Option<Local>> {
        self.not_spec(id)?;
        let Some(&Some(body)) = self.t.el.module.definitions.get(id as usize) else { return Ok(None) };
        let body = self.t.el.a.import(self.t.el.module, body, ls, 0)?;
        self.t.copy(body).map(Some)
    }

    /// `(λ x: ty. body)(arg)` is `let x = arg; body`. What is there at run time is
    /// computed here, once. The rest is only written down.
    fn open(&mut self, lam: &Src, ty: Local, body: Local, arg: &Src, line: &mut Line) -> Result<Src> {
        let x = self.bound(lam, ty, arg, Later { value: None, body }, line)?;
        Ok(self.t.bind(lam, body, x))
    }

    /// The `let`s of a block in their order, before its value `end`.
    fn lets(&mut self, mut at: Src, end: Local, line: &mut Line) -> Result<()> {
        while let Some((f, value, rest)) = self.t.el.a.a_let(at.x) && let N::Lam(ty, _) = self.t.el.a.get(f) {
            self.bound(&self.t.child(&at, f), ty, &self.t.child(&at, value), Later { value: Some((value, rest)), body: end }, line)?;
            at = self.t.child(&at, rest);
        }
        Ok(())
    }

    /// The value of a `let`, computed if it is there at run time.
    fn bound(&mut self, lam: &Src, ty: Local, arg: &Src, later: Later, line: &mut Line) -> Result<Local> {
        if let N::Var(i) = self.t.el.a.get(arg.x) { return self.t.stands_for(arg, i as usize) }
        let ty = self.t.term(&self.t.child(lam, ty))?;
        // `true` and `false` decide matches. They are put into a register where one is used.
        if self.machine(ty)? == Some(Ty::Bit) && !self.t.is_open(arg) {
            let x = self.t.term(arg)?;
            if self.t.el.a.is_closed(x) && let Some(x) = self.decided(x)? { return Ok(x) }
        }
        // What a pattern binds and nobody uses has no code.
        if later.value.is_none() && !self.is_used(later.body)? && self.runs(ty)? { return self.t.term(arg) }
        // A choice that is only matched on, right away, needs no tag.
        let runs = self.runs(ty)?;
        let unit_effect = if !runs {
            let ty_w = self.t.whnf(ty)?;
            matches!(self.t.el.a.get(ty_w), N::Unit(_)) && self.has_unit_effect(arg.x)
        } else {
            false
        };
        if (runs || unit_effect)
            && !(self.kept(ty)?.is_some() && self.matched_next(later)?)
            && self.paired_choice(ty)?.is_none()
            && !self.is_nowhere_field(arg)?
        {
            let before = if matches!(self.machine(ty)?, Some(Ty::Buffer(_))) { Some(self.before(line)) } else { None };
            match (self.value(&Exp { head: arg.clone(), args: vec![] }, ty, line), before) {
                (Ok(held), _) => {
                    let x = self.held(held.term)?;
                    self.has_facts(x, ty, &mut line.scope)?;
                    self.say_facts(line)?;
                    return Ok(x)
                }
                // A joined text has no place. It stays as it is written, for an equation about such texts. If there is none
                // where it is used, that is where it's refused.
                (Err(e), Some(before)) if !e.resource => self.take_back(before, line),
                (Err(e), _) => return Err(e),
            }
        }
        let x = self.t.term(arg)?;
        self.has_facts(x, ty, &mut line.scope)?;
        self.say_facts(line)?;
        let key = self.key(x)?;
        self.held(key)
    }

    /// Whether `arg` is a field projection of a struct whose type cannot be held in registers
    /// (e.g., `Pair::snd(v.pop())` where `v.pop() : Option<Handle> × RoomVec<Handle>`).
    /// Deferring its evaluation avoids evaluating the underlying `if`/`match` twice before
    /// the caller matches on `Pair::fst(...)`.
    fn is_nowhere_field(&mut self, arg: &Src) -> Result<bool> {
        let x = self.t.term(arg)?;
        let (head, args) = self.t.el.a.head_args(x);
        let N::Global(id, ls) = head else { return Ok(false) };
        let Some(&(of_struct, _)) = self.t.el.module.observations.get(&id) else { return Ok(false) };
        let params = self.t.el.module.modes.get(&of_struct).map_or(0, |modes| modes.len());
        if args.len() != params + 1 { return Ok(false) }
        let ty = self.t.put(N::Global(of_struct, ls))?;
        let ty = self.t.apply(ty, &args[..params])?;
        self.is_nowhere(ty)
    }

    /// Whether the body of a function needs its argument when it runs. A match on the rest of a list doesn't: it asks for
    /// the places of the whole one, as [Self::by_places] says.
    fn is_used(&mut self, body: Local) -> Result<bool> { self.asks_for(body, 0, true) }

    /// The values of a row of `let`s, and then what comes after them.
    fn one_by_one(&self, mut lets: Local, end: Local) -> Vec<Local> {
        let mut out = vec![];
        while let Some((_, value, rest)) = self.t.el.a.a_let(lets) { out.push(value); lets = rest; }
        out.push(end);
        out
    }

    /// Whether what comes next is a match on the value, and nothing else
    /// mentions it.
    fn matched_next(&mut self, later: Later) -> Result<bool> {
        let (value, all) = match later.value {
            Some((value, rest)) => (value, self.one_by_one(rest, later.body)),
            None => (self.t.var(0)?, match self.t.el.a.block(later.body) {
                Some((lets, end)) => self.one_by_one(lets, end),
                None => vec![later.body],
            }),
        };
        let (head, args) = self.t.el.a.head_args(all[0]);
        let N::Rec(id, _) = head else { return Ok(false) };
        let family = self.t.el.module.recursors[&id];
        let shape = &self.t.el.module.families[&family];
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        let on = params + 1 + shape.constructor_count() + shape.indices;
        if args.get(on) != Some(&value) { return Ok(false) }
        let mut seen = HashMap::default();
        for (i, &x) in args.iter().enumerate() { if i != on && self.mentions(x, 0, value, None, &mut seen)? { return Ok(false) } }
        for &x in &all[1..] { if self.mentions(x, 0, value, Some(all[0]), &mut seen)? { return Ok(false) } }
        Ok(true)
    }

    /// Whether `x`, with `under` binders around it, has `value` in it, not counting
    /// copies of `known`.
    fn mentions(&mut self, x: Local, under: u32, value: Local, known: Option<Local>, seen: &mut HashMap<(Local, u32), bool>) -> Result<bool> {
        if x == self.t.shift(value, under as usize)? { return Ok(true) }
        if self.t.el.a.is_closed(x) && !self.t.el.a.is_closed(value) { return Ok(false) }
        if let Some(y) = known && x == self.t.shift(y, under as usize)? { return Ok(false) }
        if let Some(&found) = seen.get(&(x, under)) { return Ok(found) }
        self.t.el.a.tick(0)?;
        let mut kids = vec![];
        self.t.el.a.get(x).map(|y, binds| { kids.push((y, binds)); Ok(y) })?;
        let mut found = false;
        for (y, binds) in kids { found = found || self.mentions(y, under + binds, value, known, seen)?; }
        seen.insert((x, under), found);
        Ok(found)
    }

    /// What `e` is once functions and matches are opened. For messages, the
    /// reader is then at the spot where that was found.
    pub(super) fn view(&mut self, mut e: Exp, line: &mut Line) -> Result<View> {
        if !matches!(self.t.el.a.get(e.head.x), N::Var(_)) || !e.args.is_empty() {
            let x = self.t.whole(&e)?;
            if let Some(held) = self.look(x)? { return Ok(View::Held(held)) }
        }
        // `args` is kept with the first argument last.
        e.args.reverse();
        loop {
            self.t.el.a.tick(0)?;
            let head = e.head.clone();
            if e.args.is_empty() { self.read_at(&head); }
            match self.t.el.a.get(head.x) {
                N::App(f, x) => {
                    e.args.push(self.t.child(&head, x));
                    e.head = self.t.child(&head, f);
                }
                N::Lam(ty, body) => {
                    if let Some(own) = &self.recursion && own.callback.f == head.x {
                        // The callback, applied to the context that it is a function of.
                        let level = own.callback.level;
                        if e.args.len() > level {
                            let mut same = true;
                            for i in 0..level { let x = self.t.term(&e.args[e.args.len() - 1 - i])?; same &= x == self.t.var(self.t.level() - 1 - i)?; }
                            if same {
                                let context = Self::take(&mut e, level);
                                if let Some(view) = self.again(&mut e)? { return Ok(view) }
                                e.args.extend(context.into_iter().rev());
                            }
                        }
                    }
                    let Some(arg) = e.args.pop() else { let x = self.t.term(&head)?; return Ok(View::Opaque(x)) };
                    // A block: its value, and the `let`s that come before that.
                    if self.t.el.a.starts_block(head.x) && let Some(lets) = e.args.pop() {
                        self.lets(lets, arg.x, line)?;
                        e.head = arg;
                        continue
                    }
                    e.head = self.open(&head, ty, body, &arg, line)?;
                }
                N::Var(i) => {
                    let x = self.t.stands_for(&head, i as usize)?;
                    if e.args.is_empty() && let Some(held) = self.look(x)? { return Ok(View::Held(held)) }
                    let fun = self.t.as_fun(x);
                    if let Some(own) = &self.recursion && fun == Some(own.callback) && let Some(view) = self.again(&mut e)? { return Ok(view) }
                    // A named value: go on with what it is.
                    e.head = match fun {
                        Some(v) => {
                            let mut body = v.f;
                            for _ in 0..v.level { let N::Lam(_, b) = self.t.el.a.get(body) else { unreachable!() }; body = b; }
                            Src { x: body, env: None, level: v.level, of: None }
                        }
                        None if matches!(self.t.el.a.get(x), N::Var(_)) => {
                            e.head = self.t.src(x);
                            e.args.reverse();
                            return Ok(View::Opaque(self.t.whole(&e)?))
                        }
                        None => self.t.src(x),
                    };
                }
                N::Global(id, ls) => {
                    if let Some(view) = self.applied(id, ls, &mut e, line)? { return Ok(view) }
                }
                N::Rec(id, ls) => {
                    if let Some(view) = self.matched(id, ls, &mut e, line)? { return Ok(view) }
                }
                node @ (N::Fst(p) | N::Snd(p)) => {
                    let first = matches!(node, N::Fst(_));
                    match self.view(Exp { head: self.t.child(&head, p), args: vec![] }, line)? {
                        View::Make { fields, .. } => e.head = fields[usize::from(!first)].clone(),
                        view => {
                            let x = if let View::Run(_, run) = &view {
                                let ty = self.type_of_run(run)?;
                                let held = self.value_of(view, ty, line)?;
                                self.held(held.term)?
                            } else { self.view_term(&view)? };
                            let x = self.t.put(if first { N::Fst(x) } else { N::Snd(x) })?;
                            if e.args.is_empty() && let Some(held) = self.look(x)? { return Ok(View::Held(held)) }
                            return Ok(View::Opaque(x))
                        }
                    }
                }
                N::Pair(_, a, b) => {
                    let x = self.t.term(&head)?;
                    return Ok(View::Make { head: x, params: vec![], fields: vec![self.t.child(&head, a), self.t.child(&head, b)] })
                }
                N::Zero | N::Succ(_) | N::Lit(_) | N::Big(_) => { let x = self.t.term(&head)?; return Ok(View::Number(x)) }
                N::ElimNat(motive, zero, next, n) => {
                    let n = self.t.term(&self.t.child(&head, n))?;
                    let written = n;
                    let n = self.t.whnf(n)?;
                    e.head = match self.t.el.a.get(n) {
                        N::Zero | N::Lit(0) => self.t.child(&head, zero),
                        N::Lit(_) | N::Succ(_) => {
                            let m = match self.t.el.a.get(n) { N::Succ(m) => m, N::Lit(k) => self.t.put(N::Lit(k - 1))?, _ => unreachable!() };
                            let parts = [motive, zero, next].iter().map(|&x| self.t.term(&self.t.child(&head, x))).collect::<Result<Vec<_>>>()?;
                            let below = self.t.put(N::ElimNat(parts[0], parts[1], parts[2], m))?;
                            let below = self.result(self.t.child(&head, next).x, 1, below)?;
                            e.args.push(below);
                            e.args.push(self.t.src(m));
                            self.t.child(&head, next)
                        }
                        _ if self.is_one_less(head.x) => {
                            let one = self.t.put(N::Lit(1))?;
                            e.args.extend([self.t.src(one), self.t.src(written)]);
                            let sub = self.t.global("sub")?;
                            self.t.src(sub)
                        }
                        _ => return self.refuse(n, "this is a match on a number, which no word holds. Test a word instead"),
                    };
                }
                N::ElimEmpty(_, h) => {
                    let h = self.t.term(&self.t.child(&head, h))?;
                    e.args.reverse();
                    return Ok(View::Never(h, self.t.whole(&e)?))
                }
                N::J(motive, base, proof) => {
                    let proof = self.t.term(&self.t.child(&head, proof))?;
                    let p = self.t.whnf(proof)?;
                    let base = self.t.child(&head, base);
                    if matches!(self.t.el.a.get(p), N::Refl(..)) { e.head = base; continue }
                    if !e.args.is_empty() { return self.refuse(p, "this equation changes the type of a function, and there is no form for that") }
                    let motive = self.t.term(&self.t.child(&head, motive))?;
                    let key = self.spelled(&e)?;
                    if let Some(held) = self.at_hand(&key) { return Ok(View::Held(held)) }
                    return Ok(View::Run(key, Run::Cast { motive, base, proof }))
                }
                _ => { e.args.reverse(); return Ok(View::Opaque(self.t.whole(&e)?)) }
            }
        }
    }

    /// The result `x` for a smaller part, which an arm gets as its input `at`. If the
    /// arm doesn't use it, it has a name and no code.
    fn result(&mut self, arm: Local, at: usize, x: Local) -> Result<Src> {
        let (src, mut body, mut under) = (self.t.src(x), arm, 0);
        while let N::Lam(_, inner) = self.t.el.a.get(body) && under <= at { (body, under) = (inner, under + 1); }
        if under <= at || self.asks(body, 0)? { return Ok(src) }
        let named = self.t.var(0)?;
        Ok(self.t.bind(&src, named, x))
    }

    /// Whether `x` can ask for its variable `i` when it runs. A match can be handed what
    /// is in scope around it, and that counts only if one of its arms uses it.
    fn asks(&mut self, x: Local, i: u32) -> Result<bool> { self.asks_for(x, i, false) }

    /// The same, where a match on the variable itself can count as none, if that is a list.
    fn asks_for(&mut self, x: Local, i: u32, places: bool) -> Result<bool> {
        if self.t.el.a.loose(x) <= i { return Ok(false) }
        if let Some(&known) = self.asked.get(&(x, i, places)) { return Ok(known) }
        let known = self.does_ask(x, i, places)?;
        self.asked.insert((x, i, places), known);
        Ok(known)
    }

    fn does_ask(&mut self, x: Local, i: u32, places: bool) -> Result<bool> {
        if !self.t.el.a.depends_on(x, i, self.t.d)? { return Ok(false) }
        let (h, mut args) = self.t.el.a.head_args(x);
        let arms = match h {
            // What type it takes doesn't matter when it runs.
            N::Lam(_, body) if args.is_empty() => return self.asks_for(body, i + 1, places),
            N::Lam(..) => vec![(self.t.put(h)?, 0)],
            N::ElimNat(_, zero, next, n) if !self.t.el.a.depends_on(n, i, self.t.d)? => vec![(zero, 0), (next, 2)],
            N::Rec(id, _) if let Some(&family) = self.t.el.module.recursors.get(&id) => {
                let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
                let shape = &self.t.el.module.families[&family];
                let (first, ctors) = (params + 1, shape.constructor_count());
                let count = first + ctors + shape.indices + 1;
                if args.len() < count { return Ok(true) }
                let arms = (0..ctors).map(|k| (args[first + k], shape.inputs_of(k))).collect();
                let on = args[count - 1];
                if !(places && family == self.list && self.t.el.a.get(on) == N::Var(i)) && self.t.el.a.depends_on(on, i, self.t.d)? { return Ok(true) }
                args.drain(..count);
                arms
            }
            _ => return Ok(true),
        };
        for (arm, inputs) in arms {
            let (mut body, mut under) = (arm, 0);
            while under < inputs + args.len() && let N::Lam(_, inner) = self.t.el.a.get(body) { (body, under) = (inner, under + 1); }
            if self.asks_for(body, i + under as u32, places)? { return Ok(true) }
            for (k, &x) in args.iter().enumerate() {
                if !self.t.el.a.depends_on(x, i, self.t.d)? { continue }
                // It is variable `under - 1 - at` of the body, unless that isn't written out so far.
                let at = inputs + k;
                if at >= under || self.asks_for(body, (under - 1 - at) as u32, places)? { return Ok(true) }
            }
        }
        Ok(false)
    }

    /// The function being read, called from its own code.
    fn again(&mut self, e: &mut Exp) -> Result<Option<View>> {
        let own = self.recursion.as_ref().unwrap();
        let (f, count) = (own.f, own.count);
        let Some((doms, _, _, given)) = self.split_native(f) else { return Ok(None) };
        let binders = doms.len();
        // With other types it's another function.
        let rest = count - binders + 1;
        if e.args.len() != given.len() + rest { return Ok(None) }
        let Some(mut args) = self.match_given(binders, &given, e)? else { return Ok(None) };
        Self::take(e, given.len());
        args.extend(Self::take(e, rest));
        let less = args.pop().unwrap();
        // The proof that the arguments are smaller is not part of what is called.
        let mut x = f;
        for a in &args { let a = self.t.term(a)?; x = self.t.apply(x, &[a])?; }
        let key = self.key(x)?;
        if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
        Ok(Some(View::Run(key, Run::Call { f, by: Callee::Itself(less), args })))
    }

    /// What an expression is known by, with its first argument last.
    pub(super) fn spelled(&mut self, e: &Exp) -> Result<Key> {
        let mut x = self.t.term(&e.head)?;
        for a in e.args.iter().rev() { let a = self.t.term(a)?; x = self.t.apply(x, &[a])?; }
        self.key(x)
    }

    /// The next `count` arguments, first one first.
    fn take(e: &mut Exp, count: usize) -> Vec<Src> {
        let at = e.args.len() - count;
        let mut out = e.args.split_off(at);
        out.reverse();
        out
    }

    /// Whether the first arguments of `e` are these types and instances. They are closed.
    fn same_types(&mut self, given: &[Local], e: &Exp) -> Result<bool> {
        for (i, &x) in given.iter().enumerate() {
            let y = self.t.term(&e.args[e.args.len() - 1 - i])?;
            if x != y && (!self.t.el.a.is_closed(y) || self.t.el.a.attempt(self.t.el.module, x, y, false).is_err()) { return Ok(false) }
        }
        Ok(true)
    }

    /// Match `given` (possibly mentioning `binders` leading variables `Var(binders - 1)..Var(0)`)
    /// against the first `given.len()` arguments of `e`, returning the matched binder arguments.
    fn match_given(&mut self, binders: usize, given: &[Local], e: &Exp) -> Result<Option<Vec<Src>>> {
        if binders == 0 { return Ok(self.same_types(given, e)?.then_some(vec![])) }
        let mut found = vec![None; binders];
        let mut later = vec![];
        for (i, &pattern) in given.iter().enumerate() {
            let arg = &e.args[e.args.len() - 1 - i];
            let (saved_found, saved_later) = (found.clone(), later.len());
            if !self.fit(pattern, arg, &mut found, &mut later)? {
                found = saved_found;
                later.truncate(saved_later);
                later.push((pattern, arg.clone()));
            }
        }
        if found.iter().any(Option::is_none) { return Ok(None) }
        for (pattern, arg) in later {
            let env = self.filled(&found);
            let Ok(x) = self.t.term(&Src { x: pattern, ..env }) else { return Ok(None) };
            let y = self.t.term(&arg)?;
            if self.t.el.a.attempt(self.t.el.module, x, y, false).is_err() { return Ok(None) }
        }
        Ok(Some(found.into_iter().map(Option::unwrap).collect()))
    }

    fn applied(&mut self, id: u32, ls: u32, e: &mut Exp, line: &mut Line) -> Result<Option<View>> {
        let have = e.args.len();
        if let Some(family) = self.t.el.module.built_by(id) {
            let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
            let args = Self::take(e, have);
            if args.len() < params { let x = self.t.global_id(id)?; return Ok(Some(View::Opaque(x))) }
            let inputs = args[..params].iter().map(|a| self.t.term(a)).collect::<Result<_>>()?;
            return Ok(Some(View::Make { head: self.t.put(N::Global(id, ls))?, params: inputs, fields: args[params..].to_vec() }))
        }
        if id == self.to_nat && have == 2 {
            let mut args = Self::take(e, 2);
            let x = args.pop().unwrap();
            return Ok(Some(View::ToNat(self.t.term(&args[0])?, x)))
        }
        if let Some(rules) = self.rules.get(&id).cloned() {
            let args: Vec<_> = e.args.iter().rev().cloned().collect();
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            if (Some(id) == self.t.optional("unwrap_block") || Some(id) == self.t.optional("unwrap_ch_block")) && args.len() == 4 {
                let xs = self.t.term(&args[3])?;
                if let Some(held) = self.look(xs)? && held.at.len() == 1 && held.at[0].1.is_block() {
                    return Ok(Some(View::Held(Held { term: key, at: held.at })))
                }
            }
            // For a sum there can be another rule, after those for numbers in words.
            let sums = rules.iter().any(|r| r.sums());
            let mut in_words = None;
            let numbers = rules.iter().any(|r| matches!(r.does, forms::Does::Holds { .. }));
            let known = numbers && {
                let mut m = self.t.term(&e.head)?;
                for a in &args { let a = self.t.term(a)?; m = self.t.apply(m, &[a])?; }
                self.is_known(m)?
            };
            let missing = self.missing.len();
            let mut chosen = None;
            for rule in rules {
                if known { break }
                let asks = self.classes(&rule);
                if !asks.is_empty() && self.in_vain.iter().any(|(k, all, other)| *other && *k == key && *all == asks) { continue }
                if self.barred.contains(&(rule.id, key)) { self.in_vain.push((key, asks, false)); continue }
                let before = self.missing.len();
                let found = self.applies(&rule, &args)?;
                if self.missing.len() > before { self.in_vain.push((key, asks, false)); }
                if let Some(found) = found {
                    let passed = self.missing.split_off(missing);
                    self.passed.extend(passed);
                    if !rule.sums() && !self.has_words(&rule, &found)? {
                        if !sums && in_words.is_none() { in_words = Some((rule, found)); }
                        continue
                    }
                    chosen = Some((rule, found));
                    break
                }
            }
            if let Some((rule, found)) = chosen.or(in_words) {
                ensure(args.len() == rule.args.len(), "`read`: a rule for a function that gives a function")?;
                return Ok(Some(match rule.does {
                    forms::Does::Op { .. } => View::Op(rule, found),
                    forms::Does::Holds { .. } => View::Word(rule, found),
                    forms::Does::Same { both: true, .. } => View::Held(self.first_of_both(rule, found, key, line)?),
                    forms::Does::Same { .. } => View::Run(key, Run::Same(rule, found)),
                }))
            }
            if (Some(id) == self.t.optional("unwrap_block") || Some(id) == self.t.optional("unwrap_ch_block")) && args.len() == 4 {
                let inner_view = self.view(Exp { head: args[3].clone(), args: vec![] }, line)?;
                let held = match inner_view {
                    View::Held(held) => Some(held),
                    View::Run(..) => {
                        let item_ty = self.t.term(&args[0])?;
                        let opt_head = self.t.global_id(self.option)?;
                        let opt_ty = self.t.apply(opt_head, &[item_ty])?;
                        let list_ty = self.t.list_type(opt_ty)?;
                        Some(self.value_of(inner_view, list_ty, line)?)
                    }
                    _ => None,
                };
                if let Some(held) = held && held.at.len() == 1 && held.at[0].1.is_block() {
                    return Ok(Some(View::Held(Held { term: key, at: held.at })))
                }
            }
        }
        if id == self.t.id("Lanes::all") && have == 3 {
            let args = [0, 1, 2].iter().map(|k| self.t.term(&e.args[have - 1 - k])).collect::<Result<Vec<_>>>()?;
            let lanes = self.t.call("Lanes", &args[..2])?;
            if let Some(Ty::Answers(n)) = self.machine(lanes)? && let Some((rule, found)) = self.same_answers(args[1], args[2], n)? {
                let key = self.spelled(e)?;
                if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
                return Ok(Some(View::Run(key, Run::Same(rule, found))))
            }
        }
        for (name, at, takes) in [("Lanes::each", 3, 2), ("Lanes::both", 4, 3), ("Lanes::together", 2, 3)] {
            // Its arguments are types, the number of lanes, and what is done with them. None of
            // the rules above has that.
            if id != self.t.id(name) || have <= at { continue }
            let args = [0, at - 1, at].iter().map(|k| self.t.term(&e.args[have - 1 - k])).collect::<Result<Vec<_>>>()?;
            let lanes = self.t.call("Lanes", &args[..2])?;
            if self.machine(lanes)?.is_none() || have != at + takes { continue }
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            let all = e.args.iter().rev().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
            let apart = if name == "Lanes::together" { None } else { self.apart(takes - 1, &all)? };
            let (rule, found) = match apart {
                Some(found) => found,
                // Nobody asked for lanes here. One by one, the plain loop is better.
                None if self.for_speed && name != "Lanes::together" => return self.refuse(args[2], "no instruction does this with all lanes at once"),
                None => self.alone(name, &all)?,
            };
            return Ok(Some(View::Run(key, Run::Same(rule, found))))
        }
        // A loop that no theorem puts in another form.
        if id == self.t.id("Loop::run") && have == 4 {
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            let mut args = Self::take(e, 4);
            let (start, l) = (args.pop().unwrap(), args.pop().unwrap());
            return Ok(Some(View::Run(key, Run::Loop { s: self.t.term(&args[0])?, r: self.t.term(&args[1])?, l, start })))
        }
        for entry in self.natives.get(&id).cloned().unwrap_or_default() {
            if have < entry.given.len() { continue }
            let Some(mut args) = self.match_given(entry.binders, &entry.given, e)? else { continue };
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            Self::take(e, entry.given.len());
            args.extend(Self::take(e, have - entry.given.len()));
            let f = if entry.binders == 0 {
                let f = self.t.put(N::Global(id, ls))?;
                self.t.apply(f, &entry.given)?
            } else {
                self.native_of(entry.id)?.2
            };
            return Ok(Some(View::Run(key, Run::Call { f, by: Callee::Native(entry.id), args })))
        }
        if self.t.el.module.registrations.extern_c.contains_key(&id) {
            let raw_ty = self.type_of(id)?;
            let mut ty = self.t.whnf(raw_ty)?;
            let mut arity = 0usize;
            while let N::Pi(_, b) = self.t.el.a.get(ty) {
                arity += 1;
                ty = self.t.whnf(b)?;
            }
            if have < arity {
                e.args.reverse();
                return Ok(Some(View::Opaque(self.t.whole(e)?)))
            }
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            let args = Self::take(e, have);
            let f = self.t.put(N::Global(id, ls))?;
            return Ok(Some(View::Run(key, Run::Call { f, by: Callee::ExternC(id), args })))
        }
        if let Some(&(of_struct, _)) = self.t.el.module.observations.get(&id) && self.t.el.module.families[&of_struct].eta {
            // A field of a struct.
            let params = self.t.el.module.modes.get(&of_struct).map_or(0, Vec::len);
            if have > params {
                let args = Self::take(e, params + 1);
                if of_struct == self.lanes {
                    let ty = self.t.put(N::Global(of_struct, ls))?;
                    let inputs = args[..params].iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
                    let ty = self.t.apply(ty, &inputs)?;
                    if self.machine(ty)?.is_some() {
                        let x = self.t.term(&args[params])?;
                        return self.refuse(x, "this takes a lane out, and which one it is has to be known when the code is made. `Lanes::together` goes through all of them")
                    }
                }
                let mut view = self.view(Exp { head: args[params].clone(), args: vec![] }, line)?;
                // The fields of a held value are found by what they are. Their
                // spelling as fields has its type in it, in one of many forms.
                if let View::Held(held) = &view && let Some(made) = self.written_out(held.term, of_struct)? { view = made; }
                let paired = if e.args.is_empty() && id == self.t.id("Pair::fst")
                    && matches!(&view, View::Run(_, Run::Call { .. } | Run::Loop { .. } | Run::Same(..))) {
                    let ty = self.t.put(N::Global(of_struct, ls))?;
                    let inputs = args[..params].iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
                    let ty = self.t.apply(ty, &inputs)?;
                    self.paired_choice(ty)?.is_some()
                } else { false };
                if e.args.is_empty() && (paired || matches!(&view, View::Run(_, Run::Cases(_)))) {
                    let inputs = args.iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
                    if let Some((head, motive)) = self.taken_apart(of_struct, ls, &inputs[..params], id)? {
                        let field = self.t.apply(head, &inputs[params..])?;
                        let key = self.key(field)?;
                        return Ok(Some(View::Run(key, Run::Cases(Box::new(Cases { family: of_struct, head, motive, arms: vec![], on: view, extra: vec![] })))))
                    }
                }
                match view {
                    View::Make { mut fields, .. } => e.head = fields.swap_remove((id - of_struct - 2) as usize),
                    view => {
                        let x = if let View::Run(..) = view {
                            let inputs = args[..params].iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
                            let ty = self.t.put(N::Global(of_struct, ls))?;
                            let ty = self.t.apply(ty, &inputs)?;
                            let held = self.value_of(view, ty, line)?;
                            self.held(held.term)?
                        } else { self.view_term(&view)? };
                        let mut y = self.t.put(N::Global(id, ls))?;
                        for a in &args[..params] { let a = self.t.term(a)?; y = self.t.apply(y, &[a])?; }
                        y = self.t.apply(y, &[x])?;
                        if e.args.is_empty() && let Some(held) = self.look(y)? { return Ok(Some(View::Held(held))) }
                        if e.args.is_empty()
                            && self.blocks
                            && let Some(rewritten) = self.try_unwrap_slot_get(x, y)?
                        {
                            e.head = self.t.src(rewritten);
                            return Ok(None)
                        }
                        e.head = self.t.src(y);
                        e.args.reverse();
                        return Ok(Some(View::Opaque(self.t.whole(e)?)))
                    }
                }
                return Ok(None)
            }
        }
        if id == self.no_case && have >= 2 {
            let h = self.t.term(&e.args[have - 2])?;
            e.args.reverse();
            return Ok(Some(View::Never(h, self.t.whole(e)?)))
        }
        // Keep `Option::get<A>(xs.slot(i), h)` intact for 1-word struct `A` so the enclosing
        // field projection rewrites it via `Native::Form::unwrap_read_place` -> `read_place`.
        if self.blocks
            && have == 3
            && self.t.el.module.library("std::core::option", "Option::get") == Some(id)
        {
            let elem_ty = self.t.term(&e.args[have - 1])?;
            if self.word_struct(elem_ty)?.is_some() {
                e.args.reverse();
                return Ok(Some(View::Opaque(self.t.whole(e)?)))
            }
        }
        // Lower `Slots::take<A, n>(s, i, h)` for a `(u64, FileChannel)` struct `A` directly via
        // atomic `Native::unwrap_ch_take` -> `ChannelCall::take_ch_slot` so `FileChannel` is
        // never read non-destructively out of the block.
        if self.blocks
            && have == 5
            && self.t.optional("unwrap_ch_take").is_some()
            && self.t.el.module.library("std::memory::slots", "Slots::take") == Some(id)
        {
            let elem_ty = self.t.term(&e.args[have - 1])?;
            if let Some((proj_w, proj_ch)) = self.ch_struct(elem_ty)? {
                let key = self.spelled(e)?;
                if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
                let args = Self::take(e, 5);
                let vals: Vec<Local> = args.iter().map(|a| self.t.term(a)).collect::<Result<_>>()?;
                let [a_t, n_t, s_t, i_t, h_t] = [vals[0], vals[1], vals[2], vals[3], vals[4]];
                let slots_ty_id = self.t.el.module.library("std::memory::slots", "Slots").ok_or("`read`: missing `Slots`")?;
                let slots_head = self.t.global_id(slots_ty_id)?;
                let s_ty = self.t.apply(slots_head, &[a_t, n_t])?;
                let fields = self.fields(s_ty, s_t)?.ok_or("`read`: `Slots` has no fields")?;
                let xs_t = fields[0].0;
                let unwrapped = self.t.call("unwrap_ch_take", &[a_t, proj_w, proj_ch, xs_t, i_t, h_t])?;
                let w64_ty = self.t.val(Ty::Word(Width::W64))?;
                let ch_ty = self.t.val(Ty::Channel)?;
                let blk_ty = self.t.val(Ty::ChBlock)?;
                let pair_val_ty = self.t.call("Pair", &[w64_ty, ch_ty])?;
                let unwrapped_ty = self.t.call("Pair", &[pair_val_ty, blk_ty])?;
                let held = self.value(&self.t.exp(unwrapped), unwrapped_ty, line)?;
                let take_head = self.t.put(N::Global(id, ls))?;
                let take_term = self.t.apply(take_head, &vals)?;
                let take_ty = self.t.call("Pair", &[a_t, s_ty])?;
                let out = self.hold(take_term, take_ty, &held.at)?;
                self.note(key, out.clone());
                return Ok(Some(View::Held(out)))
            }
        }
        if self.has_step(id) {
            // A rule about a pair may have given it already.
            let key = self.spelled(e)?;
            if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
            let mut x = self.t.global_id(id)?;
            // Functions that call each other are one function, and nobody wrote that one.
            if self.t.el.module.display_name(id).is_some_and(|name| name.ends_with("#all")) {
                if let Some(member) = self.spot.as_ref().and_then(|at| at.of.as_ref()) { x = self.t.global_id(member.id)?; }
                return self.refuse(x, "it and the functions next to it call each other, and there is no machine code for that yet. One function that calls itself can be read")
            }
            return self.refuse(x, "this function calls itself. Read it on its own, and `register native` the result")
        }
        let Some(body) = self.definition(id, ls)? else {
            e.args.reverse();
            return Ok(Some(View::Opaque(self.t.whole(e)?)))
        };
        e.head = Src { x: body, env: None, level: 0, of: Some(Rc::new(terms::Used { id, by: self.spot.clone() })) };
        Ok(None)
    }

    /// Rewrite `proj(Option::get<A>(xs.slot(i), h))` (where `A` is a 1-word struct with sole
    /// runtime projection `proj`) into the definitionally equal `Native::unwrap_slot_get(A, w, proj, xs, i, h)`
    /// so `Native::Form::unwrap_read_place` chains into `read_place` / `read_place_sum`.
    fn try_unwrap_slot_get(&mut self, x: Local, y: Local) -> Result<Option<Local>> {
        if self.t.optional("unwrap_slot_get").is_none() { return Ok(None) }
        let Some(opt_get_id) = self.t.el.module.library("std::core::option", "Option::get") else { return Ok(None) };
        let (N::Global(gid, _), gargs) = self.t.el.a.head_args(x) else { return Ok(None) };
        if gid != opt_get_id || gargs.len() != 3 { return Ok(None) }
        let elem_ty = gargs[0];
        let Some((w, proj)) = self.word_struct(elem_ty)? else { return Ok(None) };
        let applied = self.t.el.a.put(N::App(proj, x))?;
        let applied = self.t.el.a.beta(applied)?;
        if applied != y { return Ok(None) }
        self.try_unwrap_slot_get_value(x, w, proj)
    }

    /// Rewrite `Option::get<A>(xs.slot(i), h)` (evaluated directly at 1-word struct type `A`) into
    /// `Native::unwrap_slot_get(A, w, proj, xs, i, h)` so `read_place` loads its sole runtime word.
    pub(super) fn try_unwrap_slot_get_value(&mut self, x: Local, w: Width, proj: Local) -> Result<Option<Local>> {
        if self.t.optional("unwrap_slot_get").is_none() { return Ok(None) }
        let Some(opt_get_id) = self.t.el.module.library("std::core::option", "Option::get") else { return Ok(None) };
        let Some(list_slot_id) = self.t.el.module.library("std::memory::lists", "List::slot") else { return Ok(None) };
        let (N::Global(gid, _), gargs) = self.t.el.a.head_args(x) else { return Ok(None) };
        if gid != opt_get_id || gargs.len() != 3 { return Ok(None) }
        let [elem_ty, opt, proof] = [gargs[0], gargs[1], gargs[2]];
        let exposed = self.t.el.a.expose(self.t.el.module, opt, &|id| id == list_slot_id, self.t.d)?;
        let exposed = self.t.copy(exposed)?;
        let (N::Global(sid, _), sargs) = self.t.el.a.head_args(exposed) else { return Ok(None) };
        if sid != list_slot_id || sargs.len() != 3 { return Ok(None) }
        let [xs, idx] = [sargs[1], sargs[2]];
        let width = self.t.width(w)?;
        self.t.call("unwrap_slot_get", &[elem_ty, width, proj, xs, idx, proof]).map(Some)
    }

    /// A rule about a pair, found by the first part: run it for both, and give the first.
    fn first_of_both(&mut self, rule: Rc<Rule>, found: forms::Found, key: Key, line: &mut Line) -> Result<Held> {
        let forms::Does::Same { ty, e, .. } = rule.does else { unreachable!() };
        let env = self.filled(&found);
        let (ty, e) = (self.t.term(&Src { x: ty, ..env.clone() })?, self.t.term(&Src { x: e, ..env })?);
        let all = self.key(e)?;
        let held = self.value_of(View::Run(all, Run::Same(rule, found)), ty, line)?;
        let Some([a, b, x, y]) = self.t.pair(e) else { return Err(err("`read`: this rule isn't about a pair")) };
        let (first, second) = held.at.split_at(self.parts_types(a)?.len());
        self.hold(y, b, second)?;
        let first = self.hold(x, a, first)?;
        self.note(key, first.clone());
        Ok(first)
    }

    /// A named value of the type `family`, if it is a constructor with its fields.
    fn written_out(&mut self, key: Key, family: u32) -> Result<Option<View>> {
        let Key::Fun(v) = key else { return Ok(None) };
        let mut body = v.f;
        for _ in 0..v.level { let N::Lam(_, b) = self.t.el.a.get(body) else { return Ok(None) }; body = b; }
        let (h, args) = self.t.el.a.head_args(body);
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        if !matches!(h, N::Global(c, _) if self.t.el.module.built_by(c) == Some(family)) || args.len() < params { return Ok(None) }
        let mut parts: Vec<_> = args.iter().map(|&x| Src { x, env: None, level: v.level, of: None }).collect();
        let fields = parts.split_off(params);
        let params = parts.iter().map(|p| self.t.term(p)).collect::<Result<_>>()?;
        Ok(Some(View::Make { head: self.t.put(h)?, params, fields }))
    }

    /// For a match on a list that has a length and places at run time: the equation that asks for these.
    ///
    /// `[x, ..rest]` is a list with 1 item or more. `x` is `xs[0]`, and `rest` is `drop(xs, 1)`. So a match on `rest`
    /// asks for `xs[1]`, and nothing is taken apart.
    fn by_places(&mut self, rec: Local, front: &[Local], arms: &[Src], on: &Src, e: &mut Exp, line: &mut Line) -> Result<Option<(Rc<Rule>, forms::Found)>> {
        let &[item, motive] = front else { return Ok(None) };
        // What it gives may mention the list only in what an equal type of the elaborator has left.
        let motive = self.t.written(motive, &mut HashMap::default())?;
        let N::Lam(_, gives) = self.t.el.a.get(motive) else { return Ok(None) };
        if self.t.el.a.depends_on(gives, 0, self.t.d)? { return Ok(None) }
        // The first places can be gone already.
        let (mut xs, mut from) = (self.t.term(on)?, 0);
        let dropped = self.t.known("List::drop")?;
        loop {
            xs = self.t.without_name(xs)?;
            let (N::Global(id, _), args) = self.t.el.a.head_args(xs) else { break };
            if id != dropped || args.len() != 3 { break }
            let Some(k) = self.literal(args[2])? else { break };
            (xs, from) = (args[1], from + k);
        }
        if matches!(self.machine(item)?, Some(Ty::Word(_))) {
            if from == 0 {
                match self.reading(on, |me| me.view(Exp { head: on.clone(), args: vec![] }, line))? {
                    View::Make { .. } => return Ok(None),
                    View::Held(held) => xs = self.held(held.term)?,
                    _ => {}
                }
                // A list that is written out is taken apart here, and not when the program runs.
                if self.t.el.a.is_closed(xs) && !self.uses_extern_c(xs) { return Ok(None) }
            }
        } else if !self.has_length(item, xs)? { return Ok(None) }
        // What it gives for the rest is the third argument of the second arm.
        let (mut arm, mut under) = (arms[1].x, 0);
        while let N::Lam(_, inner) = self.t.el.a.get(arm) { (arm, under) = (inner, under + 1); }
        if under >= 3 && self.asks(arm, under - 3)? {
            self.read_at(on);
            return self.refuse(xs, REST)
        }
        let mut ty = self.t.lower(gives, 1, 0)?;
        // What the result is applied to is a part of what is done with the list.
        let extra = Self::take(e, e.args.len()).iter().map(|x| self.t.term(x)).collect::<Result<Vec<_>>>()?;
        for &x in &extra {
            let open = self.t.whnf(ty)?;
            let N::Pi(_, b) = self.t.el.a.get(open) else { return Err(err("`read`: a match is applied to too much")) };
            ty = self.t.sub(b, x)?;
        }
        let mut f = rec;
        for a in arms { let a = self.t.term(a)?; f = self.t.apply(f, &[a])?; }
        let list = self.t.known("List")?;
        let list = self.t.global_id(list)?;
        let list = self.t.apply(list, &[item])?;
        self.t.ctx.push(list);
        let mut all = vec![self.t.var(0)?];
        for &x in &extra { all.push(self.t.shift(x, 1)?); }
        f = self.t.shift(f, 1)?;
        f = self.t.apply(f, &all)?;
        let f = self.t.leave(f)?;
        let (name, k) = if from == 0 { ("Form::match_first", None) } else { ("Form::match_from", Some(self.t.number(from as usize)?)) };
        let found = [item, ty, f, xs].into_iter().chain(k).map(|x| Some(self.t.src(x))).collect();
        Ok(Some((self.named_rule(name)?, found)))
    }

    /// Whether a word holds the length of this list, though no register holds the list.
    fn has_length(&mut self, item: Local, xs: Local) -> Result<bool> {
        let len = self.t.known("List::len")?;
        let args = [self.t.src(item), self.t.src(xs)];
        for rule in self.rules.get(&len).cloned().unwrap_or_default() {
            if matches!(rule.does, forms::Does::Holds { .. }) && self.applies(&rule, &args)?.is_some() { return Ok(true) }
        }
        Ok(false)
    }

    fn matched(&mut self, id: u32, ls: u32, e: &mut Exp, line: &mut Line) -> Result<Option<View>> {
        let family = self.t.el.module.recursors[&id];
        let shape = &self.t.el.module.families[&family];
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        let (indices, plain, ctors) = (shape.indices, shape.plain_constructors(), shape.constructor_count());
        let head = e.head.clone();
        let have = e.args.len();
        if have < params + 1 + ctors + indices + 1 || !shape.alone() {
            e.args.reverse();
            return Ok(Some(View::Opaque(self.t.whole(e)?)))
        }
        let key = self.spelled(e)?;
        if let Some(held) = self.at_hand(&key) { return Ok(Some(View::Held(held))) }
        let front = Self::take(e, params + 1);
        let arms = Self::take(e, ctors);
        Self::take(e, indices);
        let on = Self::take(e, 1).pop().unwrap();
        let front = front.iter().map(|a| self.t.term(a)).collect::<Result<Vec<_>>>()?;
        let rec = self.t.term(&head)?;
        let rec = self.t.apply(rec, &front)?;
        if family == self.list && let Some((rule, found)) = self.by_places(rec, &front, &arms, &on, e, line)? {
            return Ok(Some(View::Run(key, Run::Same(rule, found))))
        }
        let mut view = self.reading(&on, |me| me.view(Exp { head: on.clone(), args: vec![] }, line))?;
        // From here on, a message is about what is matched on.
        self.read_at(&on);
        let made = |ctor: u32| (ctor - shape.first_constructor()) as usize;
        if let View::Held(held) = &view {
            // The fields of a struct, or a constant that was named or is in a register.
            // What is held as a choice is asked, and not worked out again.
            let mut x = self.held(held.term)?;
            if family != self.boolean && (held.at.is_empty() || shape.eta) { x = self.t.whnf(x)?; }
            let (h, args) = self.t.el.a.head_args(x);
            if let N::Global(c, _) = h && self.t.el.module.built_by(c) == Some(family) {
                let head = self.t.put(h)?;
                view = View::Make { head, params: args[..params].to_vec(), fields: args[params..].iter().map(|&a| self.t.src(a)).collect() };
            }
        }
        match view {
            View::Make { head: c, fields, .. } => {
                let N::Global(c, _) = self.t.el.a.get(c) else { return Err(err("`read`: a match on a pair")) };
                let k = made(c);
                // The results for the smaller parts come after the fields.
                let children = shape.children_of(k);
                let mut inputs = fields.clone();
                for (j, &(field, arity)) in children.iter().enumerate() {
                    if arity != 0 { let x = self.t.term(&fields[field])?; return self.refuse(x, "this match recurs on a function") }
                    let mut x = rec;
                    for a in &arms { let a = self.t.term(a)?; x = self.t.apply(x, &[a])?; }
                    if indices != 0 { return self.refuse(x, "this recurs on a type with indices") }
                    let part = self.t.term(&fields[field])?;
                    let x = self.t.apply(x, &[part])?;
                    inputs.push(self.result(arms[k].x, fields.len() + j, x)?);
                }
                e.args.extend(inputs.into_iter().rev());
                e.head = arms[k].clone();
                Ok(None)
            }
            View::Opaque(x) => {
                // A struct can be taken apart whatever it is.
                if ctors == 1 && shape.eta {
                    let motive_ty = self.t.put(N::Global(family, ls))?;
                    let ty = self.t.apply(motive_ty, &front[..params])?;
                    let fields = self.fields(ty, x)?.unwrap_or_default();
                    e.args.extend(fields.into_iter().rev().map(|(x, _)| self.t.src(x)).collect::<Vec<_>>());
                    e.head = arms[0].clone();
                    return Ok(None)
                }
                let or = self.t.known("Or")?;
                self.refuse(x, if family == self.word { "no register holds a word of this width. Use 8, 16, 32 or 64 bits" }
                    else if family == or { "this is matched on, but a disjunction is a proof, and proofs are not there at run time. Test a word or a `Bool` instead" }
                    else if plain.is_none() { "this is matched on, but values of its type have others of the same type in them, and there is no form for that. Keep them in a buffer, and use places in it" }
                    else { "this is matched on, but it is not there at run time" })
            }
            view => {
                let struct_ = ctors == 1 && shape.eta;
                if struct_ {
                    let ty = self.t.put(N::Global(family, ls))?;
                    let ty = self.t.apply(ty, &front[..params])?;
                    let held = self.value_of(view, ty, line)?;
                    let x = self.held(held.term)?;
                    let fields = self.fields(ty, x)?.unwrap_or_default();
                    e.args.extend(fields.into_iter().rev().map(|(x, _)| self.t.src(x)).collect::<Vec<_>>());
                    e.head = arms[0].clone();
                    return Ok(None)
                }
                if family == self.list || family == self.word || plain.is_none() {
                    let x = self.view_term(&view)?;
                    let ty = self.t.put(N::Global(family, ls))?;
                    let ty = self.t.apply(ty, &front[..params])?;
                    let block = self.machine(ty)?.is_some_and(Ty::is_block);
                    let why = if block { self.no_block("this goes through a block, place by place. What can be done with one is to take it, write to a place and read a place") }
                        else { "this takes a buffer or word apart one piece at a time. Use a loop over its places" };
                    return self.refuse(x, why)
                }
                let extra = Self::take(e, e.args.len());
                Ok(Some(View::Run(key, Run::Cases(Box::new(Cases { family, head: rec, motive: front[params], arms, on: view, extra })))))
            }
        }
    }
}
