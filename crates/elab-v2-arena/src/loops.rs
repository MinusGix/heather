//! `while` and `for` as the library's `Loop`. The state of a loop holds the
//! variables that its body assigns. Elaborate the body with one local for each
//! of them, and then read them from the state.
//!
//! The first loop of `f` is `f::loop`, applied to what it uses from around it,
//! and `f::loop_eq` says what one round of it does.
use super::{condition::{Condition, is_loop, statements}, lend, *};

const LOOP: &str = "std::core::loop";
const RANGE: &str = "std::core::range";
pub(super) const LIST: &str = "std::data::list::core";
pub(super) const SOURCE: &str = "std::core::source";

/// A loop that was elaborated, closed over the context positions in `uses`.
pub(super) struct Found {
    pub stmt: s::StmtId,
    pub uses: Vec<(usize, Option<SymId>)>,
    /// Then it is given the results of these recursive calls.
    pub calls: Vec<Typed>,
    pub term: E,
    pub ty: E,
    /// What one round does, and its proof. It also takes the variables.
    pub equation: Typed,
    pub inputs: Vec<Option<SymId>>,
    /// Whether `on_state` packed multiple state vars (or early-return state) into pairs.
    pub packed: bool,
}

/// A loop as a declaration: its name, and how to call it and its equation.
pub(super) struct Named {
    pub name: String,
    pub found: Found,
    pub aliases: Vec<E>,
    pub modes: [Vec<Parameter>; 2],
}

/// The names of the loops in a function body and of their equations, in the
/// order of declaration: a loop comes after those inside it. The names count
/// the loops in the order of the source.
pub(super) fn names(ast: &s::Ast<'_>, body: Index) -> Vec<(s::StmtId, String)> {
    let mut loops = statements(ast, vec![body]);
    loops.retain(|&id| is_loop(ast, id));
    let mut order = loops.clone();
    order.sort_unstable_by_key(|&id| ast[id].span.start);
    loops.into_iter().map(|id| {
        let n = order.iter().position(|&x| x == id).unwrap();
        (id, if n == 0 { "loop".into() } else { format!("loop{}", n + 1) })
    }).collect()
}

/// Terms in which equal universes are the same level.
#[derive(Default)]
pub(super) struct Settled { terms: HashMap<E, E>, levels: HashMap<k::LevelExpr, u32>, lists: HashMap<Vec<u32>, u32> }

impl Arena {
    /// `x` with each universe replaced by its value. A proof from a tactic comes
    /// back like that, and a loop in it has to be the same term as elsewhere.
    pub(super) fn settled(&mut self, x: E, same: &mut Settled, d: usize) -> Result<E> {
        self.tick(d)?;
        if let Some(&y) = same.terms.get(&x) { return Ok(y) }
        let mut level = |a: &mut Self, l| -> Result<u32> {
            let value = a.levels.closed(l)?;
            if let Some(&l) = same.levels.get(&value) { return Ok(l) }
            let l = a.levels.put(value.clone())?;
            same.levels.insert(value, l);
            Ok(l)
        };
        let node = self.get(x);
        let node = match node {
            Global(id, ls) | Rec(id, ls) if ls != 0 => {
                let args = self.levels.args(ls).to_vec().into_iter().map(|l| level(self, l)).collect::<Result<Vec<_>>>()?;
                let ls = match same.lists.get(&args) {
                    Some(&ls) => ls,
                    None => {
                        let ls = self.levels.list(args.clone())?;
                        same.lists.insert(args, ls);
                        ls
                    }
                };
                if matches!(node, Rec(..)) { Rec(id, ls) } else { Global(id, ls) }
            }
            _ if let Some(l) = node.level() => node.leveled(level(self, l)?),
            _ => node.map(|y, _| self.settled(y, same, d + 1))?,
        };
        let y = self.put(node)?;
        same.terms.insert(x, y);
        Ok(y)
    }
}

impl Module {
    /// The declarations that come before a function for the loops in it.
    pub fn loop_names(ast: &s::Ast<'_>, body: Index) -> Vec<String> {
        names(ast, body).into_iter().flat_map(|(_, name)| [name.clone(), format!("{name}_eq")]).collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn named_loops(&self, ast: &s::Ast<'_>, h: &s::Header, name: &str, body: Index,
        found: &mut Vec<Found>, a: &mut Arena) -> Result<Vec<Named>>
    {
        names(ast, body).into_iter().map(|(stmt, short)| {
            let at = found.iter().position(|f| f.stmt == stmt)
                .ok_or_else(|| Box::<Error>::from("this loop can't run").at(ast[stmt].span))?;
            let mut primary = found.remove(at);
            for x in [&mut primary.term, &mut primary.ty, &mut primary.equation.0, &mut primary.equation.1] { *x = a.zonk(*x)? }
            let mut aliases = vec![];
            let mut idx = 0;
            while idx < found.len() {
                if found[idx].stmt == stmt {
                    let extra = found.remove(idx);
                    let extra_term = a.zonk(extra.term)?;
                    if extra_term == primary.term {
                        if !aliases.contains(&extra.term) { aliases.push(extra.term); }
                        if !aliases.contains(&extra_term) { aliases.push(extra_term); }
                    }
                } else {
                    idx += 1;
                }
            }
            let name = format!("{name}::{short}");
            for name in [name.clone(), format!("{name}_eq")] {
                if self.written.borrow().is_some() { break }
                self.fresh(&name).map_err(|mut e| {
                    e.message = format!("the loop here is declared as `{name}`, but this module already declares that name");
                    e.at(ast[stmt].span)
                })?;
            }
            let mode = |i: usize| h.params.get(i).map_or(Mode::Explicit, |p| p.kind.mode.calling());
            let named = |mode, name: Option<SymId>| match name {
                Some(n) => Parameter::named(mode, ast[n]),
                None => Parameter { mode, name: None },
            };
            let mut modes = [vec![], vec![]];
            if primary.uses.iter().any(|&(i, _)| mode(i) != Mode::Explicit) {
                for m in &mut modes { m.extend(primary.uses.iter().map(|&(i, name)| named(mode(i), name))) }
                for m in &mut modes { m.extend(primary.calls.iter().map(|_| named(Mode::Explicit, None))) }
                modes[1].extend(primary.inputs.iter().map(|&name| named(Mode::Explicit, name)));
            }
            Ok(Named { name, found: primary, aliases, modes })
        }).collect()
    }

    /// The declarations of the loops. From here on each loop is its name.
    pub(super) fn export_loops(&mut self, loops: &[Named], a: &mut Arena, memo: &mut Vec<Option<k1_arena::ExprId>>,
        params: u16) -> Result<Vec<Decl>>
    {
        let mut out = vec![];
        let first = self.staged_len() as u32;
        let levels = (0..params).map(|i| self.db.get_mut().intern_level(&k::LevelExpr::param(i))).collect::<k::Result<Vec<_>>>()
            .map_err(|_| "level")?;
        for Named { found, aliases, .. } in loops {
            let (ty, term) = (a.export(self, found.ty, memo, 0)?, a.export(self, found.term, memo, 0)?);
            let id = first + out.len() as u32;
            let constant = self.db.get_mut().constant(id, &levels).map_err(|_| "arena overflow")?;
            memo[found.term.index()] = Some(constant);
            for &alias in aliases {
                if alias.index() < memo.len() {
                    memo[alias.index()] = Some(constant);
                }
            }
            let (proof, eq) = (a.export(self, found.equation.0, memo, 0)?, a.export(self, found.equation.1, memo, 0)?);
            out.extend([Decl::Def(ty, term), Decl::Theorem(eq, proof)]);
        }
        Ok(out)
    }

    /// Name the loops that were published just before `id`.
    pub(super) fn register_loops(&mut self, id: u32, params: u16, loops: Vec<Named>) {
        let first = id - 2 * loops.len() as u32;
        self.record_params(first..id, params);
        for (id, Named { name, modes: [modes, eq], .. }) in (first..).step_by(2).zip(loops) {
            self.register(&format!("{name}_eq"), id + 1, eq);
            self.register(&name, id, modes);
            self.loops.extend([id, id + 1]);
        }
    }
}

/// The state of a loop.
pub(super) struct State {
    /// The variables, by name and type, outside of the loop.
    pub slots: Vec<(SymId, E)>,
    pub ty: E,
    /// What every round keeps. Its proof is bound after the variables.
    pub kept: Option<std::rc::Rc<kept::Keeping>>,
}

impl State {
    /// How many binders stand for it.
    fn width(&self) -> usize { self.slots.len() + usize::from(self.kept.is_some()) }
}

/// The new binder and the expressions for the old locals under it, in
/// binder order. Every part of a loop uses the same projections.
struct StateParts {
    dom: E,
    values: Vec<E>,
}

/// A term with its type.
type Typed = (E, E);

#[derive(Clone, Copy)]
pub(super) enum Head {
    /// The condition, and the measure if it is written.
    While(Index, Option<Index>),
    /// The name of the number, and the end.
    Count(SymId, E),
    /// The same in another type, with its `Operator::Count`.
    CountBy(SymId, Typed, Typed),
    /// The name and type of an item, and the list.
    Each(SymId, E, Typed),
    /// The same, and where the items come from: the place, its value, and its
    /// `Operator::Source`. Only for a loop that can be left early.
    Until(SymId, E, Index, Typed, Typed),
}

/// What could show that a loop ends.
struct Progress {
    /// Each number under the binders for the next state, and what it is now.
    measures: Vec<(E, E)>,
    span: s::Span,
    /// Whether the author wrote it.
    written: bool,
    /// The one that goes down.
    chosen: usize,
}

/// Why a loop isn't known to end, if omega says `why` about its measure.
#[cold]
pub(super) fn not_decreasing(why: &str, written: bool) -> String {
    if written { return format!("while decrease proof failed: {why}") }
    let why = why.strip_prefix("omega: ").unwrap_or(why);
    format!("nothing shows that this loop ends: {why}. Write `decreasing n` after the condition, with a number `n` that goes down in each round")
}

impl Elab<'_, '_> {
    fn pi(&mut self, a: E, b: E) -> Result<E> { self.a.put(Pi(a, b)) }

    /// Bind a local for each variable, that stands for it in the body.
    pub(super) fn enter(&mut self, state: &State, outer: usize) -> Result<Vec<usize>> {
        let mut input = vec![];
        for &(name, ty) in &state.slots {
            let prev_span = if self.module.record_info {
                self.visible(name).and_then(|id| self.lookup_let_span(id, name))
            } else { None };
            let ty = self.a.shift(ty, (self.ctx.len() - outer) as u32)?;
            self.starts.push((self.ctx.len(), name));
            self.ctx.push((None, ty));
            let value = self.a.put(Var(0))?;
            let ty = self.a.shift(ty, 1)?;
            let id = self.define(name, value, ty);
            if let Some(sp) = prev_span {
                self.bind_let_span(id, name, sp, false);
            }
            input.push(id);
        }
        if let Some(k) = &state.kept {
            let vars = (0..input.len()).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
            self.enter_kept(k, &vars)?;
        }
        Ok(input)
    }

    /// The state that [Self::enter] bound, and its type.
    fn bound_state(&mut self, state: &State, input: &[usize], outer: usize) -> Result<Typed> {
        let whole = self.pack_named(input)?;
        let Some(k) = &state.kept else { return Ok(whole) };
        let proof = self.a.put(Var(0))?;
        Ok((self.kept_state(k, whole.0, proof)?, self.a.shift(state.ty, (self.ctx.len() - outer) as u32)?))
    }

    /// `by` locals precede the state slots but are absent from its type.
    fn state_parts(&mut self, state: &State, by: usize) -> Result<StateParts> {
        let dom = self.a.shift(state.ty, by as u32)?;
        let mut rest = (self.a.put(Var(0))?, self.a.shift(state.ty, by as u32 + 1)?);
        let mut proof = None;
        if let Some(k) = &state.kept {
            let (now, kept) = self.parts_of_kept(k, rest.0, by as u32 + 1)?;
            (rest, proof) = (now, Some(kept));
        }
        let mut values = Vec::with_capacity(state.width());
        for i in 0..state.slots.len() {
            values.push(if i + 1 == state.slots.len() { rest.0 } else {
                let [first, more] = self.first_and_rest(rest.0, rest.1)?;
                rest = more;
                first.0
            });
        }
        values.extend(proof);
        Ok(StateParts { dom, values })
    }

    fn state_body(&mut self, parts: &StateParts, x: E) -> Result<E> {
        // Make room for the new binder outside the old ones, then replace
        // the old locals together, the innermost (the proof if any) last.
        let x = self.a.shift_at(x, 1, parts.values.len() as u32)?;
        self.a.instantiate(x, &parts.values)
    }

    pub(super) fn on_state(&mut self, state: &State, by: usize, x: E) -> Result<E> {
        let parts = self.state_parts(state, by)?;
        self.state_body(&parts, x)
    }

    /// A function on the state and its type.
    fn over_state(&mut self, parts: &StateParts, (x, ty): Typed) -> Result<Typed> {
        let (x, ty) = (self.state_body(parts, x)?, self.state_body(parts, ty)?);
        Ok((self.a.put(Lam(parts.dom, x))?, self.pi(parts.dom, ty)?))
    }

    /// A measure is a function of the variables, and not of the proof about them.
    pub(super) fn without_proof(&mut self, measure: E) -> Result<E> {
        let measure = self.a.zonk(measure)?;
        let Lam(_, body) = self.a.get(measure) else { unreachable!() };
        ensure(!self.a.depends_on(body, 0, 0)?, "a measure uses what the loop keeps")?;
        self.a.sub(body, E::NAT)
    }

    /// One round of the body: the next state as elaborated, with its unused
    /// parts, and by itself. Then the proof that a measure went down.
    fn round(&mut self, body: Index, state: &State, input: &[usize], progress: Option<&mut Progress>, d: usize) -> Result<[E; 4]> {
        self.a.tick(d)?;
        let X::Block(ss, tail) = &self.ast[body].kind else { return Err("expected a block".into()) };
        let (start, guesses, defer_base) = (self.lets.len(), self.guessed.len(), self.defers.len());
        let mut slots = input.to_vec();
        let ran = (|| -> Result<()> {
            self.statements(ss, &mut slots, None, d)?;
            if let Some(i) = tail { self.effect(*i, &mut slots, true, d)?; }
            self.run_defers(defer_base, &mut slots, d)
        })();
        self.defers.truncate(defer_base);
        ran?;
        let (mut next, mut ty) = self.pack_named(&slots[..input.len()])?;
        self.resolve()?;
        let (mut goal, mut less) = (E::NAT, E::NAT);
        if let Some(p) = progress {
            let lt = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[3];
            let lt = self.a.put(Global(lt, 0))?;
            let mut first = None;
            let values = slots[..input.len()].iter().map(|&s| Ok(self.read_slot(s)?.0)).collect::<Result<Vec<_>>>()?;
            for (i, &(new, old)) in p.measures.iter().enumerate() {
                let mut new = self.a.replace_at(new, &values, u32::from(state.kept.is_some()))?;
                if state.kept.is_some() {
                    let proof = self.a.put(Lam(E::NAT, new))?;
                    new = self.without_proof(proof)?;
                }
                goal = self.a.apply(lt, &[new, old])?;
                let sizes = (self.ctx.len(), self.lets.len(), self.facts.len());
                match self.decrease(goal, d) {
                    Ok(proof) => { (less, p.chosen, first) = (proof, i, None); break }
                    Err(e) if e.wants_more() => return Err(e),
                    Err(e) => {
                        self.ctx.truncate(sizes.0);
                        self.lets.truncate(sizes.1);
                        self.facts.truncate(sizes.2);
                        first.get_or_insert(e);
                    }
                }
            }
            if let Some(mut e) = first {
                e.message = not_decreasing(&e.message, p.written);
                return Err(e.at(p.span))
            }
        }
        if let Some(k) = &state.kept { (next, ty) = self.next_kept(k, &slots[..input.len()], next, d)?; }
        let whole = self.closed_block(start, next, ty)?;
        // The block in `whole` already retains every let for the kernel's
        // deferred conversions. The measure proof uses the values directly.
        self.lets.truncate(start);
        self.guessed.truncate(guesses);
        Ok([whole, next, less, goal])
    }

    /// Replace calls to the function that is being defined by variables. In
    /// `x`, these are to be bound between its own binders and the context.
    fn results(&mut self, mut x: E, calls: &mut Vec<Typed>) -> Result<E> {
        let Some(m) = self.measured else { return Ok(x) };
        let (n, name) = (m.arity(), self.ast[m.header.name.kind]);
        x = self.a.zonk(x)?;
        // Collect the calls first. Their number moves the other variables.
        for _ in 0..2 {
            let by = calls.len() as u32;
            let new = self.without_calls(x, n, (0, by), calls, &mut HashMap::default()).map_err(|mut e| {
                if e.message.is_empty() {
                    e.message = format!("this loop calls `{name}` with a value that changes in the loop, so the equation \
                        `{name}_eq` can't be proved. Write the loop as a recursive function with its own `decreases`");
                }
                e
            })?;
            if calls.is_empty() { return Ok(x) }
            if calls.len() as u32 == by { return Ok(new) }
        }
        unreachable!()
    }

    /// Whether this variable stands for the function that is being defined.
    fn stands_for_call(&self, index: u32) -> bool {
        let level = self.ctx.len().checked_sub(1 + index as usize);
        level.is_some_and(|l| self.ctx[l].0.is_some_and(|name| self.is_callback(name, l)))
    }

    fn without_calls(&mut self, x: E, n: usize, (depth, by): (u32, u32), calls: &mut Vec<Typed>,
        memo: &mut HashMap<(E, u32), E>) -> Result<E>
    {
        if self.a.is_closed(x) { return Ok(x) }
        if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
        self.a.tick(depth as usize)?;
        let y = match self.a.get(x) {
            Var(i) => self.a.put(Var(if i < depth { i } else { i + by }))?,
            App(..) if let (Var(f), args) = self.a.head_args(x) && args.len() == n + 1 && f >= depth && self.stands_for_call(f - depth) => {
                let (mut call, index) = (x, (f - depth) as usize);
                for _ in 0..depth {
                    if self.a.depends_on(call, 0, 0)? { return Err("".into()) }
                    call = self.a.sub(call, E::NAT)?;
                }
                // The last argument proves that the measure goes down.
                let App(asked, _) = self.a.get(call) else { unreachable!() };
                let mut known = None;
                for (i, &(other, _)) in calls.iter().enumerate() {
                    let App(other, _) = self.a.get(other) else { unreachable!() };
                    if self.a.alike(other, asked)? { known = Some(i) }
                }
                let i = if let Some(i) = known { i } else {
                    let mut ty = self.a.shift(self.ctx[self.ctx.len() - 1 - index].1, index as u32 + 1)?;
                    for arg in self.a.head_args(call).1 {
                        ty = self.a.whnf(self.module, ty, 0)?;
                        let Pi(_, cod) = self.a.get(ty) else { return Err("expected function".into()) };
                        ty = self.a.sub(cod, arg)?;
                    }
                    calls.push((call, ty));
                    calls.len() - 1
                };
                self.a.put(Var(depth + by.saturating_sub(1 + i as u32)))?
            }
            node => {
                let node = node.map(|child, bind| self.without_calls(child, n, (depth + bind, by), calls, memo))?;
                self.a.put(node)?
            }
        };
        memo.insert((x, depth), y);
        Ok(y)
    }

    /// Bind those variables.
    fn over_calls(&mut self, calls: &[Typed], (mut x, mut ty): Typed) -> Result<Typed> {
        for (i, &(_, dom)) in calls.iter().enumerate().rev() {
            let dom = self.a.shift(dom, i as u32)?;
            x = self.a.put(Lam(dom, x))?;
            ty = self.pi(dom, ty)?;
        }
        Ok((x, ty))
    }

    /// Close a loop over what it uses and record it. Return it applied to that.
    fn record(&mut self, stmt: s::StmtId, (term, ty): Typed) -> Result<E> {
        let outer = self.ctx.len();
        let term = self.a.zonk(term)?;
        let open = self.a.unsolved(term)? != 0;
        let mut calls = vec![];
        for x in [term, ty] { self.results(x, &mut calls)?; }
        let inner = (self.results(term, &mut calls)?, self.results(ty, &mut calls)?);
        let (mut x, mut t) = self.over_calls(&calls, inner)?;
        let mut uses = vec![];
        for level in (0..outer).rev() {
            if open || self.a.depends_on(x, 0, 0)? {
                let (name, dom) = self.ctx[level];
                x = self.a.put(Lam(dom, x))?;
                t = self.pi(dom, t)?;
                uses.push((level, name));
            } else {
                x = self.a.sub(x, E::NAT)?;
                t = self.a.sub(t, E::NAT)?;
            }
        }
        uses.reverse();
        let mut call = x;
        for &(level, _) in &uses {
            let v = self.a.put(Var((outer - 1 - level) as u32))?;
            call = self.a.put(App(call, v))?;
        }
        for &(v, _) in &calls { call = self.a.put(App(call, v))? }
        self.loops.push(Found { stmt, uses, calls, term: x, ty: t, equation: (E::NAT, E::NAT), inputs: vec![], packed: false });
        Ok(call)
    }

    /// Close the equation of a loop over its own binders and the parameters.
    fn equation(&mut self, at: usize, outer: usize, (mut proof, mut ty): Typed) -> Result<()> {
        while self.ctx.len() > outer {
            let dom = self.ctx.pop().unwrap().1;
            proof = self.a.put(Lam(dom, proof))?;
            ty = self.pi(dom, ty)?;
        }
        let mut calls = self.loops[at].calls.clone();
        let known = calls.len();
        (proof, ty) = (self.results(proof, &mut calls)?, self.results(ty, &mut calls)?);
        ensure(calls.len() == known, "the equation of a loop has other calls")?;
        (proof, ty) = self.over_calls(&calls, (proof, ty))?;
        for level in (0..outer).rev() {
            if self.loops[at].uses.iter().any(|u| u.0 == level) {
                let dom = self.ctx[level].1;
                proof = self.a.put(Lam(dom, proof))?;
                ty = self.pi(dom, ty)?;
            } else {
                proof = self.a.sub(proof, E::NAT)?;
                ty = self.a.sub(ty, E::NAT)?;
            }
        }
        self.loops[at].equation = (proof, ty);
        Ok(())
    }

    /// The next state under a proof about the bit, `Condition::yes` of it.
    fn under_bit(&mut self, c: &Condition, claim: Typed, next: E) -> Result<E> {
        let Some(f) = (if self.a.depends_on(next, 0, 0)? { Some(self.a.put(Lam(claim.0, next))?) } else { None }) else {
            let x = self.a.sub(next, E::NAT)?;
            return self.a.shift(x, 1)
        };
        let f = self.a.shift(f, 1)?;
        let Lam(_, body) = self.a.get(f) else { unreachable!() };
        let h = self.yes(c, claim)?;
        self.a.sub(body, h)
    }

    /// `Loop::run` of a loop, as a function of the state.
    fn running(&mut self, (call, ty): Typed, by: u32) -> Result<Typed> {
        let given = (self.a.shift(call, by)?, self.a.shift(ty, by)?);
        self.known_call(LOOP, "Loop::run", &[given])
    }

    /// A local constructor can have different parameters or fields.
    /// Constructor modes record the parameters only. In the type
    /// (A : Sort u) → (B : Sort v) → A → B → Pair A B, each field
    /// refers to the second most recent binder.
    fn ordinary_pair(&self, id: u32, ty: E) -> bool {
        let [u, v] = self.module.modes_of(id) else { return false };
        if u.mode != Mode::Implicit || v.mode != Mode::Implicit { return false }
        let Pi(a, ty) = self.a.get(ty) else { return false };
        let Pi(b, ty) = self.a.get(ty) else { return false };
        let Pi(first, ty) = self.a.get(ty) else { return false };
        let Pi(second, _) = self.a.get(ty) else { return false };
        matches!((self.a.get(a), self.a.get(b)), (Sort(_), Sort(_)))
            && matches!((self.a.get(first), self.a.get(second)), (Var(1), Var(1)))
    }

    /// The two field types are known. Inferring the second one again
    /// costs a walk over the rest of the state at every pair.
    pub(super) fn paired(&mut self, a: Typed, b: Typed) -> Result<Typed> {
        let id = self.library(PAIR, "Pair::mk")?;
        let head = self.global(id, None)?;
        if self.a.about[a.1.index()].holes || self.a.about[b.1.index()].holes || !self.ordinary_pair(id, head.1) {
            return self.apply_library(id, head, &[a, b], &[], false)
        }
        let (u, v) = (self.carrier_level(a.1, 0)?, self.carrier_level(b.1, 0)?);
        let left = (a.1, self.a.put(Sort(u))?);
        let right = (b.1, self.a.put(Sort(v))?);
        self.apply_library(id, head, &[left, right, a, b], &[], true)
    }

    fn cons(&mut self, list: E, a: E, rest: E) -> Result<E> {
        let (Global(id, ls), mut args) = self.a.head_args(list) else { return Err("expected List".into()) };
        let cons = self.module.families[&id].named_constructor("Cons").ok_or("expected List")?;
        let cons = self.a.put(Global(cons, ls))?;
        args.extend([a, rest]);
        self.a.apply(cons, &args)
    }

    /// Elaborate a loop to `Loop::run` of it. If its body can leave the
    /// function, the result is a `leave.0`, which is made by `leave.1` from the
    /// last state and by `leave.2` from what the function returns. `all` are
    /// the variables that the loop changes.
    pub(super) fn library_loop(&mut self, stmt: s::StmtId, head: Head, body: Index, all: &[usize], leave: Option<[E; 3]>, d: usize) -> Result<E> {
        let _phase = trace::phase_of("elab", "loops");
        let early = self.ends_early(body);
        if early == Some(true) && leave.is_none() { return Err(self.cannot_leave("return")) }
        let (outer, lets, known, starts) = (self.ctx.len(), self.lets.len(), self.facts.len(), self.starts.len());
        // `from` itself comes first, and not with the others.
        let from = if let Head::Until(_, _, from, ..) = head { Some(self.place(from, all, d, false)?) } else { None };
        let mut own = all.to_vec();
        if let Some(p) = &from && p.is_whole() { own.retain(|&i| i != p.root(all)) }
        let slots = &own[..];
        let (mut initial, ty) = self.pack_named(slots)?;
        let mut state = State { slots: vec![], ty, kept: None };
        for &i in slots { state.slots.push((self.lets[i].0.unwrap(), self.read_slot(i)?.1)) }
        if from.is_none() && let Some((k, start)) = self.keeping(stmt, head, body, slots, ty, d)? {
            initial = self.kept_state(&k, initial, start)?;
            state.ty = k.ty;
            state.kept = Some(k.into());
        }
        let around = self.kept_at.len();

        // What each round is given: the number or the item, then the variables.
        let capture_span = if self.module.record_info || self.resource_facts.is_some() {
            match self.ast[stmt].kind {
                s::Stmt::For { capture, .. } => Some(capture.span),
                _ => None,
            }
        } else { None };
        match head {
            Head::While(..) => {}
            Head::Count(i, _) => {
                self.ctx.push((Some(i), E::NAT));
                if let Some(sp) = capture_span {
                    if self.module.record_info { self.bind_ctx_span(self.ctx.len() - 1, i, sp); }
                    self.record_binder_ty(sp, E::NAT);
                }
            }
            Head::CountBy(i, (_, ty), _) => {
                self.ctx.push((Some(i), ty));
                if let Some(sp) = capture_span {
                    if self.module.record_info { self.bind_ctx_span(self.ctx.len() - 1, i, sp); }
                    self.record_binder_ty(sp, ty);
                }
            }
            Head::Each(a, item, (_, list)) => {
                self.ctx.push((Some(a), item));
                if let Some(sp) = capture_span {
                    if self.module.record_info { self.bind_ctx_span(self.ctx.len() - 1, a, sp); }
                    self.record_binder_ty(sp, item);
                }
                let list = self.a.shift(list, 1)?;
                self.ctx.push((None, list));
            }
            Head::Until(a, item, _, (_, ty), _) => {
                self.ctx.push((Some(a), item));
                if let Some(sp) = capture_span {
                    if self.module.record_info { self.bind_ctx_span(self.ctx.len() - 1, a, sp); }
                    self.record_binder_ty(sp, item);
                }
                let ty = self.a.shift(ty, 1)?;
                self.ctx.push((None, ty));
            }
        }
        let lead = self.ctx.len() - outer;
        let mut input = self.enter(&state, outer)?;
        let bound = (self.ctx.len() - outer) as u32;
        let (here, result) = self.bound_state(&state, &input, outer)?;
        // What is left in `from` now, and all variables with it.
        let mut every = input.clone();
        if let Some(p) = &from {
            let left = self.a.put(Var(bound - 2))?;
            if p.is_whole() {
                let at = all.iter().position(|&i| i == p.root(all)).unwrap();
                let ty = self.read_slot(all[at])?.1;
                let sym = self.lets[all[at]].0.unwrap();
                let new_id = self.define(sym, left, ty);
                if self.module.record_info {
                    self.inherit_let_span(all[at], new_id, sym);
                }
                every.insert(at, new_id);
            } else {
                self.give(p, left, &mut every, d)?;
                input.clone_from(&every);
            }
        }
        let (end, whole_state) = if early.is_some() { self.pack_named(&every)? } else { (here, result) };
        let mut measures = vec![];
        let test = match head {
            Head::While(cond, measure) => {
                if let Some(m) = measure { measures.push(self.measure(m, d)?) }
                let c = self.condition(cond, d)?;
                if measure.is_none() {
                    measures = self.distances(&c, d)?;
                    if measures.is_empty() {
                        return Err(tactics::err("nothing in this condition is a distance that could go down, such as `i < n`. \
                            Write `decreasing n` after it, with a number `n` that goes down in each round").at(self.ast[cond].span))
                    }
                }
                Some(c)
            }
            Head::Count(..) | Head::CountBy(..) => {
                let lt = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[3];
                let lt = self.a.put(Global(lt, 0))?;
                let mut ends = [self.a.put(Var(bound - 1))?, E::NAT];
                match head {
                    Head::Count(_, n) => ends[1] = self.a.shift(n, bound)?,
                    Head::CountBy(_, (n, _), by) => {
                        ends[1] = self.a.shift(n, bound)?;
                        let by = (self.a.shift(by.0, bound)?, self.a.shift(by.1, bound)?);
                        for x in &mut ends { *x = self.counting(by, "number", Some(*x), d)? }
                    }
                    _ => unreachable!(),
                }
                let [i, n] = ends;
                let below = self.a.apply(lt, &[i, n])?;
                let level = self.carrier_level(below, d)?;
                let sort = self.a.put(Sort(level))?;
                Some(self.tested(below, sort, d)?)
            }
            Head::Each(..) | Head::Until(..) => None,
        };

        // The body knows that the test held.
        let (mut claim, mut decision, mut sort) = ((E::NAT, E::NAT), (E::NAT, E::NAT), E::NAT);
        let mut facts = vec![];
        let mut progress = None;
        if let Some(c) = &test {
            claim = self.claim(c)?;
            decision = self.decided(claim)?;
            let level = self.carrier_level(claim.0, d)?;
            sort = self.a.put(Sort(level))?;
            self.facts.push(self.ctx.len());
            self.ctx.push((None, claim.0));
            let c = self.lifted(c, 1)?;
            let h = (self.a.put(Var(0))?, self.a.shift(claim.0, 1)?);
            self.facts(&c, true, h, &mut facts)?;
            if let Head::While(cond, at) = head {
                if c.is_bit() {
                    let old = self.a.shift(measures[0], 1)?;
                    facts.extend(self.positive_measure(&c, true, h, old)?)
                }
                facts.retain(|f| f.0 != h.0);
                let mut found = vec![];
                for &m in &measures {
                    let old = self.a.shift(m, 1 + facts.len() as u32)?;
                    let by = (1 + state.width() + facts.len()) as u32;
                    let new = self.a.shift_at(m, by, state.width() as u32)?;
                    found.push((new, old));
                }
                if early.is_none() { progress = Some(Progress { measures: found, span: self.ast[at.unwrap_or(cond)].span, written: at.is_some(), chosen: 0 }) }
            } else { facts.clear() }
        }
        // What the loop gives for a state, and what it gives for the last one.
        let mut given = whole_state;
        let mut last = end;
        let mut again = None;
        let mut m = E::NAT;
        let [mut whole, next, less, goal, mut out];
        if early.is_some() {
            let make = match leave {
                Some([ty, make, _]) => { given = self.a.shift(ty, bound)?; self.a.shift(make, bound)? }
                None => { let v = self.a.put(Var(0))?; self.a.put(Lam(whole_state, v))? }
            };
            last = self.a.put(App(make, end))?;
            last = self.a.beta(last)?;
            let depth = outer + bound as usize;
            let lower = if let Head::While(cond, at) = head {
                // The sum of all distances goes down if one does.
                m = *measures.last().unwrap();
                let mut new = m;
                for _ in 0..state.width() { new = self.a.put(Lam(E::NAT, new))? }
                let new = self.a.shift(new, state.width() as u32)?;
                let fields = self.state_parts(&state, 0)?;
                let (f, ty) = self.over_state(&fields, (m, E::NAT))?;
                let f = (self.a.shift(f, bound)?, self.a.shift(ty, bound)?);
                let level = self.carrier_level(result, d)?;
                let sort = self.a.put(Sort(level))?;
                let parts = [(result, sort), f, (here, result)];
                let ty = self.library_call(LOOP, "Lower", &parts, true)?.0;
                again = Some(ty);
                Some(leave::Less { make: self.library_call(LOOP, "Lower::mk", &parts, true)?.0, ty, measure: (new, m), depth,
                    span: self.ast[at.unwrap_or(cond)].span, written: at.is_some() })
            } else { None };
            [whole, out] = self.assuming_all(&facts, None, |el| {
                let by = (el.ctx.len() - depth) as u32;
                let of = [result, given, make, whole_state];
                let of = [el.a.shift(of[0], by)?, el.a.shift(of[1], by)?, el.a.shift(of[2], by)?, el.a.shift(of[3], by)?];
                let over = if let Some([.., over]) = leave { Some(el.a.shift(over, bound + by)?) } else { None };
                el.leaving_round(body, (all, &every, &input), of, over, (lower, state.kept.clone()), d + 1)
            })?;
            [next, less, goal] = [whole, E::NAT, E::NAT];
        } else {
            [whole, next, less, goal] = self.assuming_all(&facts, None, |el| el.round(body, &state, &input, progress.as_mut(), d + 1))?;
            m = progress.map_or(E::NAT, |p| measures[p.chosen]);
            out = self.a.shift(result, u32::from(test.is_some()))?;
        }
        self.facts.truncate(known);
        self.leave_kept(around);
        let round_ty = out;

        // The parts of the loop, as functions of the state.
        if test.is_some() {
            self.ctx.pop();
            (whole, out) = (self.a.put(Lam(claim.0, whole))?, self.pi(claim.0, out)?);
        }
        let ctx = self.ctx.split_off(outer);
        let mut parts = vec![];
        let fields = self.state_parts(&state, lead)?;
        let (mut name, mut unfold) = match head {
            Head::While(..) if early.is_some() => {
                for part in [(m, E::NAT), (claim.0, sort), decision] { parts.push(self.over_state(&fields, part)?); }
                // The library speaks of the state, and not of the tuple of its parts.
                let (tuple, whole) = (self.state_body(&fields, here)?, (self.state_body(&fields, whole)?, self.state_body(&fields, out)?));
                let mut whole_state = |x| -> Result<E> {
                    let (x, state) = (self.a.in_place_of(tuple, x)?, self.a.put(Var(0))?);
                    self.a.sub(x, state)
                };
                let (whole, out) = (whole_state(whole.0)?, whole_state(whole.1)?);
                parts.push((self.a.put(Lam(state.ty, whole))?, self.pi(state.ty, out)?));
                ("Loop::repeat_until", ["Loop::repeat_until_unfold", "Loop::repeat_until_next"])
            }
            Head::While(..) => {
                let less = (self.a.put(Lam(claim.0, less))?, self.pi(claim.0, goal)?);
                for part in [(m, E::NAT), (claim.0, sort), decision, (whole, out), less, (here, result)] {
                    parts.push(self.over_state(&fields, part)?);
                }
                ("Loop::repeat", ["Loop::repeat_unfold", "Loop::repeat_next"])
            }
            Head::Count(_, n) => {
                let (f, ty) = self.over_state(&fields, (whole, out))?;
                parts.extend([(n, E::NAT), (self.a.put(Lam(E::NAT, f))?, self.pi(E::NAT, ty)?)]);
                ("Loop::count", ["Loop::count_unfold", "Loop::count_next"])
            }
            Head::CountBy(_, n, by) => {
                let (f, ty) = self.over_state(&fields, (whole, out))?;
                parts.extend([by, n, (self.a.put(Lam(n.1, f))?, self.pi(n.1, ty)?)]);
                ("Loop::count_by", ["Loop::count_by_unfold", "Loop::count_by_next"])
            }
            Head::Each(_, item, _) => {
                let (f, ty) = self.over_state(&fields, (whole, out))?;
                // The body can't see the rest of the list.
                let (f, ty) = (self.a.sub(f, E::NAT)?, self.a.sub(ty, E::NAT)?);
                parts.push((self.a.put(Lam(item, f))?, self.pi(item, ty)?));
                ("Loop::each", ["Loop::each_unfold"; 2])
            }
            Head::Until(_, item, _, (_, ty), source) => {
                let left = self.a.shift(ty, 1)?;
                let (f, out) = self.over_state(&fields, (whole, out))?;
                let (f, out) = (self.a.put(Lam(left, f))?, self.pi(left, out)?);
                parts.extend([source, (self.a.put(Lam(item, f))?, self.pi(item, out)?)]);
                ("Source::until", ["Source::until_unfold"; 2])
            }
        };
        if early.is_some() {
            let (mut f, mut ty) = self.over_state(&fields, (last, given))?;
            let mut lead = lead;
            if let Head::Until(_, _, _, (_, from), _) = head {
                let from = self.a.shift(from, 1)?;
                (f, ty) = (self.a.put(Lam(from, f))?, self.pi(from, ty)?);
                lead -= 1;
            }
            for _ in 0..lead { (f, ty) = (self.a.sub(f, E::NAT)?, self.a.sub(ty, E::NAT)?) }
            parts.push((f, ty));
            (name, unfold) = match head {
                Head::While(..) => (name, unfold),
                Head::Count(..) => ("Loop::count_until", ["Loop::count_until_unfold", "Loop::count_until_next"]),
                Head::CountBy(..) => ("Loop::count_by_until", ["Loop::count_by_until_unfold", "Loop::count_by_until_next"]),
                Head::Each(..) => ("Loop::each_until", ["Loop::each_until_unfold"; 2]),
                Head::Until(..) => (name, unfold),
            }
        }
        let home = match head { Head::CountBy(..) => RANGE, Head::Until(..) => SOURCE, _ => LOOP };
        let (term, loop_ty) = self.known_call(home, name, &parts)?;
        let call = self.record(stmt, (term, loop_ty))?;
        let call = (call, loop_ty);
        let at = self.loops.len() - 1;
        if let Head::Until(_, _, _, from, _) = head {
            return self.until_loop((stmt, at), from, (&state, initial), call, (parts, term), (outer, lets, starts))
        }

        let while_outer = if matches!(head, Head::While(..)) && early.is_none() {
            Some((
                parts[1].0,
                (self.a.put(Refl(call.1, call.0))?, self.a.put(Id(call.1, call.0, term))?),
            ))
        } else {
            None
        };
        // In the equation, what a round is given are parameters.
        self.loops[at].inputs = (0..lead).map(|i| ctx[i].0).chain(state.slots.iter().map(|s| Some(s.0))).chain(state.kept.is_some().then_some(None)).collect();
        self.loops[at].packed = state.width() > 1 || early.is_some();
        self.ctx.extend(ctx);
        let run = self.running(call, bound)?.0;
        // The equation speaks of the loop by its name.
        let known = (self.a.put(Refl(call.1, call.0))?, self.a.put(Id(call.1, call.0, term))?);
        let loop_call = (self.a.shift(call.0, bound)?, self.a.shift(call.1, bound)?);
        parts.push(known);
        for p in &mut parts { *p = (self.a.shift(p.0, bound)?, self.a.shift(p.1, bound)?) }
        let mut start = (here, result);
        let first = self.a.put(Var(bound.saturating_sub(1)))?;
        match head {
            Head::Until(..) => unreachable!(),
            Head::While(..) => {}
            Head::Count(..) => {
                start = self.paired((first, E::NAT), start)?;
                parts.push((first, E::NAT));
            }
            Head::CountBy(_, (_, ty), _) => {
                let ty = self.a.shift(ty, bound)?;
                start = self.paired((first, ty), start)?;
                parts.push((first, ty));
            }
            Head::Each(_, _, (_, list)) => {
                let list = self.a.shift(list, bound)?;
                let rest = self.a.put(Var(bound - 2))?;
                let cons = self.cons(list, first, rest)?;
                start = self.paired((cons, list), start)?;
                let item = self.a.shift(self.ctx[outer].1, bound)?;
                parts.extend([(first, item), (rest, list)]);
            }
        }
        // What comes after this round, under the proof of the test. If the body
        // can end the loop, it is a function of the state that goes on.
        let base = self.ctx.len();
        if test.is_some() { self.ctx.push((None, claim.0)); }
        let mut next = next;
        let mut turn = None;
        if early.is_some() {
            let up = u32::from(test.is_some());
            let ty = if let Some(ty) = again { self.a.shift(ty, up)? } else { self.a.shift(result, up)? };
            self.ctx.push((None, ty));
            turn = Some((next, ty));
            let t = self.a.put(Var(0))?;
            next = if again.is_some() { let ty = self.a.shift(ty, 1)?; self.a.projection(self.module, t, ty, "next")?.0 } else { t };
        }
        let up = (self.ctx.len() - base) as u32;
        let next = (next, self.a.shift(result, up)?);
        let here_first = self.a.shift(first, up)?;
        let mut after = match head {
            Head::Until(..) => unreachable!(),
            Head::While(..) => next.0,
            Head::Count(..) => {
                let add = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[0];
                let (add, one) = (self.a.put(Global(add, 0))?, self.a.put(Lit(1))?);
                let more = self.a.apply(add, &[here_first, one])?;
                self.paired((more, E::NAT), next)?.0
            }
            Head::CountBy(_, (_, ty), by) => {
                let (ty, by) = (self.a.shift(ty, bound + up)?, (self.a.shift(by.0, bound + up)?, self.a.shift(by.1, bound + up)?));
                let more = self.counting(by, "next", Some(here_first), d)?;
                self.paired((more, ty), next)?.0
            }
            Head::Each(_, _, (_, list)) => {
                let list = self.a.shift(list, bound + up)?;
                let rest = self.a.put(Var(bound - 2 + up))?;
                self.paired((rest, list), next)?.0
            }
        };
        if let Some((round, ty)) = turn {
            let lifted = self.a.shift(run, up)?;
            let goes = self.a.put(App(lifted, after))?;
            self.ctx.pop();
            let goes = self.a.put(Lam(ty, goes))?;
            let given = self.a.shift(given, up - 1)?;
            after = self.then_leaving((round, round_ty), ty, given, goes, d)?;
        }
        self.ctx.truncate(base);
        parts.push((here, result));
        let unfold = if test.is_some() && !self.a.depends_on(after, 0, 0)? {
            // Without the proof of the test, the round is a plain choice.
            let after = self.a.sub(after, E::NAT)?;
            let lifted = self.a.shift(after, 1)?;
            let whole = if early.is_some() { given } else { start.1 };
            let up = self.a.shift(whole, 1)?;
            let same = self.a.put(Refl(up, lifted))?;
            let same_ty = self.a.put(Id(up, lifted, lifted))?;
            parts.extend([(after, whole), (self.a.put(Lam(claim.0, same))?, self.pi(claim.0, same_ty)?)]);
            unfold[1]
        } else { unfold[0] };
        let (proof, mut ty) = self.known_call_named(home, unfold, &parts, &[("l", loop_call)])?;
        // A word range with an early exit already has an equation in terms
        // of Range::under and Leaving::then. Comparing it with a second
        // expansion can force the entire round, even for a symbolic index.
        // Keep the source test visible in the other equations so that a
        // proof can split on it directly after rewriting.
        if early.is_none() || !matches!(head, Head::CountBy(..)) {
            let left = self.a.put(App(run, start.0))?;
            let right = if let Some(c) = &test {
                let known = self.under_bit(c, claim, after)?;
                let lifted = self.a.shift(run, 1)?;
                let yes = if early.is_some() { known } else { self.a.put(App(lifted, known))? };
                let no = self.a.shift(last, 1)?;
                self.chosen(c, given, [yes, no], d)?
            } else if early.is_some() { after } else { self.a.put(App(run, after))? };
            ty = self.a.put(Id(given, left, right))?;
        }
        self.equation(at, outer, (proof, ty))?;
        self.lets.truncate(lets);
        self.starts.truncate(starts);

        let start = match head {
            Head::Until(..) => unreachable!(),
            Head::While(..) => (initial, state.ty),
            Head::Count(..) => { let zero = self.a.put(Zero)?; self.paired((zero, E::NAT), (initial, state.ty))? }
            Head::CountBy(_, (_, ty), by) => {
                let first = self.counting(by, "first", None, d)?;
                self.paired((first, ty), (initial, state.ty))?
            }
            Head::Each(_, _, list) => self.paired(list, (initial, state.ty))?,
        };
        let run = self.running(call, 0)?.0;
        let end = self.a.put(App(run, start.0))?;
        if let Some((p_fn, wknown)) = while_outer
            && self.module.library(LOOP, "Loop::repeat_rule").is_some()
            && let Ok(Ok((stopped_proof, stopped_ty))) = self.tried(|el| {
                let s_ty = state.ty;
                let s_var = el.a.put(Var(0))?;
                let p_fn_up = el.a.shift(p_fn, 1)?;
                let p_s = el.a.put(App(p_fn_up, s_var))?;
                let p_s = el.a.beta(p_s)?;
                let empty = el.a.put(Empty(0))?;
                let unit = el.a.put(Unit(0))?;
                let triv = el.a.put(Triv(0))?;
                let sort0 = el.a.put(Sort(0))?;
                let not_p_s = el.pi(p_s, empty)?;
                let i_fn = (el.a.put(Lam(s_ty, unit))?, el.pi(s_ty, sort0)?);
                let q_fn = (el.a.put(Lam(s_ty, not_p_s))?, el.pi(s_ty, sort0)?);
                let k1 = el.a.put(Lam(unit, triv))?;
                let k2 = el.a.put(Lam(p_s, k1))?;
                let keeps_term = el.a.put(Lam(s_ty, k2))?;
                let kt1 = el.pi(unit, unit)?;
                let kt2 = el.pi(p_s, kt1)?;
                let keeps_ty = el.pi(s_ty, kt2)?;
                let no_var = el.a.put(Var(1))?;
                let not_p_s2 = el.a.shift(not_p_s, 2)?;
                let d1 = el.a.put(Lam(unit, no_var))?;
                let d2 = el.a.put(Lam(not_p_s, d1))?;
                let done_term = el.a.put(Lam(s_ty, d2))?;
                let dt1 = el.pi(unit, not_p_s2)?;
                let dt2 = el.pi(not_p_s, dt1)?;
                let done_ty = el.pi(s_ty, dt2)?;
                let (pr, ty) = el.known_call(
                    LOOP,
                    "Loop::repeat_rule",
                    &[call, wknown, i_fn, q_fn, (keeps_term, keeps_ty), (done_term, done_ty), start, (triv, unit)],
                )?;
                let ty = el.a.beta(ty)?;
                Ok((pr, ty))
            })
        {
            let ctx_tys = self.ctx.iter().map(|x| x.1).collect();
            self.while_facts.push((ctx_tys, stopped_proof, stopped_ty));
        }
        // If it can leave the function, it gives the variables without a proof.
        match &state.kept { Some(k) if early.is_none() => self.after_loop(k, &state.slots, end), _ => Ok(end) }
    }

    /// The equation of a loop over `&mut from` that can be left early, and what
    /// the loop gives. It asks `from` for the next one, so it holds for any.
    fn until_loop(&mut self, (stmt, at): (s::StmtId, usize), from: Typed, (state, initial): (&State, E), call: Typed,
        (mut parts, term): (Vec<Typed>, E), (outer, lets, starts): (usize, usize, usize)) -> Result<E>
    {
        let name = if let s::Stmt::For { iter, .. } = self.ast[stmt].kind && let Some(from) = self.marked(iter) && let X::Path(p) = &self.ast[from].kind && let [x] = p.as_slice() { Some(x.kind) } else { None };
        self.loops[at].inputs = std::iter::once(name).chain(state.slots.iter().map(|s| Some(s.0))).collect();
        self.loops[at].packed = true;
        self.ctx.push((name, from.1));
        let input = self.enter(state, outer)?;
        let bound = (self.ctx.len() - outer) as u32;
        let known = (self.a.put(Refl(call.1, call.0))?, self.a.put(Id(call.1, call.0, term))?);
        let loop_call = (self.a.shift(call.0, bound)?, self.a.shift(call.1, bound)?);
        parts.push(known);
        for p in &mut parts { *p = (self.a.shift(p.0, bound)?, self.a.shift(p.1, bound)?) }
        let first = (self.a.put(Var(bound - 1))?, self.a.shift(from.1, bound)?);
        parts.extend([first, self.pack_named(&input)?]);
        let (proof, ty) = self.known_call_named(SOURCE, "Source::until_unfold", &parts, &[("l", loop_call)])?;
        let (proof, ty) = (self.a.zonk(proof)?, self.a.zonk(ty)?);
        let ty = self.a.beta(ty)?;
        self.equation(at, outer, (proof, ty))?;
        self.lets.truncate(lets);
        self.starts.truncate(starts);
        let start = self.paired(from, (initial, state.ty))?;
        let run = self.running(call, 0)?.0;
        self.a.put(App(run, start.0))
    }

    /// A field of `Operator::Count`.
    fn counting(&mut self, by: Typed, field: &str, x: Option<E>, d: usize) -> Result<E> {
        let f = self.revealed(by, field, d)?;
        let Some(x) = x else { return Ok(f) };
        let x = self.a.put(App(f, x))?;
        self.a.beta(x)
    }

    /// `for x in &mut from`. It goes over the list of all that comes from this
    /// place, and leaves there what is left then.
    pub(super) fn source_loop(&mut self, stmt: s::StmtId, from: Index, capture: SymId, body: Index, slots: &mut [usize], d: usize) -> Result<()> {
        let _phase = trace::phase_of("elab", "loops");
        if self.ends_early(body).is_some() {
            let (inner, head) = self.until(from, capture, body, slots, d)?;
            let state = self.pack_named(&inner)?.1;
            let result = self.library_loop(stmt, head, body, &inner, None, d + 1)?;
            return self.unpack((result, state), &inner, slots)
        }
        let (place, given, item) = self.source(from, body, slots, d)?;
        let coming = self.library_call(SOURCE, "coming", &given, true)?;
        let (ended, _) = self.library_call(SOURCE, "ended", &given, true)?;
        self.update(slots, vec![body], Some(capture), |el, inner, _| el.library_loop(stmt, Head::Each(capture, item, coming), body, inner, None, d + 1))?;
        self.give(&place, ended, slots, d)
    }

    /// The same if the body can leave the loop. Then it asks for one after the
    /// other, and what is left is the last value of `from`.
    pub(super) fn until(&mut self, from: Index, capture: SymId, body: Index, slots: &[usize], d: usize) -> Result<(Vec<usize>, Head)> {
        let (place, [_, _, source, value], item) = self.source(from, body, slots, d)?;
        let mut inner = self.assigned(vec![body], slots)?;
        inner.push(place.root(slots));
        let inner = slots.iter().copied().filter(|&id| inner.contains(&id) && self.shown(id) && self.lets[id].0 != Some(capture)).collect();
        Ok((inner, Head::Until(capture, item, from, value, source)))
    }

    /// The place, what the library's functions about it are given, and what
    /// comes from there.
    fn source(&mut self, from: Index, body: Index, slots: &[usize], d: usize) -> Result<(lend::Place, [Typed; 4], E)> {
        if let Some(i) = lend::user_of(self.ast, from, body) {
            return Err(tactics::err(format!("this loop takes everything that comes from `{0}`, so its body can't use `{0}`", lend::text(self.ast, from).unwrap_or_default())).at(self.ast[i].span))
        }
        let span = self.ast[from].span;
        let place = self.place(from, slots, d, false).map_err(|e| e.at(span))?;
        let (value, _) = self.infer(from, d)?;
        let ty = self.place_type(&place, slots, d)?;
        let ty = self.a.zonk(ty)?;
        let sort = self.a.put(Sort(0))?;
        let item = self.implicit(sort)?;
        let Some(source) = self.instance_in(SOURCE, "Source", &[ty, item])? else {
            if self.module.library(SOURCE, "Operator::Source").is_none() {
                return Err(tactics::err(format!("`for x in &mut …` needs `{SOURCE}`. Import it")).at(self.ast[from].span))
            }
            return Err(tactics::err(format!("nothing comes from a `{}`. Say what does with an instance of `Operator::Source`",
                self.format_local(ty, self.ctx.len()))).at(self.ast[from].span))
        };
        let item = self.a.zonk(item)?;
        let mut sorts = [ty, item];
        for t in &mut sorts {
            let level = self.carrier_level(*t, d)?;
            *t = self.a.put(Sort(level))?;
        }
        Ok((place, [(ty, sorts[0]), (item, sorts[1]), source, (value, ty)], item))
    }

    /// What a `for` goes over: a number, or a list. Other types with the
    /// shape of a list or an `Option` give a list first.
    pub(super) fn counted(&mut self, iter: Index, capture: SymId, d: usize) -> Result<Head> {
        let (x, ty) = self.infer(iter, d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        if self.a.get(ty) == Nat { return Ok(Head::Count(capture, x)) }
        if let Some((by, class, ids)) = self.operator_instance_from("Count", &[ty])? {
            // It comes first, so nobody may know the type and not the instance.
            let about = self.a.mentioned(ty)?;
            if let Some(&id) = ids.first() && !self.module.names.own(id) && !self.module.bring(&about, &ids) && self.peeked(|el| el.state_shape(ty, true)).is_ok()
            {
                let (name, shown) = (self.instance_name(id), self.format_local(ty, self.ctx.len()));
                return Err(instance::two_meanings(format!("`for` could count up to this `{shown}`, by {name}, or go over what is in it")))
            }
            return Ok(Head::CountBy(capture, (x, ty), (by, class)))
        }
        let shape = match self.state_shape(ty, true) {
            Err(e) if !e.is_resource_error() => return Err(tactics::err(format!("`for` can't go over `{}`. It takes a number, a list, \
                or a type with an instance of `Operator::Count`", self.format_local(ty, self.ctx.len()))).at(self.ast[iter].span)),
            shape => shape?,
        };
        let item = shape.element.unwrap();
        let id = self.library(LIST, "List")?;
        if let (Global(own, _), _) = self.a.head_args(ty) && own == id { return Ok(Head::Each(capture, item, (x, ty))) }
        let level = self.carrier_level(item, d)?;
        let sort = self.a.put(Sort(level))?;
        let list = self.known_call(LIST, "List", &[(item, sort)])?.0;
        let elim = self.state_elim(ty, list, d)?;
        let (Global(_, ls), args) = self.a.head_args(list) else { return Err("expected List".into()) };
        let nil = self.module.families[&id].named_constructor("Nil").ok_or("expected List")?;
        let nil = self.a.put(Global(nil, ls))?;
        let nil = self.a.apply(nil, &args)?;
        // The step takes the item, and for a list the tail and its result.
        let by = if shape.option { 1 } else { 3 };
        let up = self.a.shift(list, by)?;
        let first = self.a.put(Var(by - 1))?;
        let rest = if shape.option { self.a.shift(nil, by)? } else { self.a.put(Var(0))? };
        let mut step = self.cons(up, first, rest)?;
        if !shape.option {
            let result = self.a.shift(list, 2)?;
            step = self.a.put(Lam(result, step))?;
            let tail = self.a.shift(ty, 1)?;
            step = self.a.put(Lam(tail, step))?;
        }
        let step = self.a.put(Lam(item, step))?;
        let x = self.a.apply(elim, &if shape.base_first { [nil, step, x] } else { [step, nil, x] })?;
        Ok(Head::Each(capture, item, (x, list)))
    }
}
