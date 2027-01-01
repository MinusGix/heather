//! Leaving a function early, with `return` or `e?`, and a loop, with `break`
//! or `continue`.
//!
//! What comes after a statement that can leave stands inside the arm in which
//! the function goes on. So `let x := o?; rest` is
//! `match o { None => None, Some(x) => rest }`, and in `if c { return e; } rest`
//! the rest is the other branch. Where several branches go on, or in a loop,
//! the statement gives a `Leaving`: the variables it changed, or the result of
//! the function.
use super::{condition::parts, lend::Ending, *};
use s::Stmt;
use std::rc::Rc;

const LOOP: &str = "std::core::loop";
const OPTION: &str = "std::core::option";
const RESULT: &str = "std::core::result";

/// What a statement around this place takes its value for, and what comes after it.
pub(super) struct Rest<'a> {
    stmt: s::StmtId,
    /// The type of the value, if it is known, with the depth of its context.
    expected: Option<(E, usize)>,
    after: &'a [s::StmtId],
    tail: Option<Index>,
    /// Where the value of the block goes. Without it, that is the end.
    then: Option<Rc<Rest<'a>>>,
    /// How many names, variables, and defers there were before the statement.
    lets: usize,
    ctx: usize,
    slots: usize,
    defers: usize,
}

/// A term over the context up to `.1`.
type Known = (E, usize);

/// What this place can leave: the function, or a loop in it.
#[derive(Clone)]
pub(super) struct Target {
    /// How it ends, with what its variables are now.
    end: Ending,
    goal: Known,
    /// What says to the statements around this place that it was left, the
    /// inner ones first.
    around: Vec<Known>,
    /// For a loop, its result as a function of these variables.
    result: Option<Known>,
    last: Vec<usize>,
}

/// The state that goes on to the next round, or to the rest of the block.
#[derive(Clone)]
pub(super) struct Stays {
    /// `Stay<S, R>`.
    make: Known,
    /// The type of the state.
    state: Known,
    /// In a `while`, the proof that a measure went down.
    pub less: Option<Less>,
    /// What the loop keeps.
    pub kept: Option<Rc<kept::Keeping>>,
}

#[derive(Clone)]
pub(super) struct Less {
    /// `Lower::mk<S>(m, s)`.
    pub make: E,
    /// `Lower<S>(m, s)`.
    pub ty: E,
    /// The measure as a function of the variables, and what it is now.
    pub measure: (E, E),
    pub depth: usize,
    pub span: s::Span,
    pub written: bool,
}

/// How a place ends, and with what.
#[derive(Clone)]
pub(super) struct Ended<'a> {
    pub end: Ending,
    pub rest: Option<Rc<Rest<'a>>>,
}

#[derive(Clone, Copy, PartialEq)]
enum Way { Return, Break, Continue }

impl Way {
    fn word(self) -> &'static str {
        match self { Way::Return => "return", Way::Break => "break", Way::Continue => "continue" }
    }
}

/// `break` or `continue` as a statement.
fn jump(ast: &s::Ast<'_>, i: Index) -> Option<Way> {
    let X::Path(p) = &ast[i].kind else { return None };
    let [name] = p.as_slice() else { return None };
    match ast[name.kind] { "break" => Some(Way::Break), "continue" => Some(Way::Continue), _ => None }
}

/// Whether running this can leave the function, and whether it can leave the
/// loop around it.
fn leaves(ast: &s::Ast<'_>, i: Index) -> [bool; 2] { exits(ast, i).map(|e| e.is_some()) }

/// What in this leaves the function, and what leaves the loop around it.
fn exits(ast: &s::Ast<'_>, i: Index) -> [Option<(&'static str, s::Span)>; 2] {
    let (mut found, mut todo) = ([None; 2], vec![(i, true)]);
    let jumps = |i: Index, own| if own { jump(ast, i).map(|way| (way.word(), ast[i].span)) } else { None };
    while let Some((i, own)) = todo.pop() {
        found[1] = found[1].or(jumps(i, own));
        match &ast[i].kind {
            // What a function does when it is called is its own.
            X::Lambda(..) | X::By(_) => continue,
            X::Try(_) => found[0] = found[0].or(Some(("?", ast[i].span))),
            X::Block(ss, tail) => {
                found[1] = found[1].or(tail.and_then(|i| jumps(i, own)));
                for &id in ss {
                    let mut cur = id;
                    while let Stmt::Defer(inner) = ast[cur].kind { cur = inner; }
                    match ast[cur].kind {
                        Stmt::Return(_) => found[0] = found[0].or(Some(("return", ast[cur].span))),
                        Stmt::Eval(i) => found[1] = found[1].or(jumps(i, own)),
                        Stmt::While(cond, body) => { todo.extend([(cond, own), (body, false)]); continue }
                        Stmt::For { iter, body, .. } => { todo.extend([(iter, own), (body, false)]); continue }
                        _ => {}
                    }
                    let mut inside = vec![];
                    match ast[cur].kind {
                        Stmt::Bind { value, .. } => inside.push(value),
                        Stmt::Assign(a, b) => inside.extend([a, b]),
                        Stmt::Return(x) => inside.extend(x),
                        Stmt::Eval(x) => inside.push(x),
                        _ => {}
                    }
                    todo.extend(inside.into_iter().map(|i| (i, own)));
                }
                todo.extend(tail.map(|i| (i, own)));
                continue
            }
            _ => {}
        }
        let mut inside = vec![];
        parts(ast, i, &mut inside, &mut vec![]);
        todo.extend(inside.into_iter().map(|i| (i, own)));
    }
    found
}

/// Any disallowed early exit (`return`, `?`, or escaping `break`/`continue`)
/// inside a deferred statement. Loops inside a `defer` may still `break` or
/// `continue` themselves.
pub(super) fn defer_exit(ast: &s::Ast<'_>, mut id: s::StmtId) -> Option<(&'static str, s::Span)> {
    while let Stmt::Defer(inner) = ast[id].kind { id = inner; }
    let any = |i: Index| {
        let [f, l] = exits(ast, i);
        f.or(l)
    };
    match ast[id].kind {
        Stmt::Return(_) => Some(("return", ast[id].span)),
        Stmt::Eval(i) => jump(ast, i).map(|w| (w.word(), ast[i].span)).or_else(|| any(i)),
        Stmt::Bind { value, .. } => any(value),
        Stmt::Assign(a, b) => any(a).or_else(|| any(b)),
        Stmt::While(cond, body) => any(cond).or_else(|| exits(ast, body)[0]),
        Stmt::For { iter, body, .. } => any(iter).or_else(|| exits(ast, body)[0]),
        Stmt::Defer(_) => unreachable!(),
    }
}

/// Whether a deferred statement should be hoisted to a single join point when
/// the remainder of its block can exit early (any loop, multi-statement block,
/// or conditional/match cleanup).
fn should_hoist_defer(ast: &s::Ast<'_>, mut id: s::StmtId) -> bool {
    while let Stmt::Defer(inner) = ast[id].kind { id = inner; }
    match ast[id].kind {
        Stmt::While(..) | Stmt::For { .. } => true,
        Stmt::Eval(i) => expr_hoist_defer(ast, i),
        _ => false,
    }
}

fn expr_hoist_defer(ast: &s::Ast<'_>, i: Index) -> bool {
    match &ast[i].kind {
        &X::Group(x) => expr_hoist_defer(ast, x),
        X::Block(ss, tail) => {
            ss.len() > 1
                || (ss.len() == 1 && tail.is_some())
                || ss.iter().any(|&s| should_hoist_defer(ast, s))
                || tail.is_some_and(|t| expr_hoist_defer(ast, t))
        }
        X::If { .. } | X::Match(..) => true,
        _ => false,
    }
}

/// Whether this can leave the function that it is the body of.
pub(super) fn returns(ast: &s::Ast<'_>, i: Index) -> bool { leaves(ast, i)[0] }

/// Whether something can come after this.
fn goes_on(ast: &s::Ast<'_>, i: Index) -> bool {
    match &ast[i].kind {
        &X::Group(x) => goes_on(ast, x),
        X::Block(ss, tail) => ss.iter().all(|&id| match ast[id].kind {
            Stmt::Return(_) => false,
            Stmt::Eval(x) => jump(ast, x).is_none() && goes_on(ast, x),
            Stmt::Bind { value: x, .. } | Stmt::Assign(_, x) => goes_on(ast, x),
            Stmt::Defer(_) | Stmt::While(..) | Stmt::For { .. } => true,
        }) && tail.is_none_or(|i| jump(ast, i).is_none() && goes_on(ast, i)),
        X::Call(..) if let Some(block) = ast.names_first(i) => goes_on(ast, block),
        &X::If { yes, no, .. } => goes_on(ast, yes) || goes_on(ast, no),
        X::Match(_, _, _, arms) => arms.is_empty() || arms.iter().any(|a| goes_on(ast, a.kind.body)),
        _ => jump(ast, i).is_none(),
    }
}

impl<'a> Elab<'a, '_> {
    /// Whether this can leave what it is in.
    pub(super) fn can_leave(&self, i: Index) -> bool {
        if self.targets.is_empty() { return false }
        let [function, own] = leaves(self.ast, i);
        function && self.targets[0].result.is_none() || own
    }

    /// Refuse a statement with a branch that can leave, where nothing says what
    /// comes after it. Its value would be taken for that of the variables.
    pub(super) fn stays_here(&self, i: Index) -> Result<()> {
        if !self.branches_leave(i) { return Ok(()) }
        let (word, span) = exits(self.ast, i).into_iter().flatten().next().unwrap();
        Err(self.cannot_leave(word).at(span))
    }

    fn statement_leaves(&self, id: s::StmtId) -> bool {
        match self.ast[id].kind {
            Stmt::Return(_) => true,
            Stmt::Eval(i) => jump(self.ast, i).is_some() || self.can_leave(i),
            Stmt::Bind { value, .. } => self.can_leave(value),
            Stmt::Assign(a, b) => self.can_leave(a) || self.can_leave(b),
            // Its own `break` is no concern of what is around it.
            Stmt::While(a, body) | Stmt::For { iter: a, body, .. } => self.can_leave(a) || self.loop_returns(body),
            // A `defer` only registers cleanup; its body is validated when reached.
            Stmt::Defer(_) => false,
        }
    }

    /// Whether the body of a loop can leave the function.
    fn loop_returns(&self, body: Index) -> bool { self.targets.first().is_some_and(|t| t.result.is_none()) && leaves(self.ast, body)[0] }

    /// Whether the body of a loop can end the loop, and whether it can leave
    /// the function.
    pub(super) fn ends_early(&self, body: Index) -> Option<bool> {
        let returns = self.loop_returns(body);
        (returns || leaves(self.ast, body)[1]).then_some(returns)
    }

    /// The body of a function that can be left.
    pub(super) fn left_early(&mut self, i: Index, goal: E, end: &Ending, d: usize) -> Result<E> {
        let around = std::mem::replace(&mut self.targets, vec![Target { end: end.clone(), goal: (goal, self.ctx.len()), around: vec![], result: None, last: vec![] }]);
        let x = self.ending(i, goal, end, d);
        self.targets = around;
        x
    }

    /// The body of a `λ`. What it leaves is the `λ`.
    pub(super) fn own_body(&mut self, i: Index, goal: E, d: usize) -> Result<E> {
        if self.ast.exits && returns(self.ast, i) {
            let outer_defers = std::mem::take(&mut self.defers);
            let x = self.left_early(i, goal, &Ending { slots: vec![], count: 0, answers: true, inside: true, stays: None, defer_base: 0 }, d);
            self.defers = outer_defers;
            return x
        }
        self.outside(|el| el.check(i, goal, d))
    }

    /// Run `f` where nothing can be left.
    pub(super) fn outside<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let around = std::mem::take(&mut self.targets);
        let outer_defers = std::mem::take(&mut self.defers);
        let x = f(self);
        self.defers = outer_defers;
        self.targets = around;
        x
    }

    // # Variables

    /// A variable has a new value.
    pub(super) fn now(&mut self, old: usize, new: usize) {
        for slot in self.targets.iter_mut().flat_map(|t| &mut t.end.slots) { if *slot == old { *slot = new } }
    }

    /// The variables of what can be left, to put them back after a branch.
    pub(super) fn left_slots(&self) -> Vec<Vec<usize>> { self.targets.iter().map(|t| t.end.slots.clone()).collect() }

    pub(super) fn put_back(&mut self, slots: Vec<Vec<usize>>) {
        for (t, slots) in self.targets.iter_mut().zip(slots) { t.end.slots = slots }
    }

    /// An arm returning directly from the function has the result type
    /// specialized by the match. Use it for early exits as well as the tail.
    /// Inside a loop or a join the arm instead produces a wrapper around
    /// the function result, so it cannot replace the return target.
    pub(super) fn with_arm_goal<T>(&mut self, goal: E, body: impl FnOnce(&mut Self) -> T) -> T {
        let Some(t) = self.targets.first_mut().filter(|t| t.result.is_none() && t.around.is_empty()) else { return body(self) };
        let old = std::mem::replace(&mut t.goal, (goal, self.ctx.len()));
        let result = body(self);
        self.targets[0].goal = old;
        result
    }

    fn at(&mut self, (x, depth): Known) -> Result<E> { self.a.shift(x, (self.ctx.len() - depth) as u32) }

    // # Leaving

    /// The result, as the statements around this place expect it.
    fn told(&mut self, mut x: E, around: &[Known]) -> Result<E> {
        for &f in around {
            let f = self.at(f)?;
            x = self.a.put(App(f, x))?;
        }
        Ok(x)
    }

    /// `return e;`, `break;` or `continue;`.
    fn jumps(&mut self, way: Way, value: Option<Index>, d: usize) -> Result<E> {
        let at = if way == Way::Return { 0 } else { self.targets.len() - 1 };
        let target = self.targets[at].clone();
        if way != Way::Return && target.result.is_none() { return Err(tactics::err(format!("`{}` is for a loop, and there is none around it", way.word()))) }
        let goal = self.at(target.goal)?;
        let x = match way {
            Way::Return => {
                self.targets[at].around.clear();
                let x = match value {
                    Some(i) => self.ending(i, goal, &target.end, d)?,
                    None => {
                        if target.end.answers {
                            let (ty, unit) = (self.answer_type(goal, &target.end, d)?, self.a.put(Unit(0))?);
                            if self.a.attempt(self.module, unit, ty, true).is_err() {
                                let ty = self.format_local(ty, self.ctx.len());
                                return Err(tactics::err(format!("this function returns a `{ty}`, so `return` needs a value")))
                            }
                        }
                        let unit = self.a.put(Triv(0))?;
                        self.gathered(unit, goal, &target.end, d)?
                    }
                };
                self.targets[at].around = target.around.clone();
                x
            }
            Way::Continue => self.gathered(E::NAT, goal, &target.end, d)?,
            Way::Break => {
                let (start, before) = (self.lets.len(), self.left_slots());
                let mut end_slots = target.end.slots.clone();
                let res = (|| -> Result<E> {
                    self.run_defers(target.end.defer_base, &mut end_slots, d)?;
                    let slots: Vec<_> = target.last.iter().map(|&i| end_slots[i]).collect();
                    let state = self.pack_named(&slots)?.0;
                    let result = self.at(target.result.unwrap())?;
                    let x = self.a.put(App(result, state))?;
                    self.a.beta(x)
                })();
                self.put_back(before);
                let x = res.and_then(|x| self.closed_block(start, x, goal));
                self.lets.truncate(start);
                x?
            }
        };
        self.told(x, &target.around)
    }

    /// The end of the function where `e?` found no value.
    fn left_with(&mut self, answer: E, d: usize) -> Result<E> {
        let target = self.targets[0].clone();
        let goal = self.at(target.goal)?;
        let x = self.gathered(answer, goal, &target.end, d)?;
        self.told(x, &target.around)
    }

    /// Match on what `e?` is about, and go on with the value in it.
    fn questioned(&mut self, i: Index, goal: E, d: usize, go: &mut dyn FnMut(&mut Self, E) -> Result<E>) -> Result<E> {
        let X::Try(from) = self.ast[i].kind else { unreachable!() };
        let (v, ty) = self.infer(from, d)?;
        let (v, ty) = (self.a.zonk(v)?, self.a.zonk(ty)?);
        let found = self.a.whnf(self.module, ty, d)?;
        let (option, result) = (self.module.library(OPTION, "Option"), self.module.library(RESULT, "Result"));
        let kind = |el: &Self, t: E| match el.a.head_of(t) {
            Global(id, _) if Some(id) == option => Some(true),
            Global(id, _) if Some(id) == result => Some(false),
            _ => None,
        };
        let end = self.targets[0].end.clone();
        let whole = self.at(self.targets[0].goal)?;
        let answer = if end.answers { self.answer_type(whole, &end, d)? } else { self.a.put(Unit(0))? };
        let wanted = self.a.whnf(self.module, answer, d)?;
        let shown = |el: &mut Self, t| el.format_local(t, el.ctx.len());
        let is_option = match (kind(self, found), kind(self, wanted)) {
            (None, _) => {
                let ty = shown(self, ty);
                return Err(tactics::err(format!("`?` takes the value out of an `Option` or a `Result`, and this is a `{ty}`")).at(self.ast[from].span))
            }
            (Some(true), Some(true)) => true,
            (Some(false), Some(false)) => false,
            (Some(true), Some(false)) => return Err(tactics::err("this is an `Option`, and the function returns a `Result`. Say which error it is, as in `o.ok_or(e)?`")),
            (Some(false), Some(true)) => return Err(tactics::err("this is a `Result`, and the function returns an `Option`. Leave out the error with a `match`")),
            (Some(x), None) => {
                let answer = shown(self, answer);
                let what = if x { "an `Option`" } else { "a `Result`" };
                return Err(tactics::err(format!("`?` can leave the function here, so it has to return {what}. It returns `{answer}`")))
            }
        };
        let ((_, from_args), (Global(id, ls), args)) = (self.a.head_args(found), self.a.head_args(wanted)) else { unreachable!() };
        let family = &self.module.families[&id];
        let make = family.named_constructor(if is_option { "None" } else { "Err" }).ok_or("expected Option or Result")?;
        let value_first = family.ctors[0].name == if is_option { "Some" } else { "Ok" };
        if !is_option && self.a.attempt(self.module, from_args[1], args[1], true).is_err() {
            let [has, wants] = [from_args[1], args[1]].map(|t| shown(self, t));
            return Err(tactics::err(format!("the error here is a `{has}`, and the function returns a `Result` with a `{wants}`. Change it with `.map_err(…)` before the `?`")))
        }
        let mut make = self.a.put(Global(make, ls))?;
        make = self.a.apply(make, &args)?;
        let slots = self.left_slots();
        let missing = if is_option { self.left_with(make, d)? } else {
            self.ctx.push((None, from_args[1]));
            let error = self.a.put(Var(0))?;
            let make = self.a.shift(make, 1)?;
            let answer = self.a.put(App(make, error))?;
            let x = self.left_with(answer, d)?;
            self.ctx.pop();
            self.a.put(Lam(from_args[1], x))?
        };
        let ran = self.ran.len();
        self.ctx.push((None, from_args[0]));
        let (value, value_ty) = (self.a.put(Var(0))?, self.a.shift(from_args[0], 1)?);
        self.ran.push((i, self.ctx.len(), (value, value_ty)));
        let inside = self.a.shift(goal, 1)?;
        let x = go(self, inside);
        self.ran.truncate(ran);
        self.ctx.pop();
        self.put_back(slots);
        let there = self.a.put(Lam(from_args[0], x?))?;
        let elim = self.state_elim(found, goal, d)?;
        self.a.apply(elim, &if value_first { [there, missing, v] } else { [missing, there, v] })
    }

    /// Run the calls that lend and each `e?` in these expressions, in order.
    /// Then go on, where each of them has its value.
    #[allow(clippy::type_complexity)]
    fn tried_first(&mut self, all: &[Index], goal: E, slots: &[usize], d: usize,
        go: &mut dyn FnMut(&mut Self, &mut Vec<usize>, E) -> Result<E>) -> Result<E>
    {
        let steps: Vec<_> = all.iter().flat_map(|&i| lend::sure_steps(self.ast, i)).collect();
        self.tried_from(all, &steps, vec![], goal, slots, d, go)
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn tried_from(&mut self, all: &[Index], steps: &[Index], mut lent: Vec<(Index, Index, SymId)>, goal: E, slots: &[usize], d: usize,
        go: &mut dyn FnMut(&mut Self, &mut Vec<usize>, E) -> Result<E>) -> Result<E>
    {
        self.a.tick(d)?;
        let (start, ran, before) = (self.lets.len(), self.ran.len(), self.left_slots());
        let mut slots = slots.to_vec();
        let mut found = None;
        for (n, &i) in steps.iter().enumerate() {
            let span = self.ast[i].span;
            if matches!(self.ast[i].kind, X::Try(_)) {
                let x = self.questioned(i, goal, d, &mut |el, goal| el.tried_from(all, &steps[n + 1..], lent.clone(), goal, &slots, d + 1, go));
                found = Some(x.map_err(|e| e.at(span))?);
                break
            }
            // Without another `e?` after it, the statement itself runs the call.
            if !slots.is_empty() && steps[n..].iter().any(|&i| matches!(self.ast[i].kind, X::Try(_))) {
                lent.extend(self.lend_one(i, &mut slots, d).map_err(|e| e.at(span))?);
            }
        }
        let x = match found {
            Some(x) => x,
            None => {
                for &i in all { self.read_before(i, &lent)?; }
                go(self, &mut slots, goal)?
            }
        };
        self.ran.truncate(ran);
        self.put_back(before);
        let x = self.closed_block(start, x, goal)?;
        self.lets.truncate(start);
        Ok(x)
    }

    /// How an expression ends that can leave. Nothing for parentheses.
    pub(super) fn leaving_end(&mut self, i: Index, goal: E, end: &Ending, d: usize) -> Result<Option<E>> {
        let ast = self.ast;
        if let Some(way) = jump(ast, i) { return self.jumps(way, None, d).map(Some) }
        let within = |slots: &[usize]| Ending { slots: slots.to_vec(), ..end.clone() };
        match &ast[i].kind {
            X::Group(_) => return Ok(None),
            X::Block(ss, tail) => self.sequence_of(ss, *tail, None, goal, end, d),
            X::Call(..) if let Some(block) = ast.names_first(i) => {
                let X::Block(ss, tail) = &ast[block].kind else { unreachable!() };
                if end.answers {
                    let ty = self.answer_type(goal, end, d)?;
                    self.types_below(i, ss, ty, d)?;
                }
                self.sequence_of(ss, *tail, None, goal, end, d)
            }
            &X::If { cond, capture, yes, no } => self.tried_first(&[cond], goal, &end.slots, d, &mut |el, slots, goal| el.lending(cond, slots, d, |el, slots| {
                let c = el.condition(cond, d)?;
                let end = within(slots);
                el.choose(&c, goal, [yes, no], capture, &mut |el, b, goal| el.ending(if b { yes } else { no }, goal, &end, d), d)
            })),
            X::Match(x, ..) => self.tried_first(&[*x], goal, &end.slots, d, &mut |el, slots, goal| el.lending(*x, slots, d, |el, slots| el.arms(i, goal, within(slots), d))),
            _ => self.tried_first(&[i], goal, &end.slots, d, &mut |el, slots, goal| {
                if !end.answers {
                    el.effect(i, slots, true, d)?;
                    return el.gathered(E::NAT, goal, &within(slots), d)
                }
                let ty = el.answer_type(goal, end, d)?;
                el.lending(i, slots, d, |el, slots| {
                    let value = el.check(i, ty, d)?;
                    el.gathered(value, goal, &within(slots), d)
                })
            }),
        }.map(Some)
    }

    // # Statements

    /// These statements, then the last expression, then the rest.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn sequence_of(&mut self, ss: &'a [s::StmtId], tail: Option<Index>, then: Option<&Rc<Rest<'a>>>, goal: E, end: &Ending, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let (start, guesses, before, defer_base) = (self.lets.len(), self.guessed.len(), self.left_slots(), self.defers.len());
        let mut slots = end.slots.clone();
        let within = |slots: &[usize]| Ending { slots: slots.to_vec(), ..end.clone() };
        let at = ss.iter().position(|&id| self.statement_leaves(id));
        let limit = at.unwrap_or(ss.len());
        let suffix_leaves = at.is_some() || tail.is_some_and(|i| self.can_leave(i));
        let hoist_at = if suffix_leaves {
            ss[..limit].iter().position(|&id| matches!(self.ast[id].kind, Stmt::Defer(inner) if should_hoist_defer(self.ast, inner)))
        } else {
            None
        };
        let ran = (|| -> Result<E> {
            if let Some(di) = hoist_at {
                self.statements(&ss[..di], &mut slots, None, d)?;
                let Stmt::Defer(mut inner) = self.ast[ss[di]].kind else { unreachable!() };
                if let Some((word, span)) = defer_exit(self.ast, inner) {
                    return Err(tactics::err(format!("`{word}` is not allowed inside `defer`")).at(span))
                }
                while let Stmt::Defer(next) = self.ast[inner].kind { inner = next; }
                if let Some(hoisted) = self.try_hoist_defer(inner, &ss[di + 1..], tail, then, goal, end, &slots, d)? {
                    return Ok(hoisted)
                }
                // Fallback when hoisting is not applicable (e.g. multi-target loop or unknown block result type).
                self.defers.push(inner);
                let rest_ss = &ss[di + 1..];
                let rest_at = rest_ss.iter().position(|&id| self.statement_leaves(id));
                let known = if rest_at.is_none() && then.is_none() && end.answers {
                    if let Some(i) = tail { Some((i, self.answer_type(goal, end, d)?)) } else { None }
                } else {
                    None
                };
                self.statements(&rest_ss[..rest_at.unwrap_or(rest_ss.len())], &mut slots, known, d)?;
                return match (rest_at, then, tail) {
                    (Some(j), ..) => {
                        let id = rest_ss[j];
                        let rest = Rest { stmt: id, expected: None, after: &rest_ss[j + 1..], tail, then: then.cloned(), lets: self.lets.len(), ctx: self.ctx.len(), slots: slots.len(), defers: self.defers.len() };
                        self.leaving_statement(id, rest, goal, &within(&slots), d).map_err(|e| e.at(self.ast[id].span))
                    }
                    (None, None, Some(i)) => self.ending(i, goal, &within(&slots), d),
                    (None, None, None) => {
                        if end.answers {
                            let (ty, unit) = (self.answer_type(goal, end, d)?, self.a.put(Unit(0))?);
                            self.a.attempt(self.module, unit, ty, true).map_err(|e| self.mismatch(e, ty, unit))?;
                        }
                        let unit = self.a.put(Triv(0))?;
                        self.gathered(unit, goal, &within(&slots), d)
                    }
                    (None, Some(rest), Some(i)) => self.value_to(i, rest, goal, &within(&slots), d),
                    (None, Some(rest), None) => {
                        let unit = (self.a.put(Triv(0))?, self.a.put(Unit(0))?);
                        self.go_on(rest, Some(unit), goal, &within(&slots), d)
                    }
                };
            }
            let known = if at.is_none() && then.is_none() && end.answers { if let Some(i) = tail { Some((i, self.answer_type(goal, end, d)?)) } else { None } } else { None };
            self.statements(&ss[..limit], &mut slots, known, d)?;
            match (at, then, tail) {
                (Some(j), ..) => {
                    let id = ss[j];
                    let rest = Rest { stmt: id, expected: None, after: &ss[j + 1..], tail, then: then.cloned(), lets: self.lets.len(), ctx: self.ctx.len(), slots: slots.len(), defers: self.defers.len() };
                    self.leaving_statement(id, rest, goal, &within(&slots), d).map_err(|e| e.at(self.ast[id].span))
                }
                (None, None, Some(i)) => self.ending(i, goal, &within(&slots), d),
                (None, None, None) => {
                    if end.answers {
                        let (ty, unit) = (self.answer_type(goal, end, d)?, self.a.put(Unit(0))?);
                        self.a.attempt(self.module, unit, ty, true).map_err(|e| self.mismatch(e, ty, unit))?;
                    }
                    let unit = self.a.put(Triv(0))?;
                    self.gathered(unit, goal, &within(&slots), d)
                }
                (None, Some(rest), Some(i)) => self.value_to(i, rest, goal, &within(&slots), d),
                (None, Some(rest), None) => {
                    let unit = (self.a.put(Triv(0))?, self.a.put(Unit(0))?);
                    self.go_on(rest, Some(unit), goal, &within(&slots), d)
                }
            }
        })();
        self.defers.truncate(defer_base);
        self.put_back(before);
        let x = ran.and_then(|x| self.closed_block(start, x, goal));
        self.lets.truncate(start);
        self.guessed.truncate(guesses);
        x
    }

    /// Run a single hoisted deferred statement `inner` once on `active`, exposing
    /// all currently visible `let mut` locals, and propagate slot updates to active targets.
    fn run_hoisted_defer(&mut self, inner: s::StmtId, slots: &mut [usize], d: usize) -> Result<()> {
        let orig = slots.to_vec();
        let mut active = slots.to_vec();
        for id in (0..self.lets.len()).rev() {
            if let Some(name) = self.lets[id].0
                && self.vars.contains(&name)
                && self.shown(id)
                && !active.contains(&id)
            {
                active.push(id);
            }
        }
        self.outside(|el| el.statements(&[inner], &mut active, None, d + 1))?;
        slots.copy_from_slice(&active[..orig.len()]);
        for (&old, &new) in orig.iter().zip(slots.iter()) {
            if old != new { self.now(old, new) }
        }
        Ok(())
    }

    /// Hoist a non-trivial `defer inner` across a leaving suffix `(after, tail)` so `inner`
    /// is elaborated and executed strictly once at a single join point.
    #[allow(clippy::too_many_arguments)]
    fn try_hoist_defer(
        &mut self,
        inner: s::StmtId,
        after: &'a [s::StmtId],
        tail: Option<Index>,
        then: Option<&Rc<Rest<'a>>>,
        goal: E,
        end: &Ending,
        slots: &[usize],
        d: usize,
    ) -> Result<Option<E>> {
        if self.targets.len() != 1 || self.targets[0].result.is_some() {
            return Ok(None);
        }
        let same_target = then.is_none()
            && end.stays.is_none()
            && self.targets[0].around.is_empty()
            && end.answers == self.targets[0].end.answers
            && end.count == self.targets[0].end.count
            && slots[..end.count] == self.targets[0].end.slots[..end.count];

        if same_target {
            let mut carried = self.assigned_stmts(after, tail, &slots[end.count..])?;
            carried.retain(|&s| self.shown(s));
            let mut join_slots = slots[..end.count].to_vec();
            join_slots.extend(carried.iter().copied());
            let join_count = join_slots.len();
            for &s in &slots[end.count..] {
                if !join_slots.contains(&s) {
                    join_slots.push(s);
                }
            }
            let join_goal = if join_count == 0 {
                if end.answers { self.answer_type(goal, end, d)? } else { self.a.put(Unit(0))? }
            } else {
                let state_ty = self.pack(&join_slots[..join_count])?.1;
                if end.answers {
                    let ans_ty = self.answer_type(goal, end, d)?;
                    let shifted = self.a.shift(state_ty, 1)?;
                    self.a.put(Sigma(ans_ty, shifted))?
                } else {
                    state_ty
                }
            };
            let inner_end = Ending {
                slots: join_slots.clone(),
                count: join_count,
                answers: end.answers,
                inside: true,
                stays: None,
                defer_base: self.defers.len(),
            };
            let saved_target = self.targets[0].clone();
            self.targets[0] = Target {
                end: inner_end.clone(),
                goal: (join_goal, self.ctx.len()),
                around: vec![],
                result: None,
                last: vec![],
            };
            let suffix_res = self.sequence_of(after, tail, None, join_goal, &inner_end, d + 1);
            self.targets[0] = saved_target;
            let suffix_val = suffix_res?;

            let (c_start, c_before) = (self.lets.len(), self.left_slots());
            self.ctx.push((None, join_goal));
            let body_res = (|| -> Result<E> {
                let mut now = (self.a.put(Var(0))?, self.a.shift(join_goal, 1)?);
                let ans = if end.answers {
                    if join_count == 0 {
                        now.0
                    } else {
                        let [a, rest] = self.first_and_rest(now.0, now.1)?;
                        now = rest;
                        a.0
                    }
                } else {
                    self.a.put(Triv(0))?
                };
                let mut post_slots = join_slots.clone();
                if join_count > 0 {
                    self.unpack(now, &join_slots[..join_count], &mut post_slots)?;
                }
                self.run_hoisted_defer(inner, &mut post_slots, d)?;
                let shifted_goal = self.a.shift(goal, 1)?;
                let post_end = Ending { slots: post_slots, ..end.clone() };
                self.gathered(ans, shifted_goal, &post_end, d)
            })();
            self.put_back(c_before);
            let shifted_goal = self.a.shift(goal, 1)?;
            let body = body_res.and_then(|y| self.closed_block(c_start, y, shifted_goal));
            self.lets.truncate(c_start);
            self.ctx.pop();
            let lam = self.a.put(Lam(join_goal, body?))?;
            return self.a.put(App(lam, suffix_val)).map(Some);
        }

        // Mode B: nested block or branch inside a function (`targets.len() == 1`).
        let (blk_answers, blk_ty) = match then {
            None => {
                let ty = if end.answers { self.answer_type(goal, end, d)? } else { self.a.put(Unit(0))? };
                (end.answers, ty)
            }
            Some(rest) => match self.ast[rest.stmt].kind {
                Stmt::Eval(_) => (false, self.a.put(Unit(0))?),
                _ => match rest.expected {
                    Some(exp) => (true, self.at(exp)?),
                    None => return Ok(None),
                },
            },
        };
        let t0 = self.targets[0].clone();
        let t0_goal = self.at(t0.goal)?;
        let fn_ans_ty = if t0.end.answers {
            self.answer_type(t0_goal, &t0.end, d)?
        } else {
            self.a.put(Unit(0))?
        };
        let mut carried = self.assigned_stmts(after, tail, slots)?;
        carried.retain(|&s| self.shown(s));
        let mut state_slots: Vec<usize> = Vec::new();
        for &s in slots[..end.count].iter().chain(&t0.end.slots[..t0.end.count]).chain(&carried) {
            if !state_slots.contains(&s) {
                state_slots.push(s);
            }
        }
        let mut all_slots = state_slots.clone();
        for &s in slots {
            if !all_slots.contains(&s) {
                all_slots.push(s);
            }
        }
        let [exit_ty, stay_ctor, leave_ctor] = self.leaving(blk_ty, fn_ans_ty, d)?;
        let (join_goal, state_ty_opt) = if state_slots.is_empty() {
            (exit_ty, None)
        } else {
            let state_ty = self.pack(&state_slots)?.1;
            let shifted = self.a.shift(state_ty, 1)?;
            (self.a.put(Sigma(exit_ty, shifted))?, Some(state_ty))
        };
        let depth = self.ctx.len();

        // Wrap early exit (`targets[0]`) into `join_goal`.
        let (early_raw_goal, wrap_early) = if let Some(state_ty) = state_ty_opt {
            if t0.end.answers {
                let shifted_s = self.a.shift(state_ty, 1)?;
                let raw = self.a.put(Sigma(fn_ans_ty, shifted_s))?;
                let p = self.a.put(Var(0))?;
                let fst = self.a.put(Fst(p))?;
                let snd = self.a.put(Snd(p))?;
                let lc = self.a.shift(leave_ctor, 1)?;
                let left = self.a.put(App(lc, fst))?;
                let jg = self.a.shift(join_goal, 1)?;
                let pair = self.a.put(Pair(jg, left, snd))?;
                (raw, self.a.put(Lam(raw, pair))?)
            } else {
                let s = self.a.put(Var(0))?;
                let lc = self.a.shift(leave_ctor, 1)?;
                let unit = self.a.put(Triv(0))?;
                let left = self.a.put(App(lc, unit))?;
                let jg = self.a.shift(join_goal, 1)?;
                let pair = self.a.put(Pair(jg, left, s))?;
                (state_ty, self.a.put(Lam(state_ty, pair))?)
            }
        } else if t0.end.answers {
            (fn_ans_ty, leave_ctor)
        } else {
            let lc = self.a.shift(leave_ctor, 1)?;
            let unit = self.a.put(Triv(0))?;
            let left = self.a.put(App(lc, unit))?;
            (fn_ans_ty, self.a.put(Lam(fn_ans_ty, left))?)
        };

        // Wrap normal exit into `join_goal`.
        let (normal_state_ty, wrap_normal) = if let Some(state_ty) = state_ty_opt {
            if blk_answers {
                let shifted_s = self.a.shift(state_ty, 1)?;
                let raw = self.a.put(Sigma(blk_ty, shifted_s))?;
                let p = self.a.put(Var(0))?;
                let fst = self.a.put(Fst(p))?;
                let snd = self.a.put(Snd(p))?;
                let sc = self.a.shift(stay_ctor, 1)?;
                let stayed = self.a.put(App(sc, fst))?;
                let jg = self.a.shift(join_goal, 1)?;
                let pair = self.a.put(Pair(jg, stayed, snd))?;
                (raw, self.a.put(Lam(raw, pair))?)
            } else {
                let s = self.a.put(Var(0))?;
                let sc = self.a.shift(stay_ctor, 1)?;
                let unit = self.a.put(Triv(0))?;
                let stayed = self.a.put(App(sc, unit))?;
                let jg = self.a.shift(join_goal, 1)?;
                let pair = self.a.put(Pair(jg, stayed, s))?;
                (state_ty, self.a.put(Lam(state_ty, pair))?)
            }
        } else if blk_answers {
            (blk_ty, stay_ctor)
        } else {
            let sc = self.a.shift(stay_ctor, 1)?;
            let unit = self.a.put(Triv(0))?;
            let stayed = self.a.put(App(sc, unit))?;
            (blk_ty, self.a.put(Lam(blk_ty, stayed))?)
        };

        let early_end = Ending {
            slots: all_slots.clone(),
            count: state_slots.len(),
            answers: t0.end.answers,
            inside: true,
            stays: None,
            defer_base: self.defers.len(),
        };
        let inner_end = Ending {
            slots: all_slots,
            count: state_slots.len(),
            answers: blk_answers,
            inside: true,
            stays: Some(Stays { make: (wrap_normal, depth), state: (normal_state_ty, depth), less: None, kept: None }),
            defer_base: self.defers.len(),
        };
        self.targets[0] = Target {
            end: early_end,
            goal: (early_raw_goal, depth),
            around: vec![(wrap_early, depth)],
            result: None,
            last: vec![],
        };
        let suffix_res = self.sequence_of(after, tail, None, join_goal, &inner_end, d + 1);
        self.targets[0] = t0;
        let suffix_val = suffix_res?;

        let (c_start, c_before) = (self.lets.len(), self.left_slots());
        self.ctx.push((None, join_goal));
        let body_res = (|| -> Result<E> {
            let now = (self.a.put(Var(0))?, self.a.shift(join_goal, 1)?);
            let exit_val = if state_slots.is_empty() {
                now.0
            } else {
                let [e, st] = self.first_and_rest(now.0, now.1)?;
                let mut post_state = state_slots.clone();
                self.unpack(st, &state_slots, &mut post_state)?;
                self.run_hoisted_defer(inner, &mut post_state, d)?;
                // Update `post_end_slots` below using `post_state`.
                // Store into local map via closure captured below:
                let mut post_end_slots = slots.to_vec();
                for s in &mut post_end_slots {
                    if let Some(k) = state_slots.iter().position(|&orig| orig == *s) {
                        *s = post_state[k];
                    }
                }
                return self.dispatch_hoisted_leaving(e.0, exit_ty, blk_ty, fn_ans_ty, blk_answers, then, goal, end, post_end_slots, d);
            };
            let mut post_end_slots = slots.to_vec();
            self.run_hoisted_defer(inner, &mut post_end_slots, d)?;
            self.dispatch_hoisted_leaving(exit_val, exit_ty, blk_ty, fn_ans_ty, blk_answers, then, goal, end, post_end_slots, d)
        })();
        self.put_back(c_before);
        let shifted_goal = self.a.shift(goal, 1)?;
        let body = body_res.and_then(|y| self.closed_block(c_start, y, shifted_goal));
        self.lets.truncate(c_start);
        self.ctx.pop();
        let lam = self.a.put(Lam(join_goal, body?))?;
        self.a.put(App(lam, suffix_val)).map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    fn dispatch_hoisted_leaving(
        &mut self,
        exit_val: E,
        exit_ty: E,
        blk_ty: E,
        fn_ans_ty: E,
        blk_answers: bool,
        then: Option<&Rc<Rest<'a>>>,
        goal: E,
        end: &Ending,
        post_end_slots: Vec<usize>,
        d: usize,
    ) -> Result<E> {
        let shifted_exit_ty = self.a.shift(exit_ty, 1)?;
        let shifted_blk_ty = self.a.shift(blk_ty, 1)?;
        let shifted_fn_ans_ty = self.a.shift(fn_ans_ty, 1)?;
        let shifted_goal = self.a.shift(goal, 1)?;

        // Stay(v) arm.
        let (s_start, s_before) = (self.lets.len(), self.left_slots());
        self.ctx.push((None, shifted_blk_ty));
        let stay_res = (|| -> Result<E> {
            let v = self.a.put(Var(0))?;
            let v_ty = self.a.shift(shifted_blk_ty, 1)?;
            let goal2 = self.a.shift(shifted_goal, 1)?;
            let post_end = Ending { slots: post_end_slots, ..end.clone() };
            match then {
                Some(rest) => self.go_on(rest, blk_answers.then_some((v, v_ty)), goal2, &post_end, d + 1),
                None => self.gathered(v, goal2, &post_end, d),
            }
        })();
        self.put_back(s_before);
        let goal2 = self.a.shift(shifted_goal, 1)?;
        let stay_body = stay_res.and_then(|y| self.closed_block(s_start, y, goal2));
        self.lets.truncate(s_start);
        self.ctx.pop();
        let stayed = self.a.put(Lam(shifted_blk_ty, stay_body?))?;

        // Leave(ans) arm.
        let (l_start, l_before) = (self.lets.len(), self.left_slots());
        self.ctx.push((None, shifted_fn_ans_ty));
        let leave_res = (|| -> Result<E> {
            let ans = self.a.put(Var(0))?;
            self.left_with(ans, d)
        })();
        self.put_back(l_before);
        let leave_body = leave_res.and_then(|y| self.closed_block(l_start, y, goal2));
        self.lets.truncate(l_start);
        self.ctx.pop();
        let left = self.a.put(Lam(shifted_fn_ans_ty, leave_body?))?;

        let elim = self.state_elim(shifted_exit_ty, shifted_goal, d)?;
        self.a.apply(elim, &[stayed, left, exit_val])
    }

    fn leaving_statement(&mut self, id: s::StmtId, mut rest: Rest<'a>, goal: E, end: &Ending, d: usize) -> Result<E> {
        let nothing_after = |el: &Self, way: Way| if let Some(at) = rest.after.first().map(|&id| el.ast[id].span).or(rest.tail.map(|i| el.ast[i].span)) {
            Err(tactics::err(format!("nothing after `{}` runs", way.word())).at(at))
        } else { Ok(()) };
        let all = match self.ast[id].kind {
            Stmt::Return(value) => {
                nothing_after(self, Way::Return)?;
                return self.jumps(Way::Return, value, d)
            }
            Stmt::Eval(i) => {
                if let Some(way) = jump(self.ast, i) { nothing_after(self, way)?; return self.jumps(way, None, d) }
                if self.branches_leave(i) { return self.value_to(i, &Rc::new(rest), goal, end, d) }
                vec![i]
            }
            Stmt::Bind { ty, value, .. } => {
                if self.branches_leave(value) {
                    let guessed = if ty.is_none() { self.guessed_type(id, d)? } else { None };
                    let ty = if let Some(i) = ty { Some(self.ty(i, d)?.0) } else { guessed };
                    rest.expected = ty.map(|t| (t, self.ctx.len()));
                    return self.value_to(value, &Rc::new(rest), goal, end, d)
                }
                vec![value]
            }
            Stmt::Assign(lhs, rhs) => {
                if self.branches_leave(rhs) {
                    let place = self.place(lhs, &end.slots, d, true)?;
                    let ty = self.place_type(&place, &end.slots, d)?;
                    rest.expected = Some((ty, self.ctx.len()));
                    return self.value_to(rhs, &Rc::new(rest), goal, end, d)
                }
                vec![lhs, rhs]
            }
            Stmt::While(cond, body) => {
                if self.can_leave(cond) { return Err(tactics::err("the condition of a loop can't leave the function. Test it in the body").at(self.ast[cond].span)) }
                return self.leaving_loop(id, body, None, rest, goal, end, d)
            }
            Stmt::For { iter, capture, body } => {
                let rest = Rc::new(rest);
                return self.tried_first(&[iter], goal, &end.slots, d, &mut |el, slots, goal| {
                    let end = Ending { slots: slots.clone(), ..end.clone() };
                    if el.loop_returns(body) { el.leaving_loop(id, body, Some(capture.kind), rest.again(), goal, &end, d) }
                    else { el.plain(id, &rest, goal, &end, d) }
                })
            }
            Stmt::Defer(_) => unreachable!(),
        };
        self.tried_first(&all, goal, &end.slots, d, &mut |el, slots, goal| el.plain(id, &rest, goal, &Ending { slots: slots.clone(), ..end.clone() }, d))
    }

    /// A statement whose `e?` all have their values, and the rest.
    fn plain(&mut self, id: s::StmtId, rest: &Rest<'a>, goal: E, end: &Ending, d: usize) -> Result<E> {
        let (start, before) = (self.lets.len(), self.left_slots());
        let mut slots = end.slots.clone();
        self.statements(&[id], &mut slots, None, d)?;
        let x = self.sequence_of(rest.after, rest.tail, rest.then.as_ref(), goal, &Ending { slots, ..end.clone() }, d + 1)?;
        self.put_back(before);
        let x = self.closed_block(start, x, goal)?;
        self.lets.truncate(start);
        Ok(x)
    }

    /// Whether a branch of this can leave, and not only the value before it.
    fn branches_leave(&self, i: Index) -> bool {
        match &self.ast[i].kind {
            &X::Group(x) => self.branches_leave(x),
            &X::If { yes, no, .. } => self.can_leave(yes) || self.can_leave(no),
            X::Match(_, _, _, arms) => arms.iter().any(|a| self.can_leave(a.kind.body)),
            X::Block(..) => self.can_leave(i),
            X::Call(..) => self.ast.names_first(i).is_some() && self.can_leave(i),
            _ => false,
        }
    }

    /// An expression whose value a statement takes, and the rest.
    pub(super) fn value_to(&mut self, i: Index, rest: &Rc<Rest<'a>>, goal: E, end: &Ending, d: usize) -> Result<E> {
        self.value_inner(i, rest, goal, end, d + 1).map_err(|e| e.at(self.ast[i].span))
    }

    fn value_inner(&mut self, i: Index, rest: &Rc<Rest<'a>>, goal: E, end: &Ending, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let ast = self.ast;
        if let Some(way) = jump(ast, i) { return self.jumps(way, None, d) }
        let within = |slots: &[usize]| Ending { slots: slots.to_vec(), ..end.clone() };
        match &ast[i].kind {
            &X::Group(x) => return self.value_to(x, rest, goal, end, d),
            X::Block(ss, tail) if self.can_leave(i) || !ss.is_empty() => return self.sequence_of(ss, *tail, Some(rest), goal, end, d),
            X::Call(..) if let Some(block) = ast.names_first(i) && self.can_leave(i) => {
                let X::Block(ss, tail) = &ast[block].kind else { unreachable!() };
                if let Some(ty) = rest.expected {
                    let ty = self.at(ty)?;
                    self.types_below(i, ss, ty, d)?;
                }
                return self.sequence_of(ss, *tail, Some(rest), goal, end, d)
            }
            &X::If { cond, capture, yes, no } if self.branches_leave(i) => return self.tried_first(&[cond], goal, &end.slots, d, &mut |el, slots, goal| {
                if goes_on(ast, yes) && goes_on(ast, no) { return el.joined_to(i, rest, goal, &within(slots), d) }
                el.lending(cond, slots, d, |el, slots| {
                    let c = el.condition(cond, d)?;
                    let end = within(slots);
                    // The name for what the test says is for what comes after as well.
                    let wants = el.rest_wants_facts(rest);
                    el.choose_with(&c, goal, [yes, no], wants, capture, &mut |el, b, goal| {
                        let mut rest = rest.again();
                        rest.ctx = el.ctx.len();
                        el.value_to(if b { yes } else { no }, &Rc::new(rest), goal, &end, d)
                    }, d)
                })
            }),
            X::Match(x, _, _, arms) if self.branches_leave(i) => return self.tried_first(&[*x], goal, &end.slots, d, &mut |el, slots, goal| {
                if arms.iter().filter(|a| goes_on(ast, a.kind.body)).count() > 1 { return el.joined_to(i, rest, goal, &within(slots), d) }
                el.lending(*x, slots, d, |el, slots| el.arms_to(i, goal, Ended { end: within(slots), rest: Some(rest.clone()) }, d))
            }),
            _ => {}
        }
        self.tried_first(&[i], goal, &end.slots, d, &mut |el, slots, goal| {
            let (start, before) = (el.lets.len(), el.left_slots());
            let expected = rest.expected.map(|t| el.at(t)).transpose()?;
            let value = if matches!(ast[rest.stmt].kind, Stmt::Eval(_)) { el.effect(i, slots, true, d)?; None } else { Some(el.right_side(i, expected, slots, d)?) };
            let x = el.go_on(rest, value, goal, &within(slots), d)?;
            el.put_back(before);
            let x = el.closed_block(start, x, goal)?;
            el.lets.truncate(start);
            Ok(x)
        })
    }

    /// Give the statement its value, and elaborate what comes after it. The
    /// names of the branch that gave the value are gone there.
    pub(super) fn go_on(&mut self, rest: &Rest<'a>, value: Option<(E, E)>, goal: E, end: &Ending, d: usize) -> Result<E> {
        let (start, guesses, before) = (self.lets.len(), self.guessed.len(), self.left_slots());
        let mut slots = end.slots.clone();
        let saved_defers = if self.defers.len() > rest.defers {
            if let Some((v, t)) = value && !matches!(self.a.get(v), Triv(_)) {
                self.lets.push((None, self.ctx.len(), v, t));
            }
            if let Err(e) = self.run_defers(rest.defers, &mut slots, d) {
                self.put_back(before);
                self.lets.truncate(start);
                return Err(e)
            }
            Some(self.defers.split_off(rest.defers))
        } else { None };
        slots.truncate(rest.slots);
        let (mut lets, mut locals) = (vec![], vec![]);
        for id in rest.lets..self.lets.len() {
            if !slots.contains(&id) && let Some(name) = self.lets[id].0.take() { lets.push((id, name)) }
        }
        for level in rest.ctx..self.ctx.len() {
            // A match can put a variable from before it here.
            if self.moved.iter().any(|m| m.1 == level) { continue }
            if let Some(name) = self.ctx[level].0.take() { locals.push((level, name)) }
        }
        let x = (|| -> Result<E> {
            match self.ast[rest.stmt].kind {
                Stmt::Bind { value: from, .. } => {
                    let (v, t) = value.ok_or("expected a value")?;
                    let (v, t) = (self.a.zonk(v)?, self.a.zonk(t)?);
                    self.bound(rest.stmt, (v, t), rest.expected.is_some(), from, &mut slots);
                }
                Stmt::Assign(lhs, _) => {
                    let place = self.place(lhs, &slots, d, true)?;
                    self.give(&place, value.ok_or("expected a value")?.0, &mut slots, d)?;
                }
                _ => {}
            }
            self.sequence_of(rest.after, rest.tail, rest.then.as_ref(), goal, &Ending { slots, ..end.clone() }, d + 1)
        })();
        if let Some(defers) = saved_defers { self.defers.extend(defers); }
        self.put_back(before);
        let result = x.and_then(|x| self.closed_block(start, x, goal));
        for (id, name) in lets { self.lets[id].0 = Some(name) }
        for (level, name) in locals { self.ctx[level].0 = Some(name) }
        self.lets.truncate(start);
        self.guessed.truncate(guesses);
        result
    }

    fn stmt_wants_facts(&self, mut id: s::StmtId) -> bool {
        while let Stmt::Defer(inner) = self.ast[id].kind { id = inner; }
        match self.ast[id].kind {
            Stmt::Bind { value, .. } => self.wants_facts(value),
            Stmt::Assign(a, b) => self.wants_facts(a) || self.wants_facts(b),
            Stmt::Eval(x) => self.wants_facts(x),
            Stmt::Return(x) => x.is_some_and(|x| self.wants_facts(x)),
            Stmt::While(..) => true,
            Stmt::For { iter, body, .. } => self.wants_facts(iter) || self.wants_facts(body),
            Stmt::Defer(_) => unreachable!(),
        }
    }

    fn rest_wants_facts(&self, rest: &Rest<'a>) -> bool {
        rest.after.iter().any(|&id| self.stmt_wants_facts(id))
            || rest.tail.is_some_and(|i| self.wants_facts(i))
            || rest.then.as_ref().is_some_and(|r| self.rest_wants_facts(r))
    }

    // # Several ways to go on

    /// `Leaving<S, G>`, and its constructors.
    fn leaving(&mut self, state: E, result: E, d: usize) -> Result<[E; 3]> {
        let mut given = [(state, state), (result, result)];
        for (t, sort) in &mut given {
            let level = self.carrier_level(*t, d)?;
            *sort = self.a.put(Sort(level))?;
        }
        let ty = self.library_call(LOOP, "Leaving", &given, true)?.0;
        Ok([ty, self.library_call(LOOP, "Stay", &given, true)?.0, self.library_call(LOOP, "Leave", &given, true)?.0])
    }

    /// Several branches go on, so they give the variables that they changed,
    /// and the value if the statement takes one.
    fn joined_to(&mut self, i: Index, rest: &Rc<Rest<'a>>, goal: E, end: &Ending, d: usize) -> Result<E> {
        let mut inner = self.assigned(vec![i], &end.slots)?;
        inner.retain(|&id| self.shown(id));
        let mut state = self.pack(&inner)?.1;
        let answers = !matches!(self.ast[rest.stmt].kind, Stmt::Eval(_));
        if answers {
            let Some(ty) = rest.expected else {
                return Err(tactics::err("this gives a value in more than one branch, and another branch leaves. Write the type of the value, as in `let r: T := …`"))
            };
            let ty = self.at(ty)?;
            state = self.a.shift(state, 1)?;
            state = self.a.put(Sigma(ty, state))?;
        }
        let [whole, stay, leave] = self.leaving(state, goal, d)?;
        let depth = self.ctx.len();
        let before = self.left_slots();
        for t in &mut self.targets { t.around.push((leave, depth)) }
        let stays = Stays { make: (stay, depth), state: (state, depth), less: None, kept: None };
        let x = self.ending(i, whole, &Ending { slots: inner.clone(), count: inner.len(), answers, inside: true, stays: Some(stays), defer_base: self.defers.len() }, d);
        for t in &mut self.targets { t.around.pop(); }
        self.put_back(before);
        self.if_stayed(x?, [whole, state, goal], &inner, answers, rest, end, d)
    }

    /// Match on a `Leaving`: the result of the function, or go on.
    #[allow(clippy::too_many_arguments)]
    fn if_stayed(&mut self, x: E, [ty, state, goal]: [E; 3], inner: &[usize], answers: bool, rest: &Rest<'a>, end: &Ending, d: usize) -> Result<E> {
        let left = self.a.put(Var(0))?;
        let left = self.a.put(Lam(goal, left))?;
        let (start, before) = (self.lets.len(), self.left_slots());
        self.ctx.push((None, state));
        let mut slots = end.slots.clone();
        let (mut now, mut value) = ((self.a.put(Var(0))?, self.a.shift(state, 1)?), None);
        if answers {
            let [v, joined] = self.first_and_rest(now.0, now.1)?;
            value = Some((v.0, self.at(rest.expected.unwrap())?));
            now = joined;
        }
        self.unpack(now, inner, &mut slots)?;
        let inside = self.a.shift(goal, 1)?;
        let y = self.go_on(rest, value, inside, &Ending { slots, ..end.clone() }, d + 1)?;
        let y = self.closed_block(start, y, inside)?;
        self.lets.truncate(start);
        self.ctx.pop();
        self.put_back(before);
        let stayed = self.a.put(Lam(state, y))?;
        let elim = self.state_elim(ty, goal, d)?;
        self.a.apply(elim, &[stayed, left, x])
    }

    // # Loops

    /// A loop whose body can leave the function, and the rest.
    #[allow(clippy::too_many_arguments)]
    fn leaving_loop(&mut self, id: s::StmtId, body: Index, hidden: Option<SymId>, rest: Rest<'a>, goal: E, end: &Ending, d: usize) -> Result<E> {
        let mut slots = end.slots.clone();
        let (start, before) = (self.lets.len(), self.left_slots());
        let mut head = None;
        if let Stmt::For { iter, capture, .. } = self.ast[id].kind {
            if let Some(from) = self.marked(iter) {
                let (inner, head) = self.until(from, capture.kind, body, &slots, d)?;
                return self.loop_and_rest(id, head, body, inner, slots, (start, before), rest, goal, end, d)
            }
            self.lending(iter, &mut slots, d, |el, _| { head = Some(el.counted(iter, capture.kind, d + 1)?); Ok(()) })?;
        } else if let Stmt::While(cond, _) = self.ast[id].kind {
            self.unchanging(cond, &slots)?;
            head = Some(loops::Head::While(cond, decreases::loop_measure(self.ast, id)));
        }
        let mut inner = self.assigned(vec![body], &slots)?;
        inner.retain(|&id| self.shown(id) && self.lets[id].0 != hidden);
        self.loop_and_rest(id, head.unwrap(), body, inner, slots, (start, before), rest, goal, end, d)
    }

    /// With the variables that change in the loop.
    #[allow(clippy::too_many_arguments)]
    fn loop_and_rest(&mut self, id: s::StmtId, head: loops::Head, body: Index, inner: Vec<usize>, slots: Vec<usize>, (start, before): (usize, Vec<Vec<usize>>),
        rest: Rest<'a>, goal: E, end: &Ending, d: usize) -> Result<E>
    {
        let span = self.ast[id].span;
        let state = self.pack_named(&inner)?.1;
        let [ty, stay, leave] = self.leaving(state, goal, d)?;
        let x = self.library_loop(id, head, body, &inner, Some([ty, stay, leave]), d + 1).map_err(|e| e.at(span))?;
        let y = self.if_stayed(x, [ty, state, goal], &inner, false, &rest, &Ending { slots, ..end.clone() }, d)?;
        self.put_back(before);
        let y = self.closed_block(start, y, goal)?;
        self.lets.truncate(start);
        Ok(y)
    }

    /// The body of a loop that can end early. `result` is the type of the loop,
    /// and `make` gives it for a state of `all`. The `input` of them go on to
    /// the next round, as a `state`. If the body can leave the function,
    /// `leave` makes that a result. The body then has the type that comes back.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn leaving_round(&mut self, body: Index, (outer, every, input): (&[usize], &[usize], &[usize]), [state, result, make, all]: [E; 4], leave: Option<E>, (less, kept): (Option<Less>, Option<Rc<kept::Keeping>>), d: usize) -> Result<[E; 2]> {
        let depth = self.ctx.len();
        let X::Block(ss, tail) = &self.ast[body].kind else { return Err("expected a block".into()) };
        let next = match &less { Some(less) => self.at((less.ty, less.depth))?, None => state };
        let [whole, stay, over] = self.leaving(next, result, d)?;
        let (before, defer_base) = (self.targets.clone(), self.defers.len());
        for (&old, &new) in outer.iter().zip(every) { self.now(old, new) }
        for t in &mut self.targets {
            t.around.extend(leave.map(|f| (f, depth)));
            t.around.push((over, depth));
        }
        let mut slots = input.to_vec();
        slots.extend(every.iter().filter(|i| !input.contains(i)));
        let last = every.iter().map(|i| slots.iter().position(|j| i == j).unwrap()).collect();
        let end = Ending { slots, count: input.len(), answers: false, inside: true,
            stays: Some(Stays { make: (stay, depth), state: (state, depth), less, kept }), defer_base };
        // `break` gives the result for the state as it is.
        let ends = self.a.shift(make, 1)?;
        let v = self.a.put(Var(0))?;
        let ends = self.a.put(App(ends, v))?;
        let over = self.a.shift(over, 1)?;
        let ends = self.a.put(App(over, ends))?;
        let ends = self.a.put(Lam(all, ends))?;
        self.targets.push(Target { end: end.clone(), goal: (whole, depth), around: vec![], result: Some((ends, depth)), last });
        let x = self.sequence_of(ss, *tail, None, whole, &end, d);
        self.defers.truncate(defer_base);
        self.targets = before;
        let x = x?;
        self.resolve()?;
        Ok([self.a.zonk(x)?, whole])
    }

    /// The result of a round that ended early, or what `goes` makes of the
    /// state that goes on.
    pub(super) fn then_leaving(&mut self, (round, ty): (E, E), state: E, result: E, goes: E, d: usize) -> Result<E> {
        let mut given = [(state, state), (result, result)];
        for (t, sort) in &mut given {
            let level = self.carrier_level(*t, d)?;
            *sort = self.a.put(Sort(level))?;
        }
        let inside = self.a.shift(result, 1)?;
        let goes_ty = self.a.put(Pi(state, inside))?;
        Ok(self.library_call(LOOP, "Leaving::then", &[given[0], given[1], (round, ty), (goes, goes_ty)], true)?.0)
    }

    /// The state that goes on, as the statement expects it.
    pub(super) fn stayed(&mut self, stays: &Stays, slots: &[usize], state: E, d: usize) -> Result<E> {
        let mut x = state;
        if let Some(k) = &stays.kept {
            self.resolve()?;
            x = self.next_kept(k, slots, x, d)?.0;
        }
        if let Some(less) = &stays.less {
            let lt = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[3];
            let lt = self.a.put(Global(lt, 0))?;
            let (mut new, old) = (self.at((less.measure.0, less.depth))?, self.at((less.measure.1, less.depth))?);
            for &slot in slots {
                let value = self.read_slot(slot)?.0;
                let Lam(_, body) = self.a.get(new) else { unreachable!() };
                new = self.a.sub(body, value)?;
            }
            if stays.kept.is_some() { new = self.without_proof(new)?; }
            let goal = self.a.apply(lt, &[new, old])?;
            self.resolve()?;
            let proof = self.decrease(goal, d).map_err(|mut e| {
                if e.is_resource_error() || e.wants_more() { return e }
                e.message = loops::not_decreasing(&e.message, less.written);
                e.at(less.span)
            })?;
            let bar = self.a.put(MkSquash(goal, proof))?;
            let make = self.at((less.make, less.depth))?;
            x = self.a.apply(make, &[x, bar])?;
        }
        let make = self.at(stays.make)?;
        self.a.put(App(make, x))
    }

    /// The type and the state of what stays.
    pub(super) fn staying(&mut self, stays: &Stays) -> Result<E> { self.at(stays.state) }

    /// What to say about `e?`, `return`, `break` or `continue` where it can't stand.
    #[cold]
    pub(super) fn cannot_leave(&self, word: &str) -> Box<Error> {
        tactics::err(if word == "break" || word == "continue" { format!("`{word}` is for a loop, and there is none around it") }
        else if self.targets.is_empty() { format!("`{word}` leaves a function, and here is none that says what it returns") }
        else { format!("`{word}` can't stand here, since this may run later or not at all. Name the value first, as in `let x := …;`, or begin with the call, as in `apply Some;`") })
    }
}

impl<'a> Rest<'a> {
    fn again(&self) -> Self { Self { then: self.then.clone(), ..*self } }
}
