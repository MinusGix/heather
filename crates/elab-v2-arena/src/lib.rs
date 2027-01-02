#![forbid(unsafe_code)]
//! Declaration-local, elaboration experiment.
mod blame;
mod block;
mod leave;
mod condition;
mod lift;
mod loops;
mod kept;
mod lend;
pub use lend::Lends;
mod resource;
pub use resource::{ResourceParamMode, ResourceReturnMode, ResourceSig};
mod resource_check;
mod bridge;
pub mod derive_wire;
mod derive_show;
mod format;
mod decreases;
mod tactics;
mod plainer;
mod scope;
mod given;
pub use given::ReachableCall;
mod goals;
mod print;
mod read_back;
mod hooks;
pub mod tac_host;
pub use read_back::ReadBack;
pub use hooks::TacticProducer;
pub use defaults::default_tactic;
mod omega;
mod defaults;
mod bounds;
mod methods;
mod pointwise;
mod surface;
mod text;
mod primitive;
mod ask;
mod calls;
mod brackets;
pub use brackets::{Called, LENIENT, RECEIVERS, Warning, Wrong, strict};
mod bars;
mod cast;
mod conversion;
mod instance;
mod recursion;
pub mod registry;
pub mod sha;
mod linked;
mod declared;
mod guess;
mod operators;
mod notation;
mod sets;
mod two_types;
mod registrations;
mod hydration;
mod info;
mod stop;
pub use stop::Stop;
pub use hydration::{
    BlockForm, CachedCalling, CachedHeadKeys, CachedParentKeys, Form, Imports, Learned, LeftOut,
    MEMBER, Slots,
};
pub use info::{
    GoalAt, InfoItem, InfoKind, TypeAt, global_at, goal_at, local_def_at, local_occurrences,
    member_at, member_info_at, type_at,
};
pub use linked::OPERATOR_PRELUDE;
pub use registry::{RegistryDelta, RegistryReads};
mod levels;
mod missing;
mod names;
mod named;
pub use names::Access;
use heather_trace as trace;
use heather_k1::hash::HashMap;
use names::Names;
mod nominal;
mod values;
mod arms;
pub use nominal::parents;
mod side;
mod solve;
use heather_k1 as k;
use heather_syntax_v2::{
    self as s, Binary, Expr as X, ExprId as Index, Item, Mode, Pattern, SymId,
};
use instance::Trie;
use k1_arena::check::{CoIndDecl, Decl, IndBlock};
use nominal::{Family, Rest, Telescope};
use solve::{Arena, ExprId as E, Node::*};
use std::{borrow::Cow};

pub use s::Span;

mod error;
mod module;
mod retry;
pub use error::{Checked, CheckedTerm, Error};
pub use module::Module;
use error::*;

#[derive(Clone)]
struct InferredType {
    term: E,
    level: u32,
    ctx: std::rc::Rc<Vec<(Option<SymId>, E)>>,
}

// Absolute context positions. Use the resolved scrutinee even when
// parentheses or a pattern binder hide the original parameter name.
#[derive(Clone)]
struct Child {
    parameter: usize,
    field: usize,
    ih: usize,
    varied: u64,
    // How many arguments the field takes before it is a smaller value.
    arity: usize,
    // For a function that collects the results at all parts: where in the
    // hypothesis those for this field are, `true` for a second component.
    below: Option<Vec<bool>>,
}

/// An argument that waits for its type. The hole stands for it meanwhile.
#[derive(Clone)]
struct Late {
    source: Index,
    ty: E,
    hole: E,
    depth: usize,
    /// See [scope::Unfilled::proof].
    proof: bool,
    // Why the first try failed, and how much of the type was unknown then.
    failed: Option<(Box<Error>, usize)>,
}

struct Elab<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    function: Option<(&'a s::Header, Index)>,
    /// The parameter for whose constructors the body is elaborated.
    cases: Option<recursion::Cases>,
    /// The parts of a pattern `(errors: e, out: o)`, in the order of the type.
    ordered: HashMap<s::PatId, std::rc::Rc<[s::PatId]>>,
    /// The declaration that is being made: its name, and what it is once its type is known.
    naming: Option<(SymId, &'static str)>,
    // Whether it calls itself on parts of parts.
    deep: bool,
    recursive_defaults: &'b [(usize, defaults::Given)],
    recursive_parent: Option<u32>,
    late: Vec<Late>,
    /// Whether the goal around this place still has to say what is unknown in it.
    waiting: bool,
    /// Whether what fails here is tried again once more is known.
    again: bool,
    /// While [Self::look_for_receiver] reads an argument once more.
    looking: bool,
    /// The sides of proofs by `Refl()` in such a place, with the types of the
    /// context, to be matched when nothing else fills them.
    guesses: Vec<ask::Sides>,
    /// Holes that nothing filled so far. A later argument of a call around
    /// them still can.
    unfilled: Vec<scope::Unfilled>,
    /// Whether what is checked here is only there to prove something, so that
    /// nothing can depend on which proof it is.
    proving: bool,
    /// Whether `_` may stay open, for a tactic that takes it as a variable.
    open_holes: bool,
    /// Nothing else will say what is still unknown, so a tuple is a `Pair`.
    guessing: bool,
    /// The type expected of the call that is elaborated next, if that comes
    /// before its arguments, and whether that holds for any kind of call.
    aim: Option<(E, bool)>,
    /// The call that is read again from its goal. See [Self::led_by_goal].
    led: Option<Index>,
    /// Call whose final `fits_goal` comparison may stop early to try `led_by_goal`.
    cap_fit: Option<Index>,
    /// A fit or one of its open arguments ran out of its trial fuel.
    fit_starved: bool,
    children: &'b mut Vec<Child>,
    // The matches around this place, one entry for each constructor.
    splits: Vec<nominal::Split>,
    a: &'b mut Arena,
    lets: Vec<(Option<SymId>, usize, E, E)>,
    /// While a tactic runs, the proofs in bars that it sees.
    first: Option<bars::First>,
    pending: Vec<instance::Goal>,
    inferred: Vec<InferredType>,
    locals: Vec<usize>,
    // Context positions of what the conditions around this place said.
    facts: Vec<usize>,
    // The function being defined, if by a measure. Its callback is a fact too.
    measured: Option<decreases::Measured<'a>>,
    // The loops found so far, inner ones before those around them.
    loops: Vec<loops::Found>,
    // The conditions chosen by and the facts supplied on leaving each arm.
    choices: Vec<condition::Choice>,
    // What this function itself lends, by its name.
    own: Option<(SymId, Lends)>,
    // The calls of this statement that lent something, with the depth of the
    // context and their answers.
    ran: Vec<(Index, usize, (E, E))>,
    // The `&mut` arguments and the head of the call that is running.
    open: Vec<Index>,
    // How the arms of the matches around this place end.
    ends: Vec<(Index, std::rc::Rc<leave::Ended<'a>>)>,
    // What this place can leave: the function, and the loops in it that can
    // end early. Nothing in a function without `return` or `?`.
    targets: Vec<leave::Target>,
    // Deferred statements in the active blocks, innermost last.
    defers: Vec<s::StmtId>,
    // Where a match put a variable that it generalized, by context position.
    moved: Vec<(usize, usize)>,
    // The names of the equations in `match h: x { … }` around this place.
    equations: Vec<SymId>,
    // Where the context has the equations of the arms around this place, and
    // which come from a `match` that doesn't name them.
    arms: Vec<(usize, bool)>,
    // The names declared with `mut`.
    vars: Vec<SymId>,
    // The operators that the class being declared gives a meaning to, with the
    // context positions of their fields. Its later fields can use them.
    symbols: Vec<(String, usize)>,
    /// The parameters written `op as ⋄`, or with an operator, by context position.
    signs: Vec<(&'static str, usize)>,
    // What decides the types of names bound to numbers.
    guessed: Vec<guess::Guess>,
    /// The types of what stands below an `apply`, with the depth of their context.
    below: Vec<(s::StmtId, (E, usize))>,
    /// The next term to check is an argument, and what it leaves open can wait
    /// for the arguments after it.
    leaves: bool,
    /// Holes that were passed, to say more about them at the end.
    passed: Vec<tactics::Passed>,
    /// Where the context has the argument of an operator on functions.
    points: Vec<usize>,
    /// Operands that are no functions, found out for the operator around them.
    values: heather_k1::hash::HashSet<Index>,
    /// Where the context has the variables of a loop as a round starts.
    starts: Vec<(usize, SymId)>,
    /// Where it has the proofs of what the loops around this place keep, and
    /// what those before it kept.
    kept_at: Vec<kept::Known>,
    after: Vec<kept::After>,
    /// Post-loop negated condition facts (`¬cond(end)`) recorded after non-breaking `while` loops.
    while_facts: Vec<(Vec<E>, E, E)>,
    /// Where the context has a variable in place of what such a loop gave.
    results: Vec<usize>,
    /// A guess is tried, and nobody reads why it fails.
    guessing_kept: bool,
    /// There are many more guesses, so `omega` has one try for each.
    one_try: bool,
    /// An entry in scope that the tactics don't see then.
    unread: Option<usize>,
    /// What `omega` read there last.
    read_before: std::cell::RefCell<tactics::facts::ReadCache>,
    notes: Vec<info::RawNote>,
    /// Binder source spans keyed by `ctx` depth (populated only when `record_info`).
    ctx_spans: Vec<(usize, SymId, s::Span)>,
    /// Binder source spans keyed by `lets` index (populated only when `record_info`).
    let_spans: Vec<(usize, SymId, s::Span)>,
    /// Facts collected for check-time linear resource verification (allocated only when needed).
    resource_facts: Option<resource_check::ResourceFacts>,
    block_end: u32,
    ctx: &'b mut Vec<(Option<SymId>, E)>,
}
impl<'a, 'b> Elab<'a, 'b> {
    /// At the start of a declaration, with nothing found yet.
    fn new(ast: &'a s::Ast<'a>, module: &'b Module, a: &'b mut Arena, ctx: &'b mut Vec<(Option<SymId>, E)>, children: &'b mut Vec<Child>) -> Self {
        Self {
            ast, module, a, ctx, children,
            splits: vec![],
            symbols: vec![],
            signs: vec![],
            notes: vec![],
            ctx_spans: vec![],
            let_spans: vec![],
            resource_facts: None,
            block_end: 0,
            function: None,
            cases: None,
            ordered: HashMap::default(),
            naming: None,
            deep: false,
            recursive_defaults: &[],
            recursive_parent: None,
            late: vec![],
            waiting: false,
            again: false,
            looking: false,
            guesses: vec![],
            unfilled: vec![],
            proving: false,
            open_holes: false,
            guessing: false,
            aim: None,
            led: None,
            cap_fit: None,
            fit_starved: false,
            lets: vec![],
            first: None,
            pending: vec![],
            inferred: vec![],
            locals: vec![],
            facts: vec![],
            measured: None,
            loops: vec![],
            choices: vec![],
            own: None,
            ran: vec![],
            open: vec![],
            ends: vec![],
            targets: vec![],
            defers: vec![],
            moved: vec![],
            equations: vec![],
            arms: vec![],
            vars: vec![],
            guessed: vec![],
            below: vec![],
            leaves: false,
            passed: vec![],
            starts: vec![],
            kept_at: vec![],
            after: vec![],
            while_facts: vec![],
            results: vec![],
            guessing_kept: false,
            one_try: false,
            unread: None,
            read_before: Default::default(),
            points: vec![],
            values: heather_k1::hash::HashSet::default(),
        }
    }
}
impl<'a> Elab<'a, '_> {
    fn params(&mut self, ps: &[s::Node<s::Param>], d: usize) -> Result<u32> {
        self.parameters(ps, d, false)
    }
    fn parameters(&mut self, ps: &[s::Node<s::Param>], d: usize, mutable: bool) -> Result<u32> {
        let start = self.ctx.len();
        ensure(start + ps.len() <= 256, "telescope too long")?;
        let mut level = 0;
        for p in ps {
            let name = Some(p.kind.name.kind);
            ensure(
                (matches!(p.kind.mode, Mode::Explicit | Mode::Implicit | Mode::Annotated | Mode::Inst)
                    || mutable && p.kind.mode == Mode::Mut)
                    && !self.ctx[start..].iter().any(|x| x.0 == name),
                "bad parameter",
            )?;
            let lent = self.marked(p.kind.ty);
            if lent.is_some() {
                let why = if !mutable { if d == 0 { "only a `fn` takes `&mut`. Leave it out here" } else {
                        "`&mut` goes on a parameter of a `fn`, or in the type of a field that is a function. Here, take the value and return the new one" } }
                    else if p.kind.mode == Mode::Mut { "`&mut` lets the body change this parameter, so leave out the `mut` before it" }
                    else if p.kind.mode != Mode::Explicit { "only an explicit parameter can be `&mut`" }
                    else { "" };
                if !why.is_empty() { return Err(tactics::err(why).at(self.ast[p.kind.ty].span)) }
            }
            let (a, l) = if matches!(self.ast[p.kind.ty].kind, X::InferredSort) {
                let u = self.a.levels.generic(p.kind.name.kind)?;
                (self.a.put(Sort(u))?, self.a.levels.add(u, 1)?)
            } else { self.ty(lent.unwrap_or(p.kind.ty), d + 1)? };
            if p.kind.mode == Mode::Inst {
                self.locals.push(self.ctx.len())
            }
            self.ctx.push((name, a));
            if self.module.record_info {
                self.bind_ctx_span(self.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
            }
            self.declare_sign_of(p.kind.name)?;
            level = self.a.levels.max(level, l)?;
        }
        Ok(level)
    }
    fn ty(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        self.ty_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }
    fn ty_inner(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        if self.marked(i).is_some() {
            return Err(tactics::err("`&mut` isn't part of a type here. It goes on a parameter of a `fn`, or in the type of a field that is a function"))
        }
        let outer = std::mem::replace(&mut self.proving, false);
        let found = self.infer(i, d + 1);
        self.proving = outer;
        let (x, t) = found?;
        let t = self.a.whnf(self.module, t, d)?;
        let (x, l) = if let Sort(l) = self.a.get(t) { (x, l) } else {
            let claim = self.as_claim(i, x, t, d)?.ok_or("expected type")?;
            (claim, self.carrier_level(claim, d)?)
        };
        // A term checked against this type must see which instances it uses.
        if !self.pending.is_empty() { self.resolve_known()?; }
        let x = self.a.zonk(x)?;
        Ok((x, l))
    }
    fn check(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        self.check_at(i, t, d, false)
    }
    fn check_at(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        if self.module.record_info { self.note_expected(self.ast[i].span, t); }
        self.record_expr_ty(i, t);
        if trace::watched() { return self.traced("check", Some(i), String::new(), |el| el.check_now(i, t, d, body)) }
        self.check_now(i, t, d, body)
    }
    fn check_now(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let X::Call(h, _) = self.ast[i].kind else { return self.check_once(i, t, d, body) };
        if self.module.forward.get() || self.a.open_head(t) { return self.check_once(i, t, d, body) }
        let leaves = self.leaves;
        let can_cap = !self.waiting && !self.again
            && self.name(h).is_none_or(|n| !n.starts_with(':'))
            && self.unbound_tactic(h).is_none()
            && self.a.unsolved(t)? == 0;
        let prev_cap = std::mem::replace(&mut self.cap_fit, can_cap.then_some(i));
        let prev_starved = std::mem::replace(&mut self.fit_starved, false);
        let first = self.tried(|el| el.check_once(i, t, d, body));
        let starved = std::mem::replace(&mut self.fit_starved, prev_starved);
        self.cap_fit = prev_cap;
        let first = match first {
            Err(e) if starved && e.message == "fuel" => Err(e),
            Ok(res) => res,
            Err(e) => return Err(e),
        };
        match first {
            Err(_) if starved => {
                let kept = self.a.allot(250_000);
                let led = self.led_by_goal((i, t), leaves, d, body);
                self.a.give_back(kept);
                match led {
                    Ok(Ok(x)) => return Ok(x),
                    Err(e) if e.message != "fuel" || self.a.levels.stop.as_ref().is_some_and(Stop::asked) => return Err(e),
                    _ => {}
                }
                let kept = self.a.allot(250_000);
                let fwd = self.forward_by_goal((i, t), leaves, d, body);
                self.a.give_back(kept);
                match fwd {
                    Ok(Ok(x)) => Ok(x),
                    Err(e) if e.message != "fuel" || self.a.levels.stop.as_ref().is_some_and(Stop::asked) => Err(e),
                    _ => {
                        // Let this call run to completion. An argument
                        // postponed on fuel can now be retried in settle.
                        let prev_cap = self.cap_fit.take();
                        self.leaves = leaves;
                        let res = self.check_once(i, t, d, body);
                        self.cap_fit = prev_cap;
                        res
                    }
                }
            }
            Err(e) if self.can_lead(i, t, &e)? => self.led_by_goal((i, t), leaves, d, body)?.map_err(|_| e),
            found => found,
        }
    }

    /// Whether to read a call again that failed. Its arguments said what is left
    /// out in it, and then the whole or one of them didn't fit.
    #[cold]
    fn can_lead(&mut self, i: Index, t: E, e: &Error) -> Result<bool> {
        if e.message != "type mismatch" { return Ok(false) }
        let X::Call(_, args) = &self.ast[i].kind else { return Ok(false) };
        let own = args.iter().map(|a| a.kind.value).chain([i]).any(|x| [x, strip_groups(self.ast, x)].iter().any(|&x| self.ast[x].span == e.span));
        // A goal with holes can be compared in part. Whether that was right shows
        // only later, and somebody comes back here then.
        Ok(own && !(self.again && self.a.unsolved(t)? != 0))
    }

    /// `f(_, _, h)`, where the goal says what is left out, and then `h` is checked
    /// against that. With `h: x = y`, a proof of `y <= x` by `le_of_eq(_, _, h)`
    /// takes `h` turned round, which only the goal can tell.
    #[cold]
    fn led_by_goal(&mut self, (i, t): (Index, E), leaves: bool, d: usize, body: bool) -> Result<std::result::Result<E, Box<Error>>> {
        let outer = self.led.replace(i);
        let found = self.tried(|el| {
            el.leaves = leaves;
            el.check_once(i, t, d, body)
        });
        self.led = outer;
        found
    }

    /// Check `i` against `t` aiming every nested call at its expected type first,
    /// as `Module::retry_forward` does for a whole declaration.
    #[cold]
    fn forward_by_goal(&mut self, (i, t): (Index, E), leaves: bool, d: usize, body: bool) -> Result<std::result::Result<E, Box<Error>>> {
        let outer = self.module.forward.replace(true);
        let found = self.tried(|el| {
            el.leaves = leaves;
            el.check_once(i, t, d, body)
        });
        self.module.forward.set(outer);
        found
    }

    fn check_once(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let (base, leave) = ((self.late.len(), self.guesses.len()), std::mem::take(&mut self.leaves));
        let x = self.check_inner(i, t, d, body).map_err(|e| e.at(self.ast[i].span));
        if let Ok(x) = x { self.wrote(x, i) }
        if !leave || x.is_err() { return self.close(base, x, d) }
        self.settle(base, true, d)?;
        x
    }

    /// Run `f` as one part of the watched declaration.
    #[cold]
    fn traced<T>(&mut self, name: &'static str, at: Option<Index>, detail: String, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let at = at.map(|i| self.ast[i].span).map(|s| (s.start, s.end));
        let (span, steps) = (trace::span(name, at, || detail), self.a.levels.steps());
        let result = f(self);
        let outcome = if result.is_err() { trace::Outcome::Failed } else { trace::Outcome::Done };
        span.end(outcome, self.a.levels.steps() - steps);
        result
    }

    /// Check an argument. One that needs a type which later arguments or the
    /// goal still have to supply is left open for [Self::settle]. `rest` is the
    /// type of the call after it.
    fn argument(&mut self, mut i: Index, (t, rest): (E, Rest<'_>), d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[i].kind && !self.is_named_goal(i, x) { i = x; }
        let hole = match &self.ast[i].kind {
            X::Hole(None) => self.implicit(t)?,
            X::Lambda(ps, _) if self.awaits_domain(ps, t, d)? => self.a.fresh(self.ctx, t)?,
            _ if self.a.unsolved(t)? == 0 => return self.while_waiting(false, |el| el.check(i, t, d)),
            // A callback lambda whose unannotated parameter domain still has
            // open holes (e.g. `Fills(?f, ?fault, ?mid, ...)`) and whose value
            // no later argument's type depends on should wait for the later
            // arguments and goal to fill those holes before checking its body.
            X::Lambda(ps, _) if !self.a.arguments_need(rest.rest, d)? && self.has_open_domain(ps, t, d)? => self.a.fresh(self.ctx, t)?,
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "Refl") => self.a.fresh(self.ctx, t)?,
            // Bare `ground` needs the goal in full. A call with arguments
            // can itself tell us what fills a hole (in particular `at =`).
            X::By(block) if !self.guessing && self.bare_ground(*block) => self.a.fresh(self.ctx, t)?,
            // Not one that a later argument's type mentions: that would be solved
            // for it. The type of the whole call is compared with the goal.
            _ if self.is_open_literal(i, t, d)? && !self.a.arguments_need(rest.rest, d)? => self.a.fresh(self.ctx, t)?,
            // `Some(0)` still has a number that waits for its type.
            _ => match self.while_waiting(true, |el| el.first_tried(|el| { el.leaves = true; el.check(i, t, d) }))? {
                Ok(x) => return Ok(x),
                Err(e) => return self.postpone(i, t, e),
            },
        };
        let proof = self.proving && !self.gives_data(rest);
        self.late.push(Late { source: i, ty: t, hole, depth: self.ctx.len(), proof, failed: None });
        Ok(hole)
    }

    /// Leave an argument until the type of the whole call has been compared
    /// with what is expected.
    fn leave(&mut self, mut source: Index, (ty, rest): (E, Rest<'_>), d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[source].kind && !self.is_named_goal(source, x) { source = x; }
        if self.a.unsolved(ty)? == 0 { return self.argument(source, (ty, rest), d) }
        let hole = if matches!(self.ast[source].kind, X::Hole(None)) { self.implicit(ty)? } else { self.a.fresh(self.ctx, ty)? };
        let proof = self.proving && !self.gives_data(rest);
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), proof, failed: None });
        Ok(hole)
    }

    /// Compare the type of a call with what is expected, if that says something.
    fn aim_at(&mut self, ty: E, aim: Option<E>) -> Result<()> {
        let Some(aim) = aim else { return Ok(()) };
        if self.a.unsolved(ty)? != 0 { let _ = self.tried(|el| el.equate(ty, aim))?; }
        Ok(())
    }

    /// Check a part of a pair. The other one, whose type is `rest`, can say
    /// what `_` is.
    fn component_of(&mut self, i: Index, (t, rest): (E, E), d: usize) -> Result<E> {
        if matches!(self.ast[i].kind, X::Hole(None)) || self.a.unsolved(t)? != 0 { self.argument(i, (t, rest.into()), d) } else { self.check(i, t, d) }
    }

    fn check_tuple(&mut self, i: Index, xs: &[Index], t: E, d: usize, body: bool) -> Result<E> {
        let mut t = t;
        if let Some(names) = self.ast.labels_of(i) {
            if let Some((own, plain)) = self.a.part_names(self.module, t)? {
                let found: Vec<_> = names.iter().map(|n| self.ast[n.kind]).collect();
                if found != own { return Err(self.other_names(&found.join(", "), &own.join(", ")).at(self.ast[i].span)) }
                t = plain;
            } else {
                let goal = self.a.whnf(self.module, t, d)?;
                if self.library_pair(goal)?.is_none() { return self.check_inferred(i, t, d, body) }
            }
        }
        let mut goal = self.a.built(self.module, t, d)?;
        // `(a, b, c)` is `(a, (b, c))`.
        if xs.len() > 2 {
            if self.library_pair(goal)?.is_none() { return self.check_inferred(i, t, d, body) }
            return self.tuple(i, xs, t, d);
        }
        if self.guessing && self.a.open_head(goal) && let Some(pair) = self.module.known("Pair") {
            let (mut pair, mut ty) = self.global(pair, None)?;
            while let Pi(a, b) = self.a.get(ty) {
                let x = self.implicit(a)?;
                pair = self.a.put(App(pair, x))?;
                ty = self.a.sub(b, x)?;
            }
            self.equate(goal, pair)?;
            goal = pair;
        }
        if let Some((make, first)) = self.library_pair(goal)? {
            let Pi(a, rest) = self.a.get(first) else { return Err("expected a pair".into()) };
            let x = self.component_of(xs[0], (a, rest), d + 1)?;
            let rest = self.a.supply(self.module, rest, x)?;
            let Pi(b, last) = self.a.get(rest) else { return Err("expected a pair".into()) };
            let y = self.component_of(xs[1], (b, last), d + 1)?;
            return self.a.apply(make, &[x, y]);
        }
        let Sigma(a, b) = self.a.get(goal) else {
            // The type of an argument can become known later.
            if self.waiting && self.a.open_head(goal) { return Err("expected Sigma or Pair".into()) }
            return self.check_inferred(i, t, d, body)
        };
        let x = self.component_of(xs[0], (a, b), d + 1)?;
        let b = self.a.supply(self.module, b, x)?;
        let y = self.component_of(xs[1], (b, t), d + 1)?;
        self.a.put(Pair(t, x, y))
    }

    /// `(a, b, c)` as a value of `t`, which has to be `A × (B × C)`.
    fn tuple(&mut self, i: Index, xs: &[Index], t: E, d: usize) -> Result<E> {
        let [first, others @ ..] = xs else { return Err("expected a pair".into()) };
        if others.is_empty() { return self.check(*first, t, d + 1) }
        let goal = self.a.built(self.module, t, d)?;
        let Some((make, ty)) = self.library_pair(goal)? else {
            let ty = self.format_local(t, self.ctx.len());
            return Err(tactics::err(format!("`(a, b, c)` is `(a, (b, c))`, and here the last {} parts have to make one `{ty}`", xs.len())).at(self.ast[i].span))
        };
        let Pi(a, rest) = self.a.get(ty) else { return Err("expected a pair".into()) };
        let x = self.component_of(*first, (a, rest), d + 1)?;
        let rest = self.a.supply(self.module, rest, x)?;
        let Pi(b, _) = self.a.get(rest) else { return Err("expected a pair".into()) };
        let y = self.tuple(i, others, b, d + 1)?;
        self.a.apply(make, &[x, y])
    }

    /// Whether this is a number, or `[a, b]`, of a type that something else has
    /// to tell. It is one of `Nat`, or a list, if nothing does.
    fn is_open_literal(&mut self, i: Index, t: E, d: usize) -> Result<bool> {
        // Looking for a name imports it, so that comes last.
        let others = |el: &Self| el.has_declared() || el.module.library(operators::HOME, "Operator::Literal").is_some();
        let listed = !self.only_numbers(i);
        let open = if !listed { others(self) } else { self.only_listed(i) && self.others_from_lists() };
        if !open { return Ok(false) }
        if !listed {
            let t = self.a.whnf(self.module, t, d)?;
            return Ok(self.a.open_head(t));
        }
        let list = self.module.library(loops::LIST, "List");
        let t = self.a.expose(self.module, t, &|id| Some(id) == list, d)?;
        Ok(self.a.open_head(t) || matches!(self.a.head_of(t), Global(id, _) if Some(id) != list) && self.a.unsolved(t)? != 0)
    }

    fn while_waiting<T>(&mut self, waiting: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.waiting, waiting);
        let result = f(self);
        self.waiting = outer;
        result
    }

    /// Match the sides noted since `base`, as far as they are still open. Those
    /// for outer calls come last and say more about the holes.
    fn guess(&mut self, base: usize) -> Result<()> {
        if self.guesses.len() > base && !self.module.certain.get() && !self.module.explaining {
            // If this fills only some holes, matching the sides costs more than before.
            let filled = self.tried(|el| {
                ensure(el.a.presume_functions(el.module)?, "nothing to presume")?;
                for i in base..el.guesses.len() {
                    let (_, x, y) = el.guesses[i];
                    ensure(el.a.unsolved(x)? + el.a.unsolved(y)? == 0, "open sides")?;
                }
                Ok(())
            })?;
            if filled.is_ok() { self.module.presumed.set(true); }
        }
        for (scope, x, y) in self.guesses.split_off(base).into_iter().rev() {
            if self.a.unsolved(x)? + self.a.unsolved(y)? == 0 { continue }
            if trace::watched() {
                let n = scope.len();
                let outer = self.a.aside();
                let detail = format!("{} == {}", self.a_line(x, n), self.a_line(y, n));
                self.a.end_aside(outer);
                let _ = self.traced("guess", None, detail, |el| el.tried(|el| el.match_sides(scope, x, y)))?;
            } else {
                let _ = self.tried(|el| el.match_sides(scope, x, y))?;
            }
        }
        Ok(())
    }

    /// Fill the holes in the sides of a proof by evaluation, where nothing else
    /// tells what they are. The kernel compares the sides later, but it can't
    /// fill holes.
    fn match_sides(&mut self, scope: Vec<E>, x: E, y: E) -> Result<()> {
        // An operation that isn't known yet would stop the evaluation.
        if !self.pending.is_empty() { self.resolve_known()?; }
        // Each such proof that is written may cost a declaration's worth.
        self.a.levels.raise(GAS as usize);
        if !self.module.certain.get() && !self.module.explaining {
            let mark = self.a.mark();
            if self.match_at_once(scope.clone(), x, y).unwrap_or(false) {
                self.module.presumed.set(true);
                return Ok(())
            }
            self.a.scope.clear();
            self.a.rollback(mark);
        }
        self.a.expectant = true;
        self.equate_in(scope, x, y)
    }

    /// [Self::match_sides] by one question to the kernel. It evaluates both
    /// sides once, as it does to check them, and says what the holes have to
    /// agree with. Doing it here takes thousands of small steps and questions.
    /// Whether this filled every hole.
    fn match_at_once(&mut self, scope: Vec<E>, x: E, y: E) -> Result<bool> {
        let mut todo = vec![(scope, x, y)];
        let mut asked = 0;
        while let Some((scope, x, y)) = todo.pop() {
            // The kernel leaves functions that are written out unapplied.
            let (x, y) = (self.a.beta(x)?, self.a.beta(y)?);
            if !self.a.has_holes(x) && !self.a.has_holes(y) { continue }
            if self.a.is_flex(x) || self.a.is_flex(y) {
                let (x, y) = self.a.without_last(x, y)?;
                self.equate_in(scope, x, y)?;
                continue
            }
            asked += 1;
            if asked > 32 { return Ok(false) }
            self.a.scope = scope;
            let Some(mut pairs) = self.a.ask_matching(self.module, x, y)? else { return Ok(false) };
            for (_, l, r) in &mut pairs { (*l, *r) = (self.a.beta(*l)?, self.a.beta(*r)?) }
            // Nothing says yet what they wait for.
            if let [(_, l, r)] = pairs[..] && self.a.alike(l, x)? && self.a.alike(r, y)? {
                self.a.expectant = true;
                let scope = std::mem::take(&mut self.a.scope);
                self.equate_in(scope, x, y)?;
                continue
            }
            // Fill the holes that are there before asking about what waits for them.
            pairs.reverse();
            pairs.sort_by_key(|&(_, l, r)| self.a.is_flex(l) || self.a.is_flex(r));
            todo.extend(pairs);
        }
        self.a.scope.clear();
        Ok(self.a.unsolved(x)? + self.a.unsolved(y)? == 0)
    }

    /// Leave an argument that failed for a second try, since its type wasn't
    /// known in full. In `pure(low(_, x))` only the goal tells what `_` is.
    fn postpone(&mut self, source: Index, ty: E, failed: Box<Error>) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        let failed = Some((failed, self.a.unsolved(ty)?));
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), proof: false, failed });
        Ok(hole)
    }

    /// Run `f`, and undo everything it did if it fails.
    fn tried<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        self.undoing(|x| x.is_err(), f)
    }

    /// Run `f` with at most `limit` steps of fuel, rolling back on any failure
    /// including running out of that slice of fuel.
    fn tried_bounded<T>(&mut self, limit: usize, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let kept = self.a.allot(limit);
        let result = self.tried(f);
        self.a.give_back(kept);
        match result {
            Err(e) if kept > 0 && e.message == "fuel" && !self.a.levels.stop.as_ref().is_some_and(Stop::asked) => Ok(Err(e)),
            other => other,
        }
    }

    /// [Self::tried], where a failure isn't the last word.
    /// Limit individual comparisons while the expected type is still open.
    /// The whole argument keeps its budget. If the type is still unknown,
    /// `settle` retries a starved comparison with the remaining fuel.
    fn first_tried<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let outer = std::mem::replace(&mut self.again, true);
        let result = self.tried(f);
        self.again = outer;
        result
    }

    /// Run `f`, and undo everything it did.
    fn peeked<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.undoing(|_| true, f)?
    }

    fn undoing<T>(
        &mut self, undo: impl FnOnce(&Result<T>) -> bool, f: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<std::result::Result<T, Box<Error>>> {
        let mark = self.a.mark();
        // `f` can take entries off these, as well as add some.
        let kept = (self.pending.clone(), self.inferred.clone(), self.late.clone(), self.unfilled.clone(), self.guesses.clone(), self.targets.clone(), self.defers.clone(), self.ordered.clone(), self.values.clone());
        let sizes = [self.ctx.len(), self.lets.len(), self.locals.len(), self.children.len(), self.loops.len(), self.choices.len(),
            self.ran.len(), self.open.len(), self.ends.len(), self.moved.len(), self.vars.len(), self.guessed.len(), self.starts.len(), self.splits.len(), self.notes.len(), self.equations.len(), self.arms.len(), self.passed.len(), self.facts.len(), self.kept_at.len(), self.after.len(),
            self.results.len(), self.points.len(), self.below.len(), self.symbols.len(), self.signs.len(), self.ctx_spans.len(), self.let_spans.len(), self.while_facts.len()];
        let (recursive_parent, deep) = (self.recursive_parent, self.deep);
        let saved_reads = self.read_before.borrow().len();
        let rf_mark = self.resource_facts.as_ref().map(resource_check::ResourceFacts::mark);
        let written = self.module.written.borrow().as_ref().map_or(0, |w| w.len());
        let warnings = self.module.warnings.borrow().len();
        let remarks = self.module.remarks.borrow().len();
        let holes = self.module.holes.as_ref().map_or(0, |h| h.borrow().len());
        let asked = self.module.asked.get();
        let had_blamed = self.module.blamed.borrow().is_some();
        let (span, steps) = (trace::span("attempt", None, String::new), self.a.levels.steps());
        let result = f(self);
        let undone = undo(&result);
        if span.is_on() {
            let outcome = if result.is_err() { trace::Outcome::Failed } else if undone { trace::Outcome::Undone } else { trace::Outcome::Done };
            span.end(outcome, self.a.levels.steps() - steps);
        }
        let resource = result.as_ref().is_err_and(|e| e.is_resource_error());
        if undone || resource {
            (self.pending, self.inferred, self.late, self.unfilled, self.guesses, self.targets, self.defers, self.ordered, self.values) = kept;
            self.ctx.truncate(sizes[0]);
            self.lets.truncate(sizes[1]);
            self.locals.truncate(sizes[2]);
            self.children.truncate(sizes[3]);
            self.loops.truncate(sizes[4]);
            self.choices.truncate(sizes[5]);
            self.ran.truncate(sizes[6]);
            self.open.truncate(sizes[7]);
            self.ends.truncate(sizes[8]);
            self.moved.truncate(sizes[9]);
            self.vars.truncate(sizes[10]);
            self.guessed.truncate(sizes[11]);
            self.starts.truncate(sizes[12]);
            self.splits.truncate(sizes[13]);
            self.notes.truncate(sizes[14]);
            if let Some(w) = &mut *self.module.written.borrow_mut() { w.truncate(written); }
            self.module.warnings.borrow_mut().truncate(warnings);
            self.module.remarks.borrow_mut().truncate(remarks);
            if let Some(h) = &self.module.holes { h.borrow_mut().truncate(holes); }
            if !result.as_ref().is_err_and(|e| e.wants_more()) { self.module.asked.set(asked); }
            if !had_blamed { *self.module.blamed.borrow_mut() = None; }
            self.equations.truncate(sizes[15]);
            self.arms.truncate(sizes[16]);
            self.passed.truncate(sizes[17]);
            self.facts.truncate(sizes[18]);
            self.kept_at.truncate(sizes[19]);
            self.after.truncate(sizes[20]);
            self.results.truncate(sizes[21]);
            self.points.truncate(sizes[22]);
            self.below.truncate(sizes[23]);
            self.symbols.truncate(sizes[24]);
            self.signs.truncate(sizes[25]);
            self.ctx_spans.truncate(sizes[26]);
            self.let_spans.truncate(sizes[27]);
            self.while_facts.truncate(sizes[28]);
            if let (Some(rf), Some(m)) = (&mut self.resource_facts, rf_mark) { rf.truncate(m); }
            (self.recursive_parent, self.deep) = (recursive_parent, deep);
            self.read_before.borrow_mut().truncate(saved_reads);
            self.a.rollback(mark);
        }
        if resource { return result.map(Ok) }
        Ok(result)
    }

    // Whether a parameter written without a type still has an unknown one.
    fn awaits_domain(&mut self, ps: &[s::Node<s::Param>], mut t: E, d: usize) -> Result<bool> {
        for p in ps {
            t = self.a.whnf(self.module, t, d)?;
            let Pi(dom, cod) = self.a.get(t) else { return Ok(self.a.open_head(t)) };
            if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) {
                let dom = self.a.whnf(self.module, dom, d)?;
                if self.a.open_head(dom) { return Ok(true) }
            }
            t = cod;
        }
        Ok(false)
    }

    // Whether any unannotated lambda parameter has a domain containing open
    // metavariables (including inside a known head like `Fills(?f, ...)`).
    fn has_open_domain(&mut self, ps: &[s::Node<s::Param>], mut t: E, d: usize) -> Result<bool> {
        for p in ps {
            t = self.a.whnf(self.module, t, d)?;
            let Pi(dom, cod) = self.a.get(t) else { return Ok(self.a.unsolved(t)? != 0) };
            if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) && self.a.unsolved(dom)? != 0 {
                return Ok(true);
            }
            t = cod;
        }
        Ok(false)
    }

    fn close<T>(&mut self, (late, guesses): (usize, usize), result: Result<T>, d: usize) -> Result<T> {
        if self.late.len() == late && (self.waiting || self.guesses.len() == guesses) { return result }
        let result = result.and_then(|x| self.settle((late, guesses), false, d).map(|()| x));
        if result.is_err() && self.cap_fit.is_some()
            && self.late[late..].iter().any(|l| l.failed.as_ref().is_some_and(|(e, _)| e.message == "fuel" && !e.resource))
        {
            self.fit_starved = true;
        }
        self.late.truncate(late);
        result
    }

    /// Finish the arguments left open since `base`, those with known types first.
    /// If `leave`, stop where only the call around this one can go on.
    fn settle(&mut self, (base, guesses): (usize, usize), leave: bool, d: usize) -> Result<()> {
        while self.late.len() > base {
            // An argument that failed can wait for what the untried ones find.
            // Plain holes are filled by the others, so they come last.
            let mut best = (6, base);
            for i in base..self.late.len() {
                let Late { source, ty, ref failed, .. } = self.late[i];
                let unknown = failed.as_ref().map(|f| f.1);
                let rank = match (&self.ast[source].kind, unknown) {
                    (_, Some(unknown)) => if self.a.unsolved(ty)? < unknown { 0 } else { 4 },
                    (X::Hole(_), _) => 5,
                    (X::Lambda(ps, _), _) if self.awaits_domain(ps, ty, d)? => 3,
                    _ if self.a.unsolved(ty)? == 0 => 0,
                    _ if self.is_open_literal(source, ty, d)? => 2,
                    _ => 1,
                };
                best = best.min((rank, i));
                if rank == 0 { break; }
            }
            if leave && best.0 >= 2 { return Ok(()) }
            // An instance can say what a lambda takes, or what was missing.
            if matches!(best.0, 3 | 4) && !self.pending.is_empty() && self.resolve_known()? { continue }
            let Late { source, ty, hole, depth, proof, failed } = self.late.remove(best.1);
            let unknown = self.a.unsolved(ty)?;
            if let Some((e, before)) = failed && unknown >= before {
                if self.waiting { return Err(e) }
                // A tactic can look for the proofs that `_` stands for, so put
                // those aside and try it again.
                let holes: Vec<_> = self.late.extract_if(base.., |l| matches!(self.ast[l.source].kind, X::Hole(None))).collect();
                if !holes.is_empty() {
                    for l in holes { self.leave_open(l.source, l.ty, l.hole, l.proof, None); }
                    self.late.push(Late { source, ty, hole, depth, proof, failed: None });
                    continue;
                }
                // All that is left to try is to guess: first what the sides of
                // equations are, and then that a tuple in here is a pair.
                if self.guesses.len() > guesses {
                    self.guess(guesses)?;
                    self.late.push(Late { source, ty, hole, depth, proof, failed: Some((e, before)) });
                    continue;
                }
                if e.message == "fuel" && !e.resource {
                    if self.cap_fit.is_some() {
                        self.fit_starved = true;
                        return Err(e);
                    }
                    ensure(depth == self.ctx.len(), "argument left open under a binder")?;
                    let value = self.check(source, ty, d + 1)?;
                    self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
                    continue;
                }
                if self.guessing { return Err(e) }
                self.guessing = true;
                let value = self.tried(|el| el.check(source, ty, d + 1));
                self.guessing = false;
                let Ok(value) = value? else { return Err(e) };
                self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
                continue;
            }
            ensure(depth == self.ctx.len(), "argument left open under a binder")?;
            if let X::Hole(Some(name)) = self.ast[source].kind { self.pass_hole(name.kind, ty, source)?; continue }
            if matches!(self.ast[source].kind, X::Hole(None)) {
                // It is known if nothing in it is open. Computing it can take long.
                if self.a.unsolved(hole)? == 0 { continue }
                let found = self.a.whnf(self.module, hole, d)?;
                if self.a.open_head(found) { self.leave_open(source, ty, hole, proof, None); }
                continue;
            }
            // The others may still find what is unknown in this type.
            let value = if unknown != 0 {
                match self.while_waiting(self.waiting || self.late.len() > base, |el| el.first_tried(|el| el.check(source, ty, d + 1)))? {
                    Ok(value) => value,
                    Err(e) => {
                        self.late.push(Late { source, ty, hole, depth, proof, failed: Some((e, unknown)) });
                        continue
                    }
                }
            } else { self.while_waiting(false, |el| el.check(source, ty, d + 1))? };
            self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
        }
        if self.waiting { Ok(()) } else { self.guess(guesses) }
    }

    /// Make two terms equal, filling holes. A hole that isn't known well
    /// enough yet leaves an equation for later.
    fn equate(&mut self, x: E, y: E) -> Result<()> {
        let scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
        self.equate_in(scope, x, y)
    }

    fn equate_in(&mut self, scope: Vec<E>, x: E, y: E) -> Result<()> {
        self.a.scope = scope;
        let mark = self.a.mark();
        // An open argument can also produce equations outside fits_goal,
        // e.g. when filling a function hole with a lambda. Bound the
        // comparison itself so the remaining arguments can refine its type.
        let trial = self.again && !self.module.forward.get();
        // Two open sides are particularly expensive to compare under a
        // lambda, or across an equality while arguments are still pending.
        // With a known side, or matching global heads, the same walk can
        // determine many arguments, so give it the full trial.
        let limit = if trial && self.a.about[x.index()].holes && self.a.about[y.index()].holes {
            match (self.a.head_of(x), self.a.head_of(y)) {
                (Lam(..), _) | (_, Lam(..)) => 20_000,
                (Id(..), Id(..)) | (SEq(..), SEq(..)) if !self.late.is_empty() => 50_000,
                _ => 250_000,
            }
        } else { 250_000 };
        let kept = (trial && self.a.levels.fuel > limit * 2).then(|| self.a.allot(limit));
        let mut result = self.a.attempt(self.module, x, y, true);
        if let Some(kept) = kept {
            self.a.give_back(kept);
            if let Err(e) = &mut result && e.message == "fuel" && !self.a.levels.stop.as_ref().is_some_and(Stop::asked) {
                e.resource = false;
            }
        }
        if result.is_ok() { result = self.a.discard_steps(&mark); }
        self.a.expectant = false;
        self.a.scope.clear();
        result
    }

    fn check_inner(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        self.a.tick(d)?;
        if matches!(self.ast[i].kind, X::Tuple(_) | X::Nat(_) | X::Binary(..)) && let Some(state) = self.a.kept_state_type(self.module, t) {
            let now = self.check(i, state.plain, d + 1)?;
            return self.state_from(now, state, d)
        }
        if !self.guessed.is_empty() { self.reconsider(i, t, d)? }
        match &self.ast[i].kind {
            X::Path(path) if let [name] = path.as_slice() && self.equations.contains(&name.kind)
                && let Some(x) = self.settled_equation(name.kind, t, d)? => return Ok(x),
            X::Nat(n) if t != E::NAT => if let Some(x) = self.literal_of(self.ast[*n], t, d)? { return Ok(x) },
            X::Str(s) if self.ast[*s].starts_with("b\"") => if let Some(x) = self.bytes_of(self.ast[*s], t, d)? { return Ok(x) },
            X::Binary(..) | X::Unary(s::Unary::Not, _) if let Some((x, _)) = self.tested_bit(i, Some(t), d)? => return Ok(x),
            X::Call(..) if let Some(x) = self.raised(i) => return self.cast(i, x, t, d),
            X::Path(_) | X::Call(..) if let Some(x) = self.made_from_list(i, t, d)? => return Ok(x),
            X::Binary(..) | X::Unary(s::Unary::Neg, _) | X::Call(..) if let Some(x) = self.numeric(i, t, d)? => return Ok(x),
            &X::Unary(s::Unary::Neg, a) if matches!(self.a.get(self.a.solved(t)), Pi(..)) && self.awaits_type(a, d) => {
                let x = self.check(a, t, d + 1)?;
                return Ok(self.negation(x, t, d)?.0)
            }
            // The goal can say what a lambda beside an operator takes.
            &X::Binary(op, a, b) if matches!(self.a.get(self.a.solved(t)), Pi(..)) && self.module.designated(&op).is_none()
                && let Some((x, u)) = self.expected_pointwise(op, a, b, t, d)? => {
                self.equate(u, t).map_err(|e| self.mismatch(e, t, u))?;
                return Ok(x)
            }
            &X::If { cond, capture, yes, no } => return self.conditional((cond, capture, yes, no), Some(t), d + 1).map(|r| r.0),
            X::Path(_) if let Some(name) = self.unbound_tactic(i)
                && self.module.producers.contains_key(name) => return self.by_call(name, &[], t, d + 1),
            X::By(block) => return self.by(*block, t, d + 1),
            X::Hole(None) => return Err(self.hole(None, t)),
            &X::Hole(Some(name)) => { self.pass_hole(name.kind, t, i)?; return self.a.fresh(self.ctx, t) }
            // This call ran before its statement.
            X::Call(..) | X::Try(_) if self.ran.iter().any(|r| r.0 == i) => {}
            &X::Group(x) => {
                if self.is_named_goal(i, x) { self.only_a_proof(i, t)?; }
                return self.check_at(x, t, d + 1, body)
            }
            X::Block(ss, Some(x)) if ss.is_empty() => return self.check_at(*x, t, d + 1, body),
            X::Block(ss, tail) => {
                let prev = std::mem::replace(&mut self.block_end, self.ast[i].span.end);
                let out = self.local_block(ss, *tail, Some(t), &[], d + 1);
                self.block_end = prev;
                return Ok(out?.0);
            }
            X::Tuple(xs) if xs.is_empty() => {
                let goal = self.a.whnf(self.module, t, d)?;
                if let Unit(level) = self.a.get(goal) { return self.a.put(Triv(level)); }
            }
            X::Tuple(xs) if xs.len() > 1 => return self.check_tuple(i, xs, t, d, body),
            X::Call(h, args) if !args.is_empty() && self.unbound(*h, "AnonCtor") => return self.anonymous(args, t, d),
            X::Call(h, args) if matches!(self.ast[*h].kind, X::Hole(None)) && args.iter().any(|a| a.kind.name.is_some()) =>
                return self.expected_record(args, t, d + 1),
            X::Call(h, args) if args.iter().any(|a| a.kind.name.is_some())
                && let Some(value) = self.known_literal(*h, args, t, d)? => return Ok(value),
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "SRefl") => {
                let goal = self.a.whnf(self.module, t, d)?;
                let SEq(a, x, _) = self.a.get(goal) else { return Err("expected strict equality".into()) };
                return self.a.put(SRefl(a, x));
            }
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "Refl") => {
                let mut goal = self.a.whnf(self.module, t, d)?;
                if !self.pending.is_empty() && !matches!(self.a.get(goal), Id(..)) {
                    self.resolve()?;
                    goal = self.a.whnf(self.module, t, d)?;
                }
                let Id(a, x, y) = self.a.get(goal) else {
                    return Err("expected equality".into());
                };
                let open = self.a.unsolved(x)? + self.a.unsolved(y)? != 0;
                let scope = if open { self.ctx.iter().map(|&(_, ty)| ty).collect() } else { vec![] };
                // Such a proof can evaluate a whole table, also if something
                // else fills the holes before the sides are matched.
                if open { self.a.fuel = CERTIFICATE_GAS; }
                if self.waiting && open {
                    self.guesses.push((scope, x, y));
                    let x = self.a.shorter(x, y)?;
                    return self.a.put(Refl(a, x));
                }
                let finish_refl = |el: &mut Self, scope: Vec<E>| -> Result<E> {
                    let open = el.a.unsolved(x)? + el.a.unsolved(y)? != 0;
                    if !open && !el.arms.is_empty() && el.tried(|el| el.equate(x, y))?.is_err() {
                        let (next, steps) = el.arm_steps(t, d)?;
                        if !steps.is_empty() && let Id(a, x, y) = el.a.get(next) && el.tried(|el| el.equate(x, y))?.is_ok() {
                            let same = el.a.put(Refl(a, x))?;
                            return el.step_back(same, &steps)
                        }
                    }
                    let compared = if open { el.match_sides(scope, x, y) } else if el.module.explaining { el.equate(x, y) } else { Ok(()) };
                    if compared.is_err_and(|e| e.message == "type mismatch") {
                        return Err(el.unequal("Refl()", t, x, y, d));
                    }
                    // K1 decides endpoint conversion, including transparent global unfolding.
                    // Either end will do. The other may be a long computation, which K1
                    // would then have to compare with itself.
                    let x = el.a.shorter(x, y)?;
                    el.a.put(Refl(a, x))
                };
                if open && !self.unfilled.is_empty() {
                    return self.with_filled(&[x, y], |el| finish_refl(el, scope));
                }
                return finish_refl(self, scope);
            }
            X::Call(h, args) if let [x] = &args[..] && self.packs(*h) => {
                let goal = self.a.whnf(self.module, t, d)?;
                if let Squash(a) = self.a.get(goal) {
                    let x = self.check(x.kind.value, a, d + 1)?;
                    return self.a.put(MkSquash(a, x))
                }
            }
            X::Lambda(ps, body) if matches!(self.a.get(t), Pi(..))
                || matches!(self.ast[*body].kind, X::By(_))
                || matches!(&self.ast[*body].kind, X::Call(h, args) if args.is_empty()
                    && (self.unbound(*h, "Refl") || self.unbound(*h, "SRefl")))
                || ps.iter().any(|p| matches!(self.ast[p.kind.ty].kind, X::Hole(None)))
                // A name for a function type, as `Deriv(d, f, p)`.
                || self.a.whnf(self.module, t, d).is_ok_and(|t| matches!(self.a.get(t), Pi(..))) => {
                let start = self.ctx.len();
                let mut goal = self.a.said(self.module, t, d)?;
                for p in ps {
                    let head = self.a.whnf(self.module, goal, d)?;
                    let Pi(dom, cod) = self.a.get(head) else { return Err("expected function".into()) };
                    ensure(self.ast[p.kind.name.kind] == "_"
                        || !self.ctx[start..].iter().any(|x| x.0 == Some(p.kind.name.kind)), "bad parameter")?;
                    if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) {
                        ensure(p.kind.mode == Mode::Explicit, "bad parameter")?;
                        self.ctx.push((Some(p.kind.name.kind), dom));
                        if self.module.record_info {
                            self.bind_ctx_span(self.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
                        }
                    } else {
                        self.params(std::slice::from_ref(p), d)?;
                        // `λ => e`, where the parser put both at the `λ`.
                        let unwritten = self.ast[p.kind.ty].span == p.kind.name.span;
                        let mut given = self.ctx.last().unwrap().1;
                        // The type that messages show for the state of a loop.
                        if let Some(state) = self.a.kept_state_type(self.module, dom) && self.a.kept_state_type(self.module, given).is_none() {
                            self.equate(given, state.plain)?;
                            given = dom;
                            self.ctx.last_mut().unwrap().1 = dom;
                        }
                        if unwritten && self.tried(|el| el.equate(given, dom))?.is_err() {
                            let ty = self.format_local(dom, self.ctx.len() - 1);
                            return Err(tactics::err(format!("`λ =>` makes a function of `Unit`, and this one takes a `{ty}`. If the argument isn't used, write `λ _ =>`"))
                                .at(p.kind.name.span))
                        }
                        self.equate(given, dom)?;
                    }
                    goal = cod;
                }
                let mut x = self.own_body(*body, goal, d + 1)?;
                for &(name, dom) in self.ctx[start..].iter().rev() { x = self.a.binder(Lam(dom, x), name)?; }
                self.ctx.truncate(start);
                self.locals.retain(|&i| i < start);
                return Ok(x);
            }
            X::Call(h, args) if self.name(*h) == Some(":apply") => return self.goals(args, t, d + 1),
            X::Call(h, args) if self.name(*h) == Some(":rw") => return self.rw_step(args, t, d + 1),
            X::Call(h, args) if let Some(steps) = self.steps(*h, args) => {
                let (x, u) = self.calculation(steps, d + 1)?;
                return self.proved(x, u, t);
            }
            X::Call(h, args) => {
                if !self.module.constructors.is_empty()
                    && let Some(x) = self.expected_constructor(*h, args, t, d + 1)?
                {
                    return Ok(x);
                }
                if let Some(name) = self.unbound_tactic(*h) {
                    return self.by_call(name, args, t, d + 1);
                }
            }
            X::Path(path) if let [name] = path.as_slice() && !self.module.constructors.is_empty()
                && self.local(name.kind).is_none() && self.module.lookup(self.ast[name.kind]).is_none_or(|id| self.module.built_by(id).is_some()) => {
                if let Some(x) = self.expected_constructor(i, &[], t, d + 1)? { return Ok(x) }
            }
            X::Corec {
                target,
                init,
                fields,
            } => return self.corec(target, *init, fields, t, d + 1),
            X::Match(..) => {
                return self.cases(i, Some(t), d + 1).map(|r| r.0);
            }
            _ => (),
        }
        if matches!(self.ast[i].kind, X::Path(_) | X::Project(..)) && matches!(self.a.get(t), Pi(..)) && self.is_known(t)? {
            // What calls leave out stays open when the comparison didn't get
            // to it, and K1 would refuse the term.
            let mut left_out = 0;
            let first = self.tried(|el| {
                let x = el.check_inferred(i, t, d, body)?;
                left_out = el.open_arguments(x)?;
                ensure(left_out == 0, "type mismatch")?;
                Ok(x)
            })?;
            let e = match first { Ok(x) => return Ok(x), Err(e) => e };
            if left_out == 0 { left_out = self.peeked(|el| { let (x, _) = el.infer_open(i, d + 1)?; el.open_arguments(x) }).unwrap_or(0); }
            if let Some(x) = self.with_left_out(i, t, left_out, d)? { return Ok(x) }
            if left_out == 0 { return Err(e) }
        }
        self.check_inferred(i, t, d, body)
    }

    /// Whether a type has no holes, once the instances that it asks for are found.
    fn is_known(&mut self, t: E) -> Result<bool> {
        if self.a.unsolved(t)? != 0 && !self.pending.is_empty() { self.resolve_known()?; }
        Ok(self.a.unsolved(t)? == 0)
    }

    fn open_arguments(&mut self, x: E) -> Result<usize> {
        let mut n = 0;
        for arg in self.a.head_args(x).1 { n += usize::from(self.a.unsolved(arg)? != 0); }
        Ok(n)
    }

    /// `f` where a function of all its arguments is expected, also of those
    /// that calls of `f` leave out: `λ x y => f`, with these filled in.
    fn with_left_out(&mut self, i: Index, t: E, left_out: usize, d: usize) -> Result<Option<E>> {
        let (start, mut goal) = (self.ctx.len(), t);
        let mut found = None;
        for _ in 0..left_out {
            goal = self.a.whnf(self.module, goal, d)?;
            let Pi(dom, rest) = self.a.get(goal) else { break };
            self.ctx.push((None, dom));
            goal = rest;
            let filled = self.tried(|el| {
                let x = el.check_inferred(i, goal, d, false)?;
                ensure(el.open_arguments(x)? == 0, "type mismatch")?;
                Ok(x)
            })?;
            if let Ok(mut x) = filled {
                for &(_, dom) in self.ctx[start..].iter().rev() { x = self.a.put(Lam(dom, x))?; }
                found = Some(x);
                break
            }
        }
        self.ctx.truncate(start);
        Ok(found)
    }

}

#[test]
fn omega_interning_respects_failure_and_explicit_choice() {
    let bad = s::parse_file("theorem bad: 0 == 1 { by omega }");
    let good = s::parse_file("theorem good: 0 == 0 { by omega }");
    for (mut module, after_success) in [(Module::default(), true), (Module::with_interning(false), false)] {
        assert!(module.extend(&bad).is_err());
        assert!(module.is_empty());
        assert!(!module.intern);
        module.extend(&good).unwrap();
        assert_eq!(module.intern, after_success);
    }

    let mut module = Module::default();
    let mut batch = vec![];
    let mixed = s::parse_file("axiom a: Nat; theorem bad: 0 == 1 { by omega }");
    assert!(module.extend_with(&mixed, |d| batch.push(d)).is_err());
    assert!(!module.intern);
    assert_eq!(module.len(), 1);
    assert_eq!(module.reference_batch(0, &batch).unwrap().len(), 1);
}

#[test]
fn tried_bounded_rolls_back_all_state_on_fuel_exhaustion() {
    let ast = s::parse_file("axiom a: Nat;");
    let module = Module::default();
    let mut arena = Arena::default();
    arena.reset();
    let (mut ctx, mut children) = (vec![], vec![]);
    let mut el = Elab::new(&ast, &module, &mut arena, &mut ctx, &mut children);
    let initial_fuel = el.a.levels.fuel;
    let initial_holes = el.a.hole_count();

    let res: Result<std::result::Result<(), Box<Error>>> = el.tried_bounded(5, |el| {
        el.ctx.push((None, E::NAT));
        el.lets.push((None, 0, E::NAT, E::NAT));
        el.ordered.insert(s::PatId(0), std::rc::Rc::from([s::PatId(0)]));
        el.values.insert(Index(0));
        el.results.push(0);
        el.points.push(0);
        el.below.push((s::StmtId(0), (E::NAT, 0)));
        el.symbols.push(("+".into(), 0));
        el.signs.push(("+", 0));
        el.recursive_parent = Some(0);
        el.deep = true;
        let span = Span { start: 0, end: 0 };
        el.module.warnings.borrow_mut().push(brackets::Warning { wrong: brackets::Wrong::Missing, head: span, name: span, brackets: span });
        el.module.remarks.borrow_mut().push("speculative remark".into());
        let _ = el.a.fresh(el.ctx, E::NAT)?;
        for _ in 0..20 { el.a.tick(0)?; }
        Ok(())
    });

    let err = res.expect("bounded fuel exhaustion must return Ok(Err(_))").expect_err("must hit fuel");
    assert_eq!(err.message, "fuel");
    assert_eq!(el.a.levels.fuel, initial_fuel - 5, "caller's kept fuel must be restored");
    assert!(el.ctx.is_empty());
    assert!(el.lets.is_empty());
    assert!(el.ordered.is_empty());
    assert!(el.values.is_empty());
    assert!(el.results.is_empty());
    assert!(el.points.is_empty());
    assert!(el.below.is_empty());
    assert!(el.symbols.is_empty());
    assert!(el.signs.is_empty());
    assert_eq!(el.recursive_parent, None);
    assert!(!el.deep);
    assert!(el.module.warnings.borrow().is_empty());
    assert!(el.module.remarks.borrow().is_empty());
    assert_eq!(el.a.hole_count(), initial_holes);
}

#[test]
fn auto_intern_preserves_configuration_and_holes() {
    let stop = Stop::default();
    let good = s::parse_file("theorem good: 0 == 0 { by omega }");
    let mut module = Module::default();
    module.set_recording_info(true);
    module.list_holes(true);
    module.set_format_on_demand(true);
    module.stop_when(Some(stop.clone()));
    module.extend(&good).unwrap();
    assert!(module.intern);
    assert!(module.record_info);
    assert!(module.holes.is_some());
    assert!(module.format_on_demand);
    assert!(module.stop.is_some());
    assert!(!module.take_info().is_empty());

    // When `auto_intern` tries interning on a file with `by omega` and fails
    // before accepting any declaration, recorded holes must still reach the caller.
    let with_hole = s::parse_file("theorem bad: 0 == 0 { ?goal } theorem other: 0 == 0 { by omega }");
    let mut module = Module::default();
    module.list_holes(true);
    module.set_recording_info(true);
    assert!(module.extend(&with_hole).is_err());
    assert!(!module.take_holes().is_empty(), "holes recorded in auto_intern candidate must be preserved");
}
