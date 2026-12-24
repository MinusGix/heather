//! What the source proves, said in the code for the optimizer.
//!
//! `x & 255` is `x` where `h: x < 256` is in scope. The optimizer only sees code, so the
//! reader writes `known(x < 256)` into it, an operation that computes nothing. It gets it
//! by reading `Native::proved(h)`, as if that were in the source, and nobody uses the
//! result.
//!
//! A hypothesis is said once, as soon as the code has computed everything in it but the
//! tests. So `room: n <= len(xs)` costs nothing in a function that never asks how long
//! `xs` is, and no arithmetic is there only for a hypothesis. One that is about something
//! else isn't said. That is no reason to refuse the function: it is right without it.
use super::*;

/// The hypotheses at a point of the code, as part of its scope.
#[derive(Clone, Default)]
pub(super) struct Facts {
    /// `proved(h)` for those that are new.
    new: Rc<Vec<Fun>>,
    /// Those that wait for the code to compute something, and what.
    waiting: Rc<Vec<(Fun, Key)>>,
    /// Where the bits are that are `true` here, since a test or a `known` says so.
    said: Rc<Vec<usize>>,
    /// Where `a && b` is, and where `a` and `b` are. If it is `true`, both are.
    both: Rc<HashMap<usize, [usize; 2]>>,
    /// Where each test is. A loop over `i in 4` and `h: i < 4` can write the same one in two ways,
    /// so a later one is known by the place of the first.
    tests: Rc<HashMap<(Key, Vec<usize>), usize>>,
    same: Rc<HashMap<usize, usize>>,
}

/// Whether a hypothesis is read, and what the code has to compute before it can be.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Asking { No, Yes, Waits(Key) }

impl Facts {
    /// The bit at this place is `true` from here on, and what follows from it is, too.
    pub(super) fn is_true(&mut self, at: usize) {
        let mut todo = vec![self.first(at)];
        while let Some(at) = todo.pop() {
            if !self.said.contains(&at) { Rc::make_mut(&mut self.said).push(at); }
            todo.extend(self.both.get(&at).into_iter().flatten());
        }
    }

    fn first(&self, at: usize) -> usize { *self.same.get(&at).unwrap_or(&at) }
}

impl Reader<'_, '_, '_> {
    /// Remember `x: ty` if it proves something that can be tested, or the proofs in its
    /// fields.
    pub(super) fn has_facts(&mut self, x: Local, ty: Local, scope: &mut Scope) -> Result<()> {
        if self.asking != Asking::No || self.t.optional("proved").is_none() || self.machine(ty)?.is_some() { return Ok(()) }
        if let Some(fields) = self.fields(ty, x)? {
            for (x, ty) in fields { self.has_facts(x, ty, scope)?; }
            return Ok(())
        }
        // `¬P` is a function type too, once it is opened.
        if matches!(self.t.el.a.get(ty), N::Sort(_) | N::Nat | N::Pi(..)) || self.runs(ty)? { return Ok(()) }
        if let Some(test) = self.tested(ty)? {
            let test = self.t.call("proved", &[ty, test, x])?;
            let test = self.t.name(test)?;
            Rc::make_mut(&mut scope.facts.new).push(test);
        }
        Ok(())
    }

    /// The instance that turns a claim into a test, if there is one.
    fn tested(&mut self, claim: Local) -> Result<Option<Local>> {
        let class = self.t.known("Decide")?;
        let class = self.t.global_id(class)?;
        let goal = self.t.apply(class, &[claim])?;
        let ctx: Vec<_> = self.t.ctx.iter().map(|&ty| (None, ty)).collect();
        let before = std::mem::replace(self.t.el.ctx, ctx);
        let found = self.t.el.algebra_instance(goal);
        *self.t.el.ctx = before;
        match found {
            Ok(x) => {
                let x = self.t.el.a.zonk(x)?;
                self.t.copy(x).map(Some)
            }
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// Say what is new, as far as it doesn't have to wait.
    pub(super) fn say_facts(&mut self, line: &mut Line) -> Result<()> {
        let new = std::mem::take(&mut line.scope.facts.new);
        self.say(&new, line)
    }

    /// The code has computed this, so say what waited for it.
    pub(super) fn say_waiting(&mut self, key: Key, line: &mut Line) -> Result<()> {
        if self.asking != Asking::No || !line.scope.facts.waiting.iter().any(|f| f.1 == key) { return Ok(()) }
        let waiting = Rc::make_mut(&mut line.scope.facts.waiting);
        let ready: Vec<_> = waiting.extract_if(.., |f| f.1 == key).map(|f| f.0).collect();
        self.say(&ready, line)
    }

    fn say(&mut self, facts: &[Fun], line: &mut Line) -> Result<()> {
        for &fact in facts {
            if let Some(key) = self.waits(fact, line)? { Rc::make_mut(&mut line.scope.facts.waiting).push((fact, key)); }
        }
        Ok(())
    }

    /// Say one hypothesis. If that isn't possible, everything is as before, and the
    /// answer is what it waits for.
    fn waits(&mut self, fact: Fun, line: &mut Line) -> Result<Option<Key>> {
        let (mark, steps, scope, spot, deep) = (self.log.len(), line.steps.len(), line.scope.clone(), self.spot.clone(), self.deep);
        let (level, facts, said) = (self.t.level(), self.facts.len(), line.scope.facts.said.len());
        let (test, ty) = (self.t.at(fact)?, self.t.global_id(self.boolean)?);
        self.asking = Asking::Yes;
        let read = self.value(&self.t.exp(test), ty, line);
        let asked = std::mem::replace(&mut self.asking, Asking::No);
        match read {
            // A test that comes out as a constant says nothing, and has no `known`.
            Ok(_) => if line.scope.facts.said.len() > said { return Ok(None) },
            Err(e) => if e.is_resource_error() { return Err(e) },
        }
        self.forget(mark);
        self.t.ctx.truncate(level);
        self.facts.truncate(facts);
        line.steps.truncate(steps);
        (line.scope, self.spot, self.deep) = (scope, spot, deep);
        *self.t.el.module.blamed.borrow_mut() = None;
        Ok(if let Asking::Waits(key) = asked { Some(key) } else { None })
    }

    /// Whether an operation may be added while a hypothesis is read.
    pub(super) fn may_ask(&mut self, op: Local, xs: &[Place], x: Local, line: &mut Line) -> Result<()> {
        if !["Op::word", "Op::flag", "Op::compare", "Op::logic", "Op::invert", "Op::known"].iter().any(|name| self.is_op(op, name)) {
            self.asking = Asking::Waits(self.key(x)?);
            return Err(err("the code hasn't computed this"))
        }
        let constant = |place: &Place| matches!(place.1, Key::Fun(f) if f.level == 0);
        // Nothing follows for either one, and every test has the proof of `P ∨ ¬P` in it.
        // `¬P` is decided as `¬P || false`, which is no choice.
        if self.is_op(op, "Op::logic") && let (_, args) = self.t.el.a.head_args(op) && self.is_op(args[0], "Logic::or") && !xs.iter().any(constant) {
            return Err(err("this is one of two claims"))
        }
        if self.is_op(op, "Op::known") {
            if constant(&xs[0]) { return Err(err("this says nothing about the program")) }
            // What a rule asks for, such as the test of a loop.
            let mut facts = line.scope.facts.clone();
            for (test, is, _) in self.facts.clone() {
                if is { let x = self.t.at(test)?; if let Some(held) = self.look(x)? { facts.is_true(held.at[0].0); } }
            }
            if facts.said.contains(&facts.first(xs[0].0.0)) { return Err(err("this is said already")) }
            line.scope.facts.is_true(xs[0].0.0);
        }
        Ok(())
    }

    /// Remember the test that is now at the end of the scope.
    pub(super) fn is_test(&mut self, op: Local, xs: &[Place], scope: &mut Scope) -> Result<()> {
        let (facts, at) = (&mut scope.facts, scope.size - 1);
        let xs: Vec<_> = xs.iter().map(|x| facts.first(x.0.0)).collect();
        if self.is_op(op, "Op::logic") && let (_, args) = self.t.el.a.head_args(op) && self.is_op(args[0], "Logic::and") {
            Rc::make_mut(&mut facts.both).insert(at, [xs[0], xs[1]]);
        }
        let test = (self.key(op)?, xs);
        match facts.tests.get(&test) {
            Some(&first) => { Rc::make_mut(&mut facts.same).insert(at, first); }
            None => { Rc::make_mut(&mut facts.tests).insert(test, at); }
        }
        Ok(())
    }

    fn is_op(&self, op: Local, name: &'static str) -> bool {
        matches!(self.t.el.a.head_of(op), N::Global(id, _) if id == self.t.id(name))
    }
}
