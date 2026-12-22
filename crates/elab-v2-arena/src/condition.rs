//! The condition of an `if` or `while`. It is a `Bool`, or a proposition with
//! a `Decide` instance, or several of these joined by `!`, `&&` and `||`.
//! Each arm can use what the condition told: the proposition or its negation,
//! taken apart where it is a compound.
use super::*;

const HOME: &str = "std::core::condition";
const BOOL: &str = "std::core::bool";

#[derive(Clone)]
enum Shape {
    /// A `Bool`, which claims that it is `true`.
    Bit,
    /// A proposition decided by an instance.
    Claim,
    Not(Box<Condition>),
    And(Box<Condition>, Box<Condition>),
    Or(Box<Condition>, Box<Condition>),
}

impl Condition {
    pub(super) fn is_bit(&self) -> bool { matches!(self.shape, Shape::Bit) }

    /// The computed answer, and its type.
    pub(super) fn answer(&self) -> (E, E) { (self.bit, self.bool) }
}

#[derive(Clone)]
pub(super) struct Condition {
    /// The computed answer, and its type.
    bit: E,
    bool: E,
    shape: Shape,
    /// The proposition and its `Decide` dictionary. A plain `Bool` works
    /// without the library, so it leaves them out.
    claim: Option<(E, E)>,
}

impl Module {
    /// The library names that conditions use, given the tokens of a file. A
    /// driver that loads imports on demand can load them together.
    pub fn condition_names<'a>(has: impl Fn(&str) -> bool + 'a) -> impl Iterator<Item = &'static str> + 'a {
        [
            (&["if", "while"][..], &["Decide", "Condition::bit", "Condition::yes", "Condition::no", "Condition::is_false",
                "Nat::le_decide", "Nat::eq_decide"][..]),
            (&["while", "for"], &["Loop::run", "MkPair"]),
            (&["while"], &["Loop::repeat", "Loop::repeat_unfold", "Loop::repeat_next", "Condition::positive_if", "Condition::positive_unless"]),
            (&["mut"], &["Pair", "MkPair"]),
            (&["for"], &["Loop::count", "Loop::count_unfold", "Loop::count_next", "Nat::le_decide", "Loop::each", "Loop::each_unfold", "List"]),
            (&["!", "!="], &["Bool::not", "Condition::not", "Condition::not_not"]),
            (&["&&"], &["Bool::and", "Condition::and", "Condition::left", "Condition::right", "Condition::not_both", "Or"]),
            (&["||"], &["Or", "Bool::or", "Condition::or", "Condition::not_left", "Condition::not_right"]),
            (&["-"], &["sub"]),
        ].into_iter().filter(move |(tokens, _)| tokens.iter().any(|t| has(t))).flat_map(|(_, names)| names.iter().copied())
    }
}

/// The expressions directly inside an expression, and its statements.
pub(super) fn parts(ast: &s::Ast<'_>, i: Index, out: &mut Vec<Index>, stmts: &mut Vec<s::StmtId>) {
    match &ast[i].kind {
        X::Group(x) | X::Unary(_, x) | X::Project(x, _) | X::Try(x) | X::By(x) | X::Lambda(_, x) => out.push(*x),
        X::Binary(_, a, b) => out.extend([*a, *b]),
        X::Tuple(xs) => out.extend(xs),
        X::Generic(f, args, _) | X::Call(f, args) => {
            out.push(*f);
            out.extend(args.iter().map(|a| a.kind.value));
        }
        X::Universes(f, xs) => { out.push(*f); out.extend(xs) }
        X::If { cond, yes, no, .. } => out.extend([*cond, *yes, *no]),
        X::Match(x, _, motive, arms) => {
            out.push(*x);
            out.extend(motive);
            out.extend(arms.iter().map(|a| a.kind.body));
        }
        X::Corec { init, fields, .. } => {
            out.push(*init);
            out.extend(fields.iter().map(|f| f.kind.value));
        }
        X::Block(ss, tail) => {
            for &id in ss {
                stmts.push(id);
                out.extend(decreases::loop_measure(ast, id));
                match ast[id].kind {
                    s::Stmt::Bind { value, .. } => out.push(value),
                    s::Stmt::Assign(a, b) => out.extend([a, b]),
                    s::Stmt::While(a, b) => out.extend([a, b]),
                    s::Stmt::For { iter, body, .. } => out.extend([iter, body]),
                    s::Stmt::Return(x) => out.extend(x),
                    s::Stmt::Eval(x) => out.push(x),
                }
            }
            out.extend(tail);
        }
        X::Path(_) | X::Nat(_) | X::Str(_) | X::Hole(_) | X::InferredSort | X::Sort(_) => {}
    }
}

/// Every statement inside these expressions, inner ones before those around them.
pub(super) fn statements(ast: &s::Ast<'_>, mut todo: Vec<Index>) -> Vec<s::StmtId> {
    let mut found = vec![];
    while let Some(i) = todo.pop() { parts(ast, i, &mut todo, &mut found); }
    // The parser stores a statement after those inside it.
    found.sort_unstable_by_key(|id| id.0);
    found
}

pub(super) fn is_loop(ast: &s::Ast<'_>, id: s::StmtId) -> bool {
    matches!(ast[id].kind, s::Stmt::While(..) | s::Stmt::For { .. })
}

impl Elab<'_, '_> {
    /// Whether an arm contains a proof to find, which could use its facts.
    pub(super) fn wants_facts(&self, arm: Index) -> bool {
        let (mut todo, mut stmts) = (vec![arm], vec![]);
        while let Some(i) = todo.pop() {
            if matches!(self.ast[i].kind, X::By(_) | X::Hole(_)) || self.unbound_tactic(i).is_some() || self.element(i).is_some() { return true }
            if let (X::Path(p), Some(m)) = (&self.ast[i].kind, self.measured)
                && let [name] = p.as_slice() && name.kind == m.header.name.kind { return true }
            parts(self.ast, i, &mut todo, &mut stmts);
            if stmts.iter().any(|&id| matches!(self.ast[id].kind, s::Stmt::While(..))) { return true }
        }
        false
    }

    /// A declaration of the library that a language form stands for. A file
    /// checked without module boundaries can declare it itself.
    pub(super) fn library(&self, home: &str, name: &str) -> Result<u32> {
        self.module.library(home, name)
            .ok_or_else(|| tactics::err(format!("this needs `{name}` from `{home}`. Add `import std::core;`")))
    }

    /// Apply a library declaration to its explicit arguments.
    pub(super) fn known_call(&mut self, home: &str, name: &str, given: &[(E, E)]) -> Result<(E, E)> {
        let id = self.library(home, name)?;
        let (mut x, mut t) = self.global(id, None)?;
        let modes = self.module.modes.get(&id);
        let mut given = given.iter();
        for i in 0.. {
            if given.as_slice().is_empty() { break }
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(dom, cod) = self.a.get(t) else { return Err("library arity".into()) };
            let arg = if modes.and_then(|m| m.get(i)).is_none_or(|p| p.mode == Mode::Explicit) {
                let &(value, ty) = given.next().unwrap();
                if let Err(e) = self.a.attempt(self.module, ty, dom, true) { return Err(self.mismatch(e, dom, ty)) }
                value
            } else { self.implicit(dom)? };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(cod, arg)?;
        }
        Ok((self.a.zonk(x)?, self.a.zonk(t)?))
    }

    /// The proposition, from a proof `Var(0)` that the bit is true.
    pub(super) fn yes(&mut self, c: &Condition, claim: (E, E)) -> Result<E> {
        let says = self.says(c, true)?;
        let e = (self.a.put(Var(0))?, self.a.shift(says, 1)?);
        self.ctx.push((None, says));
        let claim = (self.a.shift(claim.0, 1)?, self.a.shift(claim.1, 1)?);
        let decision = self.decided(claim)?;
        let h = self.known_call(HOME, "Condition::yes", &[decision, e]);
        self.ctx.pop();
        Ok(h?.0)
    }

    fn truth(&mut self, bool: E, yes: bool) -> Result<E> {
        let (Global(id, ls), _) = self.a.head_args(bool) else { return Err("expected Bool".into()) };
        let ctor = self.module.families[&id].two_valued(yes);
        self.a.put(Global(ctor, ls))
    }

    fn says(&mut self, c: &Condition, yes: bool) -> Result<E> {
        let value = self.truth(c.bool, yes)?;
        self.a.put(Id(c.bool, c.bit, value))
    }

    /// The proposition that the condition stands for, and its decision.
    pub(super) fn claim(&mut self, c: &Condition) -> Result<(E, E)> {
        if let Some(claim) = c.claim { return Ok(claim) }
        let (d, _) = self.known_call(HOME, "Condition::bit", &[(c.bit, c.bool)])?;
        Ok((self.says(c, true)?, d))
    }

    pub(super) fn decided(&mut self, (claim, d): (E, E)) -> Result<(E, E)> {
        let class = self.library(BOOL, "Decide")?;
        let (class, ty) = self.global(class, None)?;
        let Pi(dom, _) = self.a.get(ty) else { return Err("library arity".into()) };
        let level = self.carrier_level(claim, 0)?;
        let sort = self.a.put(Sort(level))?;
        self.a.attempt(self.module, sort, dom, true)?;
        Ok((d, self.a.put(App(class, claim))?))
    }

    fn joined(&mut self, name: &str, parts: &[&Condition], shape: Shape) -> Result<Condition> {
        let (mut bits, mut decisions) = (vec![], vec![]);
        for c in parts {
            bits.push((c.bit, c.bool));
            let claim = self.claim(c)?;
            decisions.push(self.decided(claim)?);
        }
        let (bit, bool) = self.known_call(BOOL, &format!("Bool::{name}"), &bits)?;
        let (d, ty) = self.known_call(HOME, &format!("Condition::{name}"), &decisions)?;
        let App(_, claim) = self.a.get(ty) else { return Err("library arity".into()) };
        Ok(Condition { bit, bool, shape, claim: Some((claim, d)) })
    }

    pub(super) fn condition(&mut self, i: Index, d: usize) -> Result<Condition> {
        self.condition_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }

    fn condition_inner(&mut self, i: Index, d: usize) -> Result<Condition> {
        self.a.tick(d)?;
        match self.ast[i].kind {
            X::Group(x) => return self.condition(x, d + 1),
            X::Unary(s::Unary::Not, x) if self.module.operator("!").is_none() => {
                let c = self.condition(x, d + 1)?;
                return self.joined("not", &[&c], Shape::Not(Box::new(c.clone())));
            }
            X::Binary(op @ (Binary::And | Binary::Or), x, y) if self.module.designated(&op).is_none() => {
                let (x, y) = (self.condition(x, d + 1)?, self.condition(y, d + 1)?);
                let parts = (Box::new(x.clone()), Box::new(y.clone()));
                return if op == Binary::And { self.joined("and", &[&x, &y], Shape::And(parts.0, parts.1)) }
                    else { self.joined("or", &[&x, &y], Shape::Or(parts.0, parts.1)) };
            }
            _ => {}
        }
        let (x, ty) = self.infer(i, d + 1)?;
        self.tested(x, ty, d)
    }

    pub(super) fn tested(&mut self, x: E, ty: E, d: usize) -> Result<Condition> {
        let found = self.a.whnf(self.module, ty, d)?;
        let claim = match self.a.get(found) {
            // A negation, written `¬P` or `x != y`.
            Sort(_) if let shown = self.a.whnf(self.module, x, d)? && let Pi(p, never) = self.a.get(shown)
                && !self.a.depends_on(never, 0, d)?
                && let never = self.a.whnf(self.module, never, d)? && matches!(self.a.get(never), Empty(_)) => {
                let c = self.tested(p, ty, d + 1)?;
                return self.joined("not", &[&c], Shape::Not(Box::new(c.clone())));
            }
            Sort(_) => x,
            // A number is true when it is positive.
            Nat => {
                let zero = self.a.put(Zero)?;
                let lt = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[3];
                let lt = self.a.put(Global(lt, 0))?;
                self.a.apply(lt, &[zero, x])?
            }
            _ => {
                self.state_shape(found, false)?;
                return Ok(Condition { bit: x, bool: found, shape: Shape::Bit, claim: None });
            }
        };
        let (_, goal) = self.decided((claim, claim))?;
        let decision = self.algebra_instance(goal).map_err(|e| {
            if e.is_resource_error() { return e }
            let claim = self.format_local(claim, self.ctx.len());
            tactics::err(format!("this proposition has no `Decide` instance, so it can't be tested: {claim}"))
        })?;
        let (mut bit, bool) = self.project(decision, goal, "bit")?;
        let bool = self.a.whnf(self.module, bool, d)?;
        // Show the comparison that an instance uses, not the way to it.
        let built = self.a.whnf(self.module, decision, d)?;
        if let (Global(id, _), fields) = self.a.head_args(built) && self.module.built_by(id).is_some()
            && let [.., _, found, _] = fields[..] { bit = found }
        Ok(Condition { bit, bool, shape: Shape::Claim, claim: Some((claim, decision)) })
    }

    /// `!`, `&&` and `||` as the operations of `Bool`.
    pub(super) fn bits(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        if let Some(found) = self.tested_bit(i, None, d)? { return Ok(found) }
        let (name, parts) = match self.ast[i].kind {
            X::Unary(_, x) => ("Bool::not", vec![x]),
            X::Binary(op, x, y) => (if op == Binary::And { "Bool::and" } else { "Bool::or" }, vec![x, y]),
            _ => return Err("unsupported expression".into()),
        };
        let given = parts.into_iter().map(|x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
        self.known_call(BOOL, name, &given)
    }

    /// What an arm knows, given a proof `h` that the condition held or didn't.
    pub(super) fn facts(&mut self, c: &Condition, yes: bool, h: (E, E), out: &mut Vec<(E, E)>) -> Result<()> {
        match (&c.shape, yes) {
            (Shape::Bit, false) => {
                let fact = self.known_call(HOME, "Condition::is_false", &[(c.bit, c.bool), h])?;
                out.push(fact);
            }
            (Shape::Bit | Shape::Claim, _) => out.push(h),
            (Shape::Not(x), true) => self.facts(x, false, h, out)?,
            (Shape::Not(x), false) => {
                let claim = self.claim(x)?;
                let decision = self.decided(claim)?;
                let h = self.known_call(HOME, "Condition::not_not", &[decision, h])?;
                self.facts(x, true, h, out)?;
            }
            (Shape::And(x, y), true) => {
                let l = self.known_call(HOME, "Condition::left", &[h])?;
                self.facts(x, true, l, out)?;
                let r = self.known_call(HOME, "Condition::right", &[h])?;
                self.facts(y, true, r, out)?;
            }
            (Shape::Or(x, y), false) => {
                let l = self.known_call(HOME, "Condition::not_left", &[h])?;
                self.facts(x, false, l, out)?;
                let r = self.known_call(HOME, "Condition::not_right", &[h])?;
                self.facts(y, false, r, out)?;
            }
            // One part decided it, and which is not known.
            (Shape::And(x, _), false) => {
                let claim = self.claim(x)?;
                let decision = self.decided(claim)?;
                let fact = self.known_call(HOME, "Condition::not_both", &[decision, h])?;
                out.push(fact);
            }
            (Shape::Or(..), true) => out.push(h),
        }
        Ok(())
    }

    pub(super) fn lifted(&mut self, c: &Condition, by: u32) -> Result<Condition> {
        let mut pair = |x: &Condition, y: &Condition| -> Result<_> {
            Ok((Box::new(self.lifted(x, by)?), Box::new(self.lifted(y, by)?)))
        };
        let shape = match &c.shape {
            Shape::Bit => Shape::Bit,
            Shape::Claim => Shape::Claim,
            Shape::Not(x) => Shape::Not(Box::new(self.lifted(x, by)?)),
            Shape::And(x, y) => { let (x, y) = pair(x, y)?; Shape::And(x, y) }
            Shape::Or(x, y) => { let (x, y) = pair(x, y)?; Shape::Or(x, y) }
        };
        let claim = if let Some((p, d)) = c.claim { Some((self.a.shift(p, by)?, self.a.shift(d, by)?)) } else { None };
        Ok(Condition { bit: self.a.shift(c.bit, by)?, bool: self.a.shift(c.bool, by)?, shape, claim })
    }

    /// Elaborate with facts in scope, and give the result in terms of their
    /// proofs. A fact is a binder, so that tactics and `match` can see it.
    pub(super) fn assuming(&mut self, facts: &[(E, E)], name: Option<SymId>,
        body: impl FnOnce(&mut Self) -> Result<E>) -> Result<E>
    {
        self.assuming_all(facts, name, |el| body(el).map(|x| [x])).map(|[x]| x)
    }

    pub(super) fn assuming_all<const N: usize>(&mut self, facts: &[(E, E)], name: Option<SymId>,
        body: impl FnOnce(&mut Self) -> Result<[E; N]>) -> Result<[E; N]>
    {
        let (start, known) = (self.ctx.len(), self.facts.len());
        for (i, &(_, ty)) in facts.iter().enumerate() {
            let ty = self.a.shift(ty, i as u32)?;
            self.facts.push(self.ctx.len());
            self.ctx.push((name.filter(|_| i == 0), ty));
        }
        let mut xs = body(self)?;
        for x in &mut xs {
            *x = self.a.zonk(*x)?;
            // An open hole can still turn out to use a fact.
            let open = self.a.unsolved(*x)? != 0;
            for (i, &(proof, _)) in facts.iter().enumerate().rev() {
                let (_, dom) = self.ctx[start + i];
                let proof = self.a.shift(proof, i as u32)?;
                *x = if open {
                    let f = self.a.put(Lam(dom, *x))?;
                    self.a.put(App(f, proof))?
                } else { self.a.sub(*x, proof)? };
            }
        }
        self.ctx.truncate(start);
        self.facts.truncate(known);
        Ok(xs)
    }

    /// One arm, under a proof that the bit has this value.
    fn arm(&mut self, c: &Condition, yes: bool, name: Option<SymId>, goal: E,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>) -> Result<E>
    {
        let says = self.says(c, yes)?;
        let level = self.ctx.len();
        self.ctx.push((None, says));
        let c = self.lifted(c, 1)?;
        let e = (self.a.put(Var(0))?, self.a.shift(says, 1)?);
        let mut facts = vec![];
        if matches!(c.shape, Shape::Bit) {
            facts.push(e);
            if let Some(m) = self.measured {
                let m = self.a.shift(m.measure, (self.ctx.len() - m.header.params.len()) as u32)?;
                facts.extend(self.positive_measure(&c, yes, e, m)?);
            }
        } else {
            let claim = self.claim(&c)?;
            let decision = self.decided(claim)?;
            let h = self.known_call(HOME, if yes { "Condition::yes" } else { "Condition::no" }, &[decision, e])?;
            if name.is_some() { facts.push(h) }
            self.facts(&c, yes, h, &mut facts)?;
        }
        let lift = 1 + facts.len() as u32;
        let goal = self.a.shift(goal, lift)?;
        let x = self.assuming(&facts, name, |el| body(el, yes, goal))?;
        self.ctx.truncate(level);
        Ok(x)
    }

    /// One arm under a binder for its proof about the bit. An arm that needs
    /// no facts is elaborated outside it.
    fn side(&mut self, c: &Condition, yes: bool, wants: bool, name: Option<SymId>, goal: E,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>) -> Result<E>
    {
        if wants || name.is_some() { return self.arm(c, yes, name, goal, body) }
        let x = body(self, yes, goal)?;
        self.a.shift(x, 1)
    }

    /// Choose between two arms, elaborated by `body`.
    pub(super) fn choose(&mut self, c: &Condition, goal: E, arms: [Index; 2], name: Option<SymId>,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>, d: usize) -> Result<E>
    {
        let [yes, no] = arms.map(|i| self.wants_facts(i));
        let yes = self.side(c, true, yes, name, goal, body)?;
        let no = self.side(c, false, no, name, goal, body)?;
        self.chosen(c, goal, [yes, no], d)
    }

    pub(super) fn conditional(&mut self, (cond, name, yes, no): (Index, Option<s::Name>, Index, Index),
        expected: Option<E>, d: usize) -> Result<(E, E)>
    {
        let c = self.condition(cond, d)?;
        let name = name.map(|n| n.kind);
        let arm = |i| move |el: &mut Self, _: bool, goal: E| el.check(i, goal, d);
        if let Some(goal) = expected {
            let x = self.choose(&c, goal, [yes, no], name, &mut |el, b, goal| arm(if b { yes } else { no })(el, b, goal), d)?;
            return Ok((x, goal));
        }
        // The first arm gives the type, which can't mention its facts.
        let outer = self.ctx.len();
        let mut goal = None;
        let wants = self.wants_facts(yes);
        let first = self.side(&c, true, wants, name, E::NAT, &mut |el, _, _| {
            let (x, t) = el.infer(yes, d)?;
            let mut t = el.a.zonk(t)?;
            for _ in outer..el.ctx.len() {
                ensure(!el.a.depends_on(t, 0, d)?, "the type of this `if` depends on its condition. Give it a type")?;
                t = el.a.sub(t, E::NAT)?;
            }
            goal = Some(t);
            Ok(x)
        })?;
        let goal = goal.unwrap();
        let wants = self.wants_facts(no);
        let second = self.side(&c, false, wants, name, goal, &mut arm(no))?;
        let goal = self.a.zonk(goal)?;
        Ok((self.chosen(&c, goal, [first, second], d)?, goal))
    }

    /// The choice itself, on arms under their proofs. If no arm uses its
    /// proof the term is a plain choice on the bit.
    pub(super) fn chosen(&mut self, c: &Condition, goal: E, mut arms: [E; 2], d: usize) -> Result<E> {
        self.choices.push((self.ctx.iter().map(|x| x.1).collect(), c.clone()));
        let used = self.a.depends_on(arms[0], 0, d)? || self.a.depends_on(arms[1], 0, d)?;
        let shape = self.state_shape(c.bool, false)?;
        if !used {
            let unit = self.a.put(Triv(0))?;
            for x in &mut arms { *x = self.a.sub(*x, unit)?; }
            let elim = self.state_elim(c.bool, goal, d)?;
            return self.a.apply(elim, &if shape.base_first { [arms[1], arms[0], c.bit] } else { [arms[0], arms[1], c.bit] });
        }
        for (x, yes) in arms.iter_mut().zip([true, false]) {
            let says = self.says(c, yes)?;
            *x = self.a.put(Lam(says, *x))?;
        }
        // Under the compared bit.
        let [bit, bool] = [self.a.shift(c.bit, 1)?, self.a.shift(c.bool, 1)?];
        let v = self.a.put(Var(0))?;
        let says = self.a.put(Id(bool, bit, v))?;
        let result = self.a.shift(goal, 2)?;
        let motive = self.a.put(Pi(says, result))?;
        let level = self.carrier_level(goal, d)?;
        let elim = self.state_elim_over(c.bool, motive, level)?;
        let refl = self.a.put(Refl(c.bool, c.bit))?;
        self.a.apply(elim, &if shape.base_first { [arms[1], arms[0], c.bit, refl] } else { [arms[0], arms[1], c.bit, refl] })
    }

    /// Prove that a measure went down. Where the new measure comes from an
    /// `if`, prove it for each arm, with what the condition says there.
    pub(super) fn decrease(&mut self, goal: E, d: usize) -> Result<E> { self.decrease_in(goal, 6, d) }

    fn decrease_in(&mut self, goal: E, splits: usize, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let goal = self.a.zonk(goal)?;
        let Some(c) = (if splits == 0 { None } else { self.choice_in(goal)? }) else { return self.by_call("omega", &[], goal, d) };
        let outer = self.ctx.len();
        let mut arms = [E::NAT; 2];
        for (x, yes) in arms.iter_mut().zip([true, false]) {
            let says = self.says(&c, yes)?;
            let proof = self.arm(&c, yes, None, goal, &mut |el, yes, goal| {
                let by = (el.ctx.len() - outer) as u32;
                let bit = el.a.shift(c.bit, by)?;
                let e = el.a.put(Var(by - 1))?;
                let first = el.state_shape(c.bool, false)?.base_first;
                let goal = el.chose(goal, bit, &mut |el, arms, rest| {
                    let mut x = arms[usize::from(yes == first)];
                    if rest { x = el.a.put(App(x, e))? }
                    el.a.beta(x)
                }, d)?;
                el.decrease_in(goal, splits - 1, d + 1)
            })?;
            *x = self.a.put(Lam(says, proof))?;
        }
        // The goal for a bit `b` and a proof that it is the condition's.
        let [bit, bool] = [self.a.shift(c.bit, 1)?, self.a.shift(c.bool, 1)?];
        let v = self.a.put(Var(0))?;
        let says = self.a.put(Id(bool, bit, v))?;
        let (inside, bit) = (self.a.shift(goal, 2)?, self.a.shift(bit, 1)?);
        let (b, e) = (self.a.put(Var(1))?, self.a.put(Var(0))?);
        let shape = self.state_shape(c.bool, false)?;
        let result = self.replaced(inside, bit, &mut |el, elim, rest| {
            let x = el.a.put(App(elim, b))?;
            if rest { el.a.put(App(x, e)) } else { Ok(x) }
        }, d)?;
        let motive = self.a.put(Pi(says, result))?;
        let level = self.carrier_level(goal, d)?;
        let elim = self.state_elim_over(c.bool, motive, level)?;
        let refl = self.a.put(Refl(c.bool, c.bit))?;
        self.a.apply(elim, &if shape.base_first { [arms[1], arms[0], c.bit, refl] } else { [arms[0], arms[1], c.bit, refl] })
    }

    /// The outermost condition that a term chooses by.
    fn choice_in(&mut self, x: E) -> Result<Option<Condition>> {
        let mut bits = vec![];
        let (mut todo, mut seen) = (vec![x], heather_k1::hash::HashSet::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            match self.a.get(x) {
                Lam(..) | Pi(..) | Sigma(..) => {}
                node => {
                    if let App(_, bit) = node { bits.push(bit) }
                    todo.extend(node.children());
                }
            }
        }
        for i in (0..self.choices.len()).rev() {
            let (ctx, c) = &self.choices[i];
            if ctx.len() > self.ctx.len() || !ctx.iter().zip(self.ctx.iter()).all(|(a, b)| *a == b.1) { continue }
            let (by, c) = ((self.ctx.len() - ctx.len()) as u32, c.clone());
            let bit = self.a.shift(c.bit, by)?;
            for &x in &bits { if self.a.alike(x, bit)? { return self.lifted(&c, by).map(Some) } }
        }
        Ok(None)
    }

    /// Put another term for each choice by this bit, given its two arms.
    fn chose(&mut self, x: E, bit: E, with: &mut dyn FnMut(&mut Self, [E; 2], bool) -> Result<E>, d: usize) -> Result<E> {
        self.replaced(x, bit, &mut |el, elim, rest| {
            let App(f, second) = el.a.get(elim) else { return Err("expected a choice".into()) };
            let App(_, first) = el.a.get(f) else { return Err("expected a choice".into()) };
            with(el, [first, second], rest)
        }, d)
    }

    /// Put another term for each eliminator applied to this bit. The flag
    /// says whether it is also applied to `Refl()`, for arms with facts.
    fn replaced(&mut self, x: E, bit: E, with: &mut dyn FnMut(&mut Self, E, bool) -> Result<E>, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let node = self.a.get(x);
        match node {
            Lam(..) | Pi(..) | Sigma(..) => return Ok(x),
            App(f, refl) if let App(f, b) = self.a.get(f) && matches!(self.a.get(refl), Refl(..)) && self.a.alike(b, bit)? => return with(self, f, true),
            App(f, b) if self.a.alike(b, bit)? => return with(self, f, false),
            _ => {}
        }
        let node = node.map(|child, _| self.replaced(child, bit, with, d + 1))?;
        Ok(match node {
            Fst(p) if let Pair(_, a, _) = self.a.get(p) => a,
            Snd(p) if let Pair(_, _, b) = self.a.get(p) => b,
            node => self.a.put(node)?,
        })
    }

    /// A `Bool` that is no comparison can still bound a measure: where the
    /// measure is zero it has the other value, so here it is positive.
    pub(super) fn positive_measure(&mut self, c: &Condition, yes: bool, e: (E, E), m: E) -> Result<Option<(E, E)>> {
        let name = if yes { "Condition::positive_if" } else { "Condition::positive_unless" };
        if self.module.library(HOME, name).is_none() { return Ok(None) }
        let family = self.a.abstract_vars(c.bit, &[m])?;
        if !self.a.depends_on(family, 0, 0)? { return Ok(None) }
        let zero = self.a.put(Zero)?;
        let at_zero = self.a.sub(family, zero)?;
        let at_zero = self.a.whnf(self.module, at_zero, 0)?;
        let other = self.truth(c.bool, !yes)?;
        if !self.a.alike(at_zero, other)? { return Ok(None) }
        let refl = self.a.put(Refl(c.bool, other))?;
        let same = self.a.put(Id(c.bool, other, other))?;
        let function = self.a.shift(c.bool, 1)?;
        let function = self.a.put(Pi(E::NAT, function))?;
        let family = self.a.put(Lam(E::NAT, family))?;
        self.known_call(HOME, name, &[(family, function), (m, E::NAT), (refl, same), e]).map(Some)
    }
}
