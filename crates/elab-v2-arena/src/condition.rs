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
                "Nat_le_decide", "Nat_eq_decide"][..]),
            (&["!", "!="], &["Bool::not", "Condition::not", "Condition::not_not"]),
            (&["&&"], &["Bool::and", "Condition::and", "Condition::left", "Condition::right", "Condition::not_both", "Or"]),
            (&["||"], &["Or", "Bool::or", "Condition::or", "Condition::not_left", "Condition::not_right"]),
            (&["-"], &["sub"]),
        ].into_iter().filter(move |(tokens, _)| tokens.iter().any(|t| has(t))).flat_map(|(_, names)| names.iter().copied())
    }
}

/// The expressions and statements directly inside an expression.
fn parts(ast: &s::Ast<'_>, i: Index, out: &mut Vec<Index>, loops: &mut Vec<s::StmtId>) {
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
                match ast[id].kind {
                    s::Stmt::Bind { value, .. } => out.push(value),
                    s::Stmt::Assign(a, b) => out.extend([a, b]),
                    s::Stmt::While(a, b) => { loops.push(id); out.extend([a, b]) }
                    s::Stmt::For { iter, body, .. } => { loops.push(id); out.extend([iter, body]) }
                    s::Stmt::Return(x) => out.extend(x),
                    s::Stmt::Eval(x) => out.push(x),
                }
            }
            out.extend(tail);
        }
        X::Path(_) | X::Nat(_) | X::Str(_) | X::Hole(_) | X::InferredSort | X::Sort(_) => {}
    }
}

/// The loops written in an expression, inner ones before the one around them.
pub(super) fn loops(ast: &s::Ast<'_>, body: Index) -> Vec<s::StmtId> {
    let (mut todo, mut found) = (vec![body], vec![]);
    while let Some(i) = todo.pop() { parts(ast, i, &mut todo, &mut found); }
    // The parser stores a statement after those inside it.
    found.sort_unstable_by_key(|id| id.0);
    found
}

impl Elab<'_, '_> {
    /// Whether an arm contains a proof to find, which could use its facts.
    pub(super) fn wants_facts(&self, arm: Index) -> bool {
        let (mut todo, mut loops) = (vec![arm], vec![]);
        while let Some(i) = todo.pop() {
            if matches!(self.ast[i].kind, X::By(_) | X::Hole(_)) || self.unbound_tactic(i).is_some() { return true }
            if let (X::Path(p), Some(m)) = (&self.ast[i].kind, self.measured)
                && let [name] = p.as_slice() && name.kind == m.header.name.kind { return true }
            parts(self.ast, i, &mut todo, &mut loops);
            if !loops.is_empty() { return true }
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
            let arg = if modes.is_none_or(|m| m[i].mode == Mode::Explicit) {
                let &(value, ty) = given.next().unwrap();
                self.a.attempt(self.module, ty, dom, true)?;
                value
            } else { self.a.fresh(self.ctx, dom)? };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(cod, arg)?;
        }
        Ok((self.a.zonk(x)?, self.a.zonk(t)?))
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

    fn decided(&mut self, (claim, d): (E, E)) -> Result<(E, E)> {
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

    fn tested(&mut self, x: E, ty: E, d: usize) -> Result<Condition> {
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
        let (name, parts) = match self.ast[i].kind {
            X::Unary(_, x) => ("Bool::not", vec![x]),
            X::Binary(op, x, y) => (if op == Binary::And { "Bool::and" } else { "Bool::or" }, vec![x, y]),
            _ => return Err("unsupported expression".into()),
        };
        let given = parts.into_iter().map(|x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
        self.known_call(BOOL, name, &given)
    }

    /// What an arm knows, given a proof `h` that the condition held or didn't.
    fn facts(&mut self, c: &Condition, yes: bool, h: (E, E), out: &mut Vec<(E, E)>) -> Result<()> {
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

    fn lifted(&mut self, c: &Condition, by: u32) -> Result<Condition> {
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
        let (start, known) = (self.ctx.len(), self.facts.len());
        for (i, &(_, ty)) in facts.iter().enumerate() {
            let ty = self.a.shift(ty, i as u32)?;
            self.facts.push(self.ctx.len());
            self.ctx.push((name.filter(|_| i == 0), ty));
        }
        let mut x = body(self)?;
        x = self.a.zonk(x)?;
        // An open hole can still turn out to use a fact.
        let open = self.a.unsolved(x)? != 0;
        for (i, &(proof, _)) in facts.iter().enumerate().rev() {
            let (_, dom) = self.ctx[start + i];
            let proof = self.a.shift(proof, i as u32)?;
            x = if open {
                let f = self.a.put(Lam(dom, x))?;
                self.a.put(App(f, proof))?
            } else { self.a.sub(x, proof)? };
        }
        self.ctx.truncate(start);
        self.facts.truncate(known);
        Ok(x)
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
            facts.extend(self.positive_measure(&c, yes, e)?);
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
    fn chosen(&mut self, c: &Condition, goal: E, mut arms: [E; 2], d: usize) -> Result<E> {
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

    /// A `Bool` that is no comparison can still bound a measure: where the
    /// measure is zero it has the other value, so here it is positive.
    fn positive_measure(&mut self, c: &Condition, yes: bool, e: (E, E)) -> Result<Option<(E, E)>> {
        let name = if yes { "Condition::positive_if" } else { "Condition::positive_unless" };
        let Some(m) = self.measured else { return Ok(None) };
        if self.module.library(HOME, name).is_none() { return Ok(None) }
        let m = self.a.shift(m.measure, (self.ctx.len() - m.header.params.len()) as u32)?;
        let family = self.a.abstract_vars(c.bit, &[m])?;
        if !self.a.depends_on(family, 0, 0)? { return Ok(None) }
        let zero = self.a.put(Zero)?;
        let at_zero = self.a.sub(family, zero)?;
        let at_zero = self.a.whnf(self.module, at_zero, 0)?;
        let other = self.truth(c.bool, !yes)?;
        if at_zero != other { return Ok(None) }
        let refl = self.a.put(Refl(c.bool, other))?;
        let same = self.a.put(Id(c.bool, other, other))?;
        let function = self.a.shift(c.bool, 1)?;
        let function = self.a.put(Pi(E::NAT, function))?;
        let family = self.a.put(Lam(E::NAT, family))?;
        self.known_call(HOME, name, &[(family, function), (m, E::NAT), (refl, same), e]).map(Some)
    }
}
