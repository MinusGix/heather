//! The condition of an `if` or `while`. It is a `Bool`, or a proposition with
//! a `Decide` instance, or several of these joined by `!`, `&&` and `||`.
//! Each arm can use what the condition told: the proposition or its negation,
//! taken apart where it is a compound.
use super::*;
use super::print::with_bound;

const HOME: &str = "std::core::condition";
pub(super) const BOOL: &str = "std::core::bool";

#[derive(Clone)]
enum Shape {
    /// A `Bool`, which claims that it is `true`.
    Bit,
    /// A proposition decided by an instance.
    Claim,
    Not(Box<Condition>),
    And(Box<Condition>, Box<Condition>),
    Or(Box<Condition>, Box<Condition>),
    /// `a && b` (or `a || b`, if false) where `b` uses what `a` says when it is
    /// true (false). `b` is under a proof that `a`'s bit has that value.
    Then(Box<Condition>, Box<Condition>, bool),
}

/// What a value of type `ty` becomes in a goal. `same` proves that they are equal.
#[derive(Clone, Copy)]
pub(super) struct Change { pub ty: E, pub new: E, pub same: E }

/// A test as written, or the end of a scope in which some tests occurred.
/// Only a later proof that looks for a test needs its outer form.
pub(super) enum Choice {
    Test(Box<[E]>, Condition),
    Supplied { first: usize, start: usize, proofs: Box<[E]> },
}

impl Condition {
    pub(super) fn is_bit(&self) -> bool { matches!(self.shape, Shape::Bit) }

    /// The computed answer, and its type.
    pub(super) fn answer(&self) -> (E, E) { (self.bit, self.bool) }
}

#[derive(Clone)]
pub(super) struct Condition {
    /// The computed answer, and its type.
    pub(super) bit: E,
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
            (&["&&"], &["Condition::also", "Condition::also_left", "Condition::also_right", "Condition::is_false"]),
            (&["||"], &["Condition::unless", "Condition::unless_left", "Condition::unless_right", "Condition::is_false"]),
            (&["while", "for"], &["Loop::run", "Pair::mk", "Pair::Named", "Loop::KeptState", "Loop::KeptState::mk", "And", "And::mk", "Nat::max", "Nat::min"]),
            (&["while"], &["sub"]),
            (&["while"], &["Loop::repeat", "Loop::repeat_unfold", "Loop::repeat_next", "Loop::repeat_rule", "Condition::positive_if", "Condition::positive_unless"]),
            (&["mut"], &["Pair", "Pair::mk", "Pair::Named"]),
            (&["?", "return", "break", "continue"], &["Leaving", "Leaving::then", "Lower", "Lower::mk", "Loop::repeat_until", "Loop::repeat_until_unfold", "Loop::repeat_until_next",
                "Loop::count_until", "Loop::count_until_unfold", "Loop::count_until_next", "Loop::count_by_until", "Loop::count_by_until_unfold", "Loop::count_by_until_next", "Loop::each_until", "Loop::each_until_unfold"]),
            (&["for"], &["Loop::count", "Loop::count_unfold", "Loop::count_next", "Loop::count_by", "Loop::count_by_unfold", "Loop::count_by_next", "Operator::Count", "Nat::le_decide", "Loop::each", "Loop::each_unfold", "List", "Operator::Source", "coming", "ended"]),
            (&["!", "!="], &["Bool::not", "Condition::not", "Condition::not_not"]),
            (&["&&"], &["Bool::and", "Condition::and", "Condition::left", "Condition::right", "Condition::not_both", "Or"]),
            (&["||"], &["Or", "Bool::or", "Condition::or", "Condition::not_left", "Condition::not_right"]),
            (&["-"], &["sub"]),
        ].into_iter().filter(move |(tokens, _)| tokens.iter().any(|t| has(t))).flat_map(|(_, names)| names.iter().copied())
    }

    /// The other library names that this crate looks up by text. Without one of
    /// them, what it is for stops working or `omega` finds less, in silence.
    pub fn library_names() -> impl Iterator<Item = String> {
        let classes = operators::OPERATORS.iter().map(|o| o.1).chain(["Literal", "Position", "Index", "Store", "Count"]);
        classes.map(|class| format!("Operator::{class}")).chain([
            "Bool", "And", "Or", "Exists", "Not", "sub", "div", "mod", "pow", "le_of_leb",
            "Nat::large_power", "Nat::power_gap", "Nat::power_value",
            "BitVec::to_nat", "BitVec::of_nat", "BitVec::literal_value", "Int::Le", "Rat::Same",
            "Condition::not_left", "Condition::not_right", "Condition::not_both", "Condition::not_not",
            "Nat::le_decide", "Nat::eq_decide", "Decide::not_dec", "Decide::and_dec", "Decide::or_dec",
        ].map(str::to_owned))
    }

    /// Library names used only by `omega`'s `Bool`/`Decide` reflection pass.
    pub fn omega_bool_names() -> impl Iterator<Item = &'static str> {
        [
            "Eq::symm", "Nat::le_bool", "Nat::eq_bool", "le_decb", "eq_dec", "leb_reflects", "same_reflects",
            "Condition::also", "Condition::unless",
            "Condition::also_left", "Condition::also_right", "Condition::also_yes",
            "Condition::unless_left", "Condition::unless_right",
            "Decide", "Decide::bool_dec", "Decide::eq_dec",
            "Bool::IsTrue", "Bool::not", "Bool::and", "Bool::or", "Bool::is_true_of_eq",
            "impossible_ft", "impossible_tf", "eq_true_of_is_true", "eq_false_of_not_is_true",
            "Decide::bit_true", "Decide::bit_false", "Decide::bit_of", "Decide::bit_of_not",
            "Bool::and_true_split", "Bool::and_true_of", "Bool::and_false_split",
            "Bool::or_true_split", "Bool::or_false_split", "Bool::or_false_of",
            "Bool::not_true_split", "Bool::not_false_split", "Bool::eq_false_of_not_true",
        ].into_iter()
    }

    /// Syntactic head of a `Decide` instance's `.bit` field:
    /// - `Some(Some(id))`: definitely `Global(id)`
    /// - `Some(None)`: cannot match a global head in `decided_by` (e.g. a bare `Var` or blocked recursor)
    /// - `None`: unresolved helper, try dynamically
    pub(super) fn decide_bit_head(&self, mut id: u32, decide_mk: u32) -> Option<Option<u32>> {
        use k1_arena::Tag as T;
        let db = self.db.borrow();
        let spine = |mut x: k1_arena::ExprId| {
            let mut args = vec![];
            while let Some(n) = db.view(x) && n.tag == T::App {
                let mut kids = n.children();
                let (f, a) = (kids.next().unwrap(), kids.next().unwrap());
                args.push(a);
                x = f;
            }
            args.reverse();
            (x, args)
        };
        for step in 0..4 {
            let Some(&Some(mut body)) = self.definitions.get(id as usize) else { return Some(None) };
            while let Some(n) = db.view(body) && n.tag == T::Lam {
                body = n.children().nth(1)?;
            }
            let (head, args) = spine(body);
            let n = db.view(head)?;
            if n.tag == T::Const {
                let head_id = n.operands[0];
                if head_id == decide_mk {
                    let &[.., own, _] = args.as_slice() else { return Some(None) };
                    let (own_head, _) = spine(own);
                    let own_n = db.view(own_head)?;
                    return if own_n.tag == T::Const {
                        Some(Some(own_n.operands[0]))
                    } else if step == 0 {
                        Some(None)
                    } else {
                        None
                    }
                }
                if self.recursors.contains_key(&head_id) { return Some(None) }
                if self.definitions.get(head_id as usize).is_some_and(Option::is_some) {
                    id = head_id;
                    continue
                }
            }
            if matches!(n.tag, T::ElimNat | T::ElimEmpty | T::ElimSEmpty | T::Var) { return Some(None) }
            return None
        }
        None
    }

    /// Cheap syntactic check before importing a `Bool` term into the arena to search `Decide` instances.
    pub(super) fn may_classify_bit(&self, head_id: u32) -> bool {
        let Some(class) = self.library(BOOL, "Decide") else { return false };
        if self.observations.contains_key(&head_id) { return true }
        if self.modes.get(&head_id).is_some_and(|ms| ms.iter().any(|p| p.mode == Mode::Inst)) { return true }
        let decide_mk = self.families.get(&class).map(|f| f.first_ctor);
        let key = vec![instance::Head::Global(class), instance::Head::Any];
        self.instances.candidates(key).map(|x| x.0).filter(|&id| self.knows(id)).any(|id| {
            decide_mk.and_then(|mk| self.decide_bit_head(id, mk)).is_none_or(|h| h == Some(head_id))
        })
    }
}

/// The expressions directly inside an expression, and its statements.
pub(super) fn parts(ast: &s::Ast<'_>, i: Index, out: &mut Vec<Index>, stmts: &mut Vec<s::StmtId>) {
    match &ast[i].kind {
        X::Group(x) | X::Unary(_, x) | X::Project(x, _) | X::Try(x) | X::By(x) | X::Lambda(_, x) | X::Within(x) => out.push(*x),
        X::Binary(_, a, b) => out.extend([*a, *b]),
        X::Tuple(xs) => out.extend(xs),
        X::Format(values, _) => out.extend(values.iter().map(|v| v.1)),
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
                let mut cur = id;
                loop {
                    stmts.push(cur);
                    out.extend(decreases::loop_measure(ast, cur));
                    match ast[cur].kind {
                        s::Stmt::Bind { value, .. } => { out.push(value); break }
                        s::Stmt::Assign(a, b) => { out.extend([a, b]); break }
                        s::Stmt::While(a, b) => { out.extend([a, b]); break }
                        s::Stmt::For { iter, body, .. } => { out.extend([iter, body]); break }
                        s::Stmt::Return(x) => { out.extend(x); break }
                        s::Stmt::Defer(inner) => { cur = inner; }
                        s::Stmt::Eval(x) => { out.push(x); break }
                    }
                }
            }
            out.extend(tail);
        }
        X::Path(_) | X::Nat(_) | X::Str(_) | X::Hole(_) | X::InferredSort | X::Ranged(_) | X::Known(_) | X::Sort(_) => {}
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
    /// What a test `x: t` says where a proposition is expected: `g.edge(a, b)`
    /// stands for `g.edge(a, b) = true`. The logical signs are the ones for
    /// propositions there, so that there is one way to say "both".
    pub(super) fn as_claim(&mut self, i: Index, x: E, t: E, d: usize) -> Result<Option<E>> {
        let Some(bool) = self.module.library(BOOL, "Bool") else { return Ok(None) };
        let t = self.a.whnf(self.module, t, d)?;
        if !matches!(self.a.get(t), Global(id, _) if id == bool) { return Ok(None) }
        let mut at = i;
        while let X::Group(x) = self.ast[at].kind { at = x }
        let signs = match self.ast[at].kind {
            X::Binary(s::Binary::And, ..) => Some(("&&", "∧")),
            X::Binary(s::Binary::Or, ..) => Some(("||", "∨")),
            X::Unary(s::Unary::Not, _) => Some(("!", "¬")),
            _ => None,
        };
        if let Some((test, claim)) = signs {
            return Err(tactics::err(format!("a proposition is expected here, and `{test}` is for tests. Write `{claim}`")).at(self.ast[at].span))
        }
        let yes = self.truth(t, true)?;
        self.a.put(Id(t, x, yes)).map(Some)
    }

    /// The other way round: `∧` and `∨` where a test is expected.
    pub(super) fn refuse_claim(&self, mut i: Index, expected: E) -> Result<()> {
        if !matches!(self.a.get(expected), Global(id, _) if self.module.library(BOOL, "Bool") == Some(id)) { return Ok(()) }
        while let X::Group(x) = self.ast[i].kind { i = x }
        let (claim, test) = match self.ast[i].kind {
            X::Binary(s::Binary::Conj, ..) => ("∧", "&&"),
            X::Binary(s::Binary::Disj, ..) => ("∨", "||"),
            _ => return Ok(()),
        };
        Err(tactics::err(format!("a test is expected here, and `{claim}` is for propositions. Write `{test}`")).at(self.ast[i].span))
    }

    /// Whether an arm contains a proof to find, which could use its facts.
    pub(super) fn wants_facts(&self, arm: Index) -> bool {
        let (mut todo, mut stmts) = (vec![arm], vec![]);
        while let Some(i) = todo.pop() {
            if matches!(self.ast[i].kind, X::By(_) | X::Hole(_)) || self.unbound_tactic(i).is_some() || self.element(i).is_some() { return true }
            if let X::Path(p) = &self.ast[i].kind && self.measured.is_some() && self.called(p).is_some() { return true }
            if self.has_own_tactic(i) { return true }
            parts(self.ast, i, &mut todo, &mut stmts);
            if stmts.iter().any(|&id| matches!(self.ast[id].kind, s::Stmt::While(..))) { return true }
        }
        false
    }

    /// Whether this can be a function that finds a proof itself, as with
    /// `h: i < n := by omega`. What a method is about isn't known yet.
    fn has_own_tactic(&self, i: Index) -> bool {
        match &self.ast[i].kind {
            X::Path(p) if self.local(p[0].kind).is_none() && !self.is_own(p) => {
                let name = p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                let tactics = self.module.lookup(&name).and_then(|id| self.module.defaults.get(&id));
                tactics.is_some_and(|ps| ps.iter().any(|p| p.tactic.is_some()))
            }
            X::Call(h, _) => matches!(self.ast[*h].kind, X::Project(..)),
            _ => false,
        }
    }

    /// A declaration of the library that a language form stands for. A file
    /// checked without module boundaries can declare it itself.
    pub(super) fn library(&self, home: &str, name: &str) -> Result<u32> {
        self.module.library(home, name)
            .ok_or_else(|| tactics::err(format!("this needs `{name}` from `{home}`. Add `import std::core;`")))
    }

    /// Apply a library declaration to its explicit arguments.
    pub(super) fn known_call(&mut self, home: &str, name: &str, given: &[(E, E)]) -> Result<(E, E)> {
        self.library_call_with(home, name, given, &[], false)
    }

    /// Apply a library declaration to its explicit arguments and named implicit arguments.
    pub(super) fn known_call_named(&mut self, home: &str, name: &str, given: &[(E, E)], named: &[(&str, (E, E))]) -> Result<(E, E)> {
        self.library_call_with(home, name, given, named, false)
    }

    /// The same. With `all`, the other arguments are given too.
    pub(super) fn library_call(&mut self, home: &str, name: &str, given: &[(E, E)], all: bool) -> Result<(E, E)> {
        self.library_call_with(home, name, given, &[], all)
    }

    fn library_call_with(&mut self, home: &str, name: &str, given: &[(E, E)], named: &[(&str, (E, E))], all: bool) -> Result<(E, E)> {
        let id = self.library(home, name)?;
        let head = self.global(id, None)?;
        self.apply_library(id, head, given, named, all)
    }

    pub(super) fn apply_library(&mut self, id: u32, (mut x, mut t): (E, E), given: &[(E, E)], named: &[(&str, (E, E))], all: bool) -> Result<(E, E)> {
        let modes = self.module.modes.get(&id);
        // Each domain sees the arguments before it. Substitute those
        // together when we reach the domain, leaving later ones alone.
        let mut values = Vec::with_capacity(given.len() + named.len());
        let mut given = given.iter();
        for i in 0.. {
            if given.as_slice().is_empty() { break }
            if !matches!(self.a.get(t), Pi(..)) {
                t = self.a.replace_at(t, &values, 0)?;
                values.clear();
                t = self.a.whnf(self.module, t, 0)?;
            }
            let Pi(dom, cod) = self.a.get(t) else { return Err("library arity".into()) };
            let dom = self.a.replace_at(dom, &values, 0)?;
            let param = modes.and_then(|m| m.get(i));
            let arg = if all || param.is_none_or(|p| p.mode == Mode::Explicit) {
                let &(value, ty) = given.next().unwrap();
                if let Err(e) = self.a.attempt(self.module, ty, dom, true) { return Err(self.mismatch(e, dom, ty)) }
                value
            } else if let Some(&(_, (value, ty))) = param.and_then(|p| p.label()).and_then(|l| named.iter().find(|&&(k, _)| k == l)) {
                if let Err(e) = self.a.attempt(self.module, ty, dom, true) { return Err(self.mismatch(e, dom, ty)) }
                value
            } else { self.implicit(dom)? };
            x = self.a.put(App(x, arg))?;
            values.push(arg);
            t = cod;
        }
        let t = self.a.replace_at(t, &values, 0)?;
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

    /// A proof of a proposition whose `Decide` instance says `true`.
    pub(super) fn proof_by_test(&mut self, goal: E, d: usize) -> Result<E> {
        let level = self.carrier_level(goal, d)?;
        let sort = self.a.put(Sort(level))?;
        let c = self.tested(goal, sort, d)?;
        let answer = self.a.whnf(self.module, c.bit, d)?;
        if answer != self.truth(c.bool, true)? {
            let shown = self.format_local(goal, self.ctx.len());
            return Err(tactics::err(if answer == self.truth(c.bool, false)? { format!("this is false: {shown}") }
                else { format!("`decide` has to compute whether this is true, and that depends on something unknown: {shown}") }))
        }
        let claim = self.claim(&c)?;
        let proof = self.yes(&c, claim)?;
        let same = self.a.put(Refl(c.bool, c.bit))?;
        self.a.sub(proof, same)
    }

    pub(super) fn truth(&mut self, bool: E, yes: bool) -> Result<E> {
        let (Global(id, ls), _) = self.a.head_args(bool) else { return Err("expected Bool".into()) };
        let ctor = self.module.families[&id].two_valued(yes);
        self.a.put(Global(ctor, ls))
    }

    pub(super) fn says(&mut self, c: &Condition, yes: bool) -> Result<E> {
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
                let first = self.condition(x, d + 1)?;
                if self.wants_facts(y) { return self.then(first, y, op == Binary::And, d) }
                let (x, y) = (first, self.condition(y, d + 1)?);
                let parts = (Box::new(x.clone()), Box::new(y.clone()));
                return if op == Binary::And { self.joined("and", &[&x, &y], Shape::And(parts.0, parts.1)) }
                    else { self.joined("or", &[&x, &y], Shape::Or(parts.0, parts.1)) };
            }
            _ => {}
        }
        let (x, ty) = self.infer(i, d + 1)?;
        self.tested(x, ty, d)
    }

    /// `x && y` or `x || y`, where `y` is only asked if `x` came out as `yes`.
    fn then(&mut self, x: Condition, y: Index, yes: bool, d: usize) -> Result<Condition> {
        let says = self.says(&x, yes)?;
        self.ctx.push((None, says));
        let inner = self.lifted(&x, 1)?;
        let e = (self.a.put(Var(0))?, self.a.shift(says, 1)?);
        let mut facts = vec![];
        self.facts_of_bit(&inner, yes, e, &mut facts)?;
        let mut found = None;
        let terms = self.assuming_terms(&facts, None, |el| {
            let c = el.condition(y, d + 1)?;
            let mut terms = vec![];
            el.over(&c, &mut |_, t| { terms.push(t); Ok(t) })?;
            found = Some(c);
            Ok(terms)
        })?;
        self.ctx.pop();
        let mut used = false;
        for &t in &terms { used |= self.a.depends_on(t, 0, d)?; }
        let mut terms = terms.into_iter();
        let y = self.over(&found.unwrap(), &mut |_, _| Ok(terms.next().unwrap()))?;
        if !used {
            let y = self.over(&y, &mut |el, t| el.a.sub(t, E::NAT))?;
            let parts = (Box::new(x.clone()), Box::new(y.clone()));
            return if yes { self.joined("and", &[&x, &y], Shape::And(parts.0, parts.1)) }
                else { self.joined("or", &[&x, &y], Shape::Or(parts.0, parts.1)) }
        }
        let next = self.continued(&x, &y, yes)?;
        let (bit, bool) = self.known_call(HOME, if yes { "Condition::also" } else { "Condition::unless" }, &[(x.bit, x.bool), next])?;
        Ok(Condition { bit, bool, shape: Shape::Then(Box::new(x), Box::new(y), yes), claim: None })
    }

    /// The second part of `Shape::Then` as a function of the proof about the first.
    fn continued(&mut self, x: &Condition, y: &Condition, yes: bool) -> Result<(E, E)> {
        let says = self.says(x, yes)?;
        Ok((self.a.put(Lam(says, y.bit))?, self.a.put(Pi(says, y.bool))?))
    }

    pub(super) fn tested(&mut self, x: E, ty: E, d: usize) -> Result<Condition> {
        self.tested_by(x, ty, d, &mut |el, goal| {
            if let Some(dec) = el.decide_relation(goal, d)? { return Ok(dec) }
            el.algebra_instance(goal)
        })
    }

    /// Fast path for `Decide<rel(a, b)>` and `Decide<a = b>` when `rel` (or the equality carrier)
    /// is closed and hole-free, no local instances are in scope, and no current-file `Decide`
    /// instance can specialize individual values: resolve and cache `∀ x y, Decide<rel(x, y)>`
    /// once in `a.questions.instances` and apply it to `(a, b)`.
    fn decide_relation(&mut self, goal: E, d: usize) -> Result<Option<E>> {
        if !self.locals.is_empty() || self.module.lacks_import() { return Ok(None) }
        let App(decide_head, claim) = self.a.get(goal) else { return Ok(None) };
        if !self.a.is_ground(claim) { return Ok(None) }
        let Some(decide_id) = self.module.library(BOOL, "Decide") else { return Ok(None) };
        if self.module.instances.whnf_candidates(vec![instance::Head::Global(decide_id), instance::Head::Any])
            .any(|e| self.module.names.own(e.0))
        {
            return Ok(None);
        }
        let (dom_a, dom_b, a, b, body_claim) = match self.a.get(claim) {
            Id(ty, a, b) => {
                if !self.a.is_closed(ty) || !self.a.is_ground(ty) || matches!(self.a.get(ty), Sort(_)) {
                    return Ok(None);
                }
                let [v1, v0] = [self.a.put(Var(1))?, self.a.put(Var(0))?];
                (ty, ty, a, b, self.a.put(Id(ty, v1, v0))?)
            }
            App(f, b) if let App(rel, a) = self.a.get(f) => {
                if !self.a.is_closed(rel) || !self.a.is_ground(rel) { return Ok(None) }
                let Ok(rel_ty) = self.neutral_type(rel, 0) else { return Ok(None) };
                let rel_ty = self.a.whnf(self.module, rel_ty, d)?;
                let Pi(dom_a, rest) = self.a.get(rel_ty) else { return Ok(None) };
                if !self.a.is_closed(dom_a) || !self.a.is_ground(dom_a) || matches!(self.a.get(dom_a), Sort(_))
                    || self.a.depends_on(rest, 0, d)?
                {
                    return Ok(None);
                }
                let rest = self.a.sub(rest, E::NAT)?;
                let rest = self.a.whnf(self.module, rest, d)?;
                let Pi(dom_b, cod) = self.a.get(rest) else { return Ok(None) };
                if !self.a.is_closed(dom_b) || !self.a.is_ground(dom_b) || matches!(self.a.get(dom_b), Sort(_)) {
                    return Ok(None);
                }
                let cod = self.a.whnf(self.module, cod, d)?;
                if !matches!(self.a.get(cod), Sort(_)) { return Ok(None) }
                let [v1, v0] = [self.a.put(Var(1))?, self.a.put(Var(0))?];
                let body = self.a.apply(rel, &[v1, v0])?;
                (dom_a, dom_b, a, b, body)
            }
            _ => return Ok(None),
        };
        let dec_app = self.a.put(App(decide_head, body_claim))?;
        let inner = self.a.put(Pi(dom_b, dec_app))?;
        let pi_ty = self.a.put(Pi(dom_a, inner))?;
        let found = self.tried(|el| match el.algebra_instance(pi_ty) {
            Err(e) if e.message == instance::TWO || e.message.starts_with("two instances") => {
                Err(Box::new(Error { resource: false, ..*e }))
            }
            res => res,
        })?;
        match found {
            Ok(decider) => {
                let applied = self.a.apply(decider, &[a, b])?;
                Ok(Some(self.a.beta(applied)?))
            }
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// The same, where `find` finds the instances of `Decide`.
    pub(super) fn tested_by(&mut self, x: E, ty: E, d: usize, find: &mut dyn FnMut(&mut Self, E) -> Result<E>) -> Result<Condition> {
        let found = self.a.whnf(self.module, ty, d)?;
        let claim = match self.a.get(found) {
            // A negation, written `¬P` or `x != y`.
            Sort(_) if let shown = self.a.whnf(self.module, x, d)? && let Pi(p, never) = self.a.get(shown)
                && !self.a.depends_on(never, 0, d)?
                && let never = self.a.whnf(self.module, never, d)? && matches!(self.a.get(never), Empty(_)) => {
                let mark = self.a.mark();
                let error = match self.tested_by(p, ty, d + 1, find) {
                    Ok(c) => return self.joined("not", &[&c], Shape::Not(Box::new(c.clone()))),
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(e) => e,
                };
                self.a.rollback(mark);
                // `x <= y` can be a negation, and have a test of its own.
                let (_, goal) = self.decided((x, x))?;
                return match find(self, goal) { Ok(decision) => self.by_instance(x, decision, goal, d), Err(e) if e.is_resource_error() => Err(e), Err(_) => Err(error) };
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
        let found = find(self, goal);
        let part = if found.is_err() { self.untested(claim, find)? } else { claim };
        let advice = if found.is_err() { self.advice(part) } else { None };
        let decision = found.map_err(|e| {
            if e.is_resource_error() { return e }
            let claim = self.format_local(part, self.ctx.len());
            let why = if e.message == instance::DEEP { format!("no `Decide` instance was found for this proposition, since {}", instance::DEEP) }
                else if let Some(advice) = &advice { return tactics::err(format!("this tests `{claim}`, and nothing says that one can. {advice}")) }
                else { "this proposition has no `Decide` instance, so it can't be tested".to_owned() };
            tactics::err(format!("{why}: {claim}"))
        })?;
        self.by_instance(claim, decision, goal, d)
    }

    /// How to say that `x < y` can be tested, where `x` and `y` are of a type `A` that can be any.
    #[cold]
    fn advice(&mut self, claim: E) -> Option<String> {
        let claim = self.a.zonk(claim).ok()?;
        let [x, y] = [1, 0].map(|i| self.a.put(Var(i)));
        let (x, y) = (x.ok()?, y.ok()?);
        let (ty, body) = match self.a.get(claim) {
            Id(ty, ..) => {
                let inner = self.a.shift(ty, 2).ok()?;
                (ty, self.a.put(Id(inner, x, y)).ok()?)
            }
            App(f, second) => {
                let App(f, _) = self.a.get(f) else { return None };
                let f = self.a.shift(f, 2).ok()?;
                (self.neutral_type(second, 0).ok()?, self.a.apply(f, &[x, y]).ok()?)
            }
            _ => return None,
        };
        let inner = self.a.shift(ty, 1).ok()?;
        let relation = self.a.put(Lam(inner, body)).ok()?;
        let relation = self.a.put(Lam(ty, relation)).ok()?;
        self.bound_for(ty, relation)
    }

    /// The bound that `A` lacks, for a test of this relation.
    pub(super) fn bound_for(&mut self, ty: E, relation: E) -> Option<String> {
        let ty = self.a.zonk(ty).ok()?;
        if !matches!(self.a.get(ty), Var(_)) { return None }
        let sign = self.format_sign(relation)?;
        let name = self.format_local(ty, self.ctx.len());
        let depth = self.ctx.len();
        let order = self.module.known("Order");
        let ordered = self.locals.clone().into_iter().any(|i| {
            let Ok(t) = self.a.shift(self.ctx[i].1, (depth - i) as u32) else { return false };
            let (Global(id, _), args) = self.a.head_args(t) else { return false };
            args.first().is_some_and(|&x| self.a.get(x) == self.a.get(ty)) && order.is_some_and(|order| self.module.gives(id, order))
        });
        let other = match &*sign {
            "<" | "<=" | "=" if ordered => format!(", or write `{}`", with_bound(&name, "Compare")),
            "=" => format!(", or write `{}`", with_bound(&name, "DecEq")),
            _ => String::new(),
        };
        Some(format!("Add `Decidable({sign})` to `{name}`{other}"))
    }

    /// The part of a claim with `∧` and `∨` that has no test, for a message.
    #[cold]
    fn untested(&mut self, claim: E, find: &mut dyn FnMut(&mut Self, E) -> Result<E>) -> Result<E> {
        let (Global(id, _), parts) = self.a.head_args(claim) else { return Ok(claim) };
        if !["And", "Or"].iter().any(|name| self.module.known(name) == Some(id)) { return Ok(claim) }
        for part in parts {
            let (_, goal) = self.decided((part, part))?;
            if find(self, goal).is_err() { return self.untested(part, find) }
        }
        Ok(claim)
    }

    /// Canonicalize a condition bit by reducing concrete class projections and
    /// wrapper helpers applied to concrete class instances (e.g. `Compare::is_eq`
    /// on `Nat::comparable` -> `same`), while leaving generic class variables alone.
    pub(super) fn canonical_bit(&mut self, mut bit: E, d: usize) -> Result<E> {
        for _ in 0..4 {
            let next = self.opened(bit, d)?;
            if next != bit {
                if matches!(self.a.head_of(next), Global(..)) {
                    bit = next;
                    continue
                }
                break
            }
            let (Global(id, _), args) = self.a.head_args(bit) else { break };
            if !matches!(self.module.definitions.get(id as usize), Some(Some(_))) { break }
            let Some(modes) = self.module.modes.get(&id) else { break };
            let mut has_class_instance = false;
            for (param, &arg) in modes.iter().zip(&args) {
                if param.mode != Mode::Inst { continue }
                let built = self.a.whnf(self.module, arg, d)?;
                if let (Global(ctor, _), _) = self.a.head_args(built)
                    && let Some(of) = self.module.built_by(ctor)
                    && self.module.families.get(&of).is_some_and(|f| f.class)
                {
                    has_class_instance = true;
                    break;
                }
            }
            if !has_class_instance { break }
            let unfolded = self.a.unfold(self.module, bit)?;
            if unfolded == bit { break }
            let unfolded = self.a.beta(unfolded)?;
            // Only step through thin class-field wrappers (e.g. `Compare::is_eq`), not recursive functions.
            if !matches!(self.a.head_of(unfolded), Global(obs, _) if self.module.observations.contains_key(&obs)) {
                break
            }
            let reduced = self.opened(unfolded, d)?;
            if reduced == unfolded || !matches!(self.a.head_of(reduced), Global(..)) { break }
            bit = reduced;
        }
        Ok(bit)
    }

    /// The condition that an instance of `Decide` decides. `goal` is its type.
    pub(super) fn by_instance(&mut self, claim: E, decision: E, goal: E, d: usize) -> Result<Condition> {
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

    /// What a proof about the bit of a condition says.
    fn facts_of_bit(&mut self, c: &Condition, yes: bool, e: (E, E), out: &mut Vec<(E, E)>) -> Result<()> {
        if c.is_bit() { out.push(e); return Ok(()) }
        let claim = self.claim(c)?;
        let decision = self.decided(claim)?;
        let h = self.known_call(HOME, if yes { "Condition::yes" } else { "Condition::no" }, &[decision, e])?;
        self.facts(c, yes, h, out)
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
            (Shape::Then(x, y, both), _) if *both == yes => {
                let h = if yes { h } else { self.known_call(HOME, "Condition::is_false", &[(c.bit, c.bool), h])? };
                let given = [(x.bit, x.bool), self.continued(x, y, yes)?, h];
                let [left, right] = if yes { ["Condition::also_left", "Condition::also_right"] } else { ["Condition::unless_left", "Condition::unless_right"] };
                let first = (self.library_call(HOME, left, &given, true)?.0, self.says(x, yes)?);
                self.facts_of_bit(x, yes, first, out)?;
                let y = self.over(y, &mut |el, t| el.a.sub(t, first.0))?;
                let second = (self.library_call(HOME, right, &given, true)?.0, self.says(&y, yes)?);
                self.facts_of_bit(&y, yes, second, out)?;
            }
            // Which part decided it is not known.
            (Shape::Then(..), _) => {}
        }
        Ok(())
    }

    pub(super) fn lifted(&mut self, c: &Condition, by: u32) -> Result<Condition> {
        self.over(c, &mut |el, x| el.a.shift(x, by))
    }

    /// The condition with each of its terms replaced. One under a binder is
    /// given as a function.
    fn over(&mut self, c: &Condition, f: &mut dyn FnMut(&mut Self, E) -> Result<E>) -> Result<Condition> {
        let (bit, bool) = (f(self, c.bit)?, f(self, c.bool)?);
        let claim = if let Some((p, d)) = c.claim { Some((f(self, p)?, f(self, d)?)) } else { None };
        let mut part = |x: &Condition| self.over(x, f).map(Box::new);
        let shape = match &c.shape {
            Shape::Bit => Shape::Bit,
            Shape::Claim => Shape::Claim,
            Shape::Not(x) => Shape::Not(part(x)?),
            Shape::And(x, y) => Shape::And(part(x)?, part(y)?),
            Shape::Or(x, y) => Shape::Or(part(x)?, part(y)?),
            Shape::Then(x, y, yes) => Shape::Then(part(x)?, Box::new(self.over(y, &mut |el, t| {
                let t = el.a.put(Lam(E::NAT, t))?;
                let t = f(el, t)?;
                let Lam(_, t) = el.a.get(t) else { return Err("expected a function".into()) };
                Ok(t)
            })?), *yes),
        };
        Ok(Condition { bit, bool, shape, claim })
    }

    /// Elaborate with facts in scope, and give the result in terms of their
    /// proofs. A fact is a binder, so that tactics and `match` can see it.
    pub(super) fn assuming(&mut self, facts: &[(E, E)], name: Option<s::Name>,
        body: impl FnOnce(&mut Self) -> Result<E>) -> Result<E>
    {
        self.assuming_all(facts, name, |el| body(el).map(|x| [x])).map(|[x]| x)
    }

    pub(super) fn assuming_all<const N: usize>(&mut self, facts: &[(E, E)], name: Option<s::Name>,
        body: impl FnOnce(&mut Self) -> Result<[E; N]>) -> Result<[E; N]>
    {
        let xs = self.assuming_terms(facts, name, |el| Ok(body(el)?.to_vec()))?;
        Ok(xs.try_into().unwrap_or_else(|_| unreachable!()))
    }

    fn assuming_terms(&mut self, facts: &[(E, E)], name: Option<s::Name>,
        body: impl FnOnce(&mut Self) -> Result<Vec<E>>) -> Result<Vec<E>>
    {
        let (start, known, before) = (self.ctx.len(), self.facts.len(), self.choices.len());
        for (i, &(_, ty)) in facts.iter().enumerate() {
            let ty = self.a.shift(ty, i as u32)?;
            self.facts.push(self.ctx.len());
            let named = name.filter(|_| i == 0);
            self.ctx.push((named.map(|n| n.kind), ty));
            if self.module.record_info && let Some(n) = named {
                self.bind_ctx_span(self.ctx.len() - 1, n.kind, n.span);
            }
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
        // The terms outside this arm have the proofs in place of the
        // facts. Record the substitution once for all tests in the arm.
        if !facts.is_empty() && self.choices.len() > before {
            let proofs = facts.iter().map(|&(p, _)| p).collect();
            self.choices.push(Choice::Supplied { first: before, start, proofs });
        }
        self.ctx.truncate(start);
        self.facts.truncate(known);
        Ok(xs)
    }

    /// One arm, under a proof that the bit has this value.
    fn arm(&mut self, c: &Condition, yes: bool, name: Option<s::Name>, goal: E,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>) -> Result<E>
    {
        let says = self.says(c, yes)?;
        let level = self.ctx.len();
        self.ctx.push((None, says));
        self.arms.push((level, false));
        let facts = self.facts_of_arm(c, yes, name.is_some())?;
        let lift = 1 + facts.len() as u32;
        let goal = self.a.shift(goal, lift)?;
        let x = self.assuming(&facts, name, |el| body(el, yes, goal))?;
        self.arms.pop();
        self.ctx.truncate(level);
        Ok(x)
    }

    /// What an arm knows, under the binder for its proof about the bit.
    fn facts_of_arm(&mut self, c: &Condition, yes: bool, named: bool) -> Result<Vec<(E, E)>> {
        let says = self.says(c, yes)?;
        let c = self.lifted(c, 1)?;
        let e = (self.a.put(Var(0))?, self.a.shift(says, 1)?);
        let mut facts = vec![];
        if matches!(c.shape, Shape::Bit) {
            facts.push(e);
            if let Some(m) = self.measured && m.by.is_none() && let Some(measure) = m.measure {
                let m = self.a.shift(measure, (self.ctx.len() - m.header.params.len()) as u32)?;
                facts.extend(self.positive_measure(&c, yes, e, m)?);
            }
        } else {
            let claim = self.claim(&c)?;
            let decision = self.decided(claim)?;
            let h = self.known_call(HOME, if yes { "Condition::yes" } else { "Condition::no" }, &[decision, e])?;
            if named { facts.push(h) }
            self.facts(&c, yes, h, &mut facts)?;
        }
        Ok(facts)
    }

    /// The goal of an arm, with the names of its facts where the program has
    /// its own proofs of them. `outer` is the number of entries before the arm.
    fn named_facts(&mut self, mut goal: E, c: &Condition, yes: bool, named: bool, outer: usize) -> Result<E> {
        let count = (self.ctx.len() - outer - 1) as u32;
        if count == 0 || !self.a.depends_on(goal, count, 0)? { return Ok(goal) }
        let later = self.ctx.split_off(outer + 1);
        let facts = self.facts_of_arm(c, yes, named);
        self.ctx.extend(later);
        let mut places = vec![];
        self.a.places(goal, &mut places)?;
        for (i, (proof, _)) in facts?.into_iter().enumerate() {
            let own = self.a.shift(proof, count)?;
            if !matches!(self.a.head_of(own), Global(..)) { continue }
            for &x in &places {
                if !self.same_relation(x, own) || !self.a.depends_on(x, count, 0)? || !self.a.equal_within(self.module, x, own) { continue }
                let fact = self.a.put(Var(count - 1 - i as u32))?;
                let rest = self.a.abstracted(goal, x)?;
                goal = self.a.sub(rest, fact)?;
            }
        }
        Ok(goal)
    }

    /// One arm under a binder for its proof about the bit. An arm that needs
    /// no facts is elaborated outside it.
    fn side(&mut self, c: &Condition, yes: bool, wants: bool, name: Option<s::Name>, goal: E,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>) -> Result<E>
    {
        if wants || name.is_some() { return self.arm(c, yes, name, goal, body) }
        let x = body(self, yes, goal)?;
        self.a.shift(x, 1)
    }

    /// Choose between two arms, elaborated by `body`.
    pub(super) fn choose(&mut self, c: &Condition, goal: E, arms: [Index; 2], name: Option<s::Name>,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>, d: usize) -> Result<E>
    { self.choose_with(c, goal, arms, false, name, body, d) }

    /// The same, where an arm goes on with something that `wants` its facts.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn choose_with(&mut self, c: &Condition, goal: E, arms: [Index; 2], wants: bool, name: Option<s::Name>,
        body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>, d: usize) -> Result<E>
    {
        // In a proof, a fact can need the step that this arm allows.
        let proof = wants || self.proving && self.says_something(goal)? && !self.holds_data(goal, d)?;
        let [yes, no] = arms.map(|i| proof || self.wants_facts(i));
        if !yes && !no && name.is_none() {
            let yes = body(self, true, goal)?;
            let no = body(self, false, goal)?;
            return self.chosen_plain(c, goal, [yes, no], d);
        }
        let yes = self.side(c, true, yes, name, goal, body)?;
        let no = self.side(c, false, no, name, goal, body)?;
        self.chosen(c, goal, [yes, no], d)
    }

    pub(super) fn conditional(&mut self, (cond, name, yes, no): (Index, Option<s::Name>, Index, Index),
        expected: Option<E>, d: usize) -> Result<(E, E)>
    {
        let from_goal = matches!(self.ast[cond].kind, X::Hole(None));
        if from_goal {
            let Some(goal) = expected else {
                return Err(tactics::err("`if _` takes the next test from the goal, and nothing here says what to prove. Write the test").at(self.ast[cond].span))
            };
            return self.next_test(cond, goal, name, [yes, no], d).map(|x| (x, goal))
        }
        let c = self.condition(cond, d)?;
        let arm = |i| move |el: &mut Self, _: bool, goal: E| el.check(i, goal, d);
        if let Some(goal) = expected {
            // When a proposition is expected and both arms are `Bool` values, keep the `if`
            // `Bool`-valued and coerce once at the outer boundary: `(if c { a } else { b }) = true`.
            let goal_whnf = self.a.whnf(self.module, goal, d)?;
            if matches!(self.a.get(goal_whnf), Sort(_)) && let Some(bool_id) = self.module.library(BOOL, "Bool") {
                let outer = self.ctx.len();
                let probed = self.tried(|el| {
                    let mut infer_bool = |idx: Index, yes_side: bool| -> Result<(E, E)> {
                        let wants = el.wants_facts(idx);
                        let mut arm_ty = None;
                        let val = el.side(&c, yes_side, wants, name, E::NAT, &mut |el, _, _| {
                            let (x, t) = el.infer(idx, d)?;
                            let mut t = el.a.zonk(t)?;
                            for _ in outer..el.ctx.len() {
                                ensure(!el.a.depends_on(t, 0, d)?, "dependent")?;
                                t = el.a.sub(t, E::NAT)?;
                            }
                            arm_ty = Some(t);
                            Ok(x)
                        })?;
                        let t = el.a.whnf(el.module, arm_ty.unwrap(), d)?;
                        ensure(matches!(el.a.get(t), Global(id, _) if id == bool_id), "not bool")?;
                        Ok((val, t))
                    };
                    let (first, bool_ty) = infer_bool(yes, true)?;
                    let (second, _) = infer_bool(no, false)?;
                    let choice = el.chosen(&c, bool_ty, [first, second], d)?;
                    let tru = el.truth(bool_ty, true)?;
                    let claim = el.a.put(Id(bool_ty, choice, tru))?;
                    let level = el.carrier_level(claim, d)?;
                    let sort = el.a.put(Sort(level))?;
                    el.equate(sort, goal_whnf)?;
                    Ok(claim)
                })?;
                match probed {
                    Ok(claim) => return Ok((claim, goal)),
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(_) => {}
                }
            }
            // A goal about a function with the same test computes in each arm.
            let shown = self.a.zonk(goal)?;
            let shown = self.written_out(shown, c.bit, d)?;
            // The test can be in the arm of a `match` on a constructor.
            let plain = self.a.plain(self.module, shown, d)?;
            for shown in [shown, plain] {
                if self.chose(shown, c.bit, None, &mut |_, arms, _| Ok(arms[0]), d)? == shown { continue }
                let x = self.chosen_in(&c, shown, name, &mut |el, b, goal| arm(if b { yes } else { no })(el, b, goal), d)?;
                return Ok((x, goal))
            }
            let x = self.choose(&c, goal, [yes, no], name, &mut |el, b, goal| arm(if b { yes } else { no })(el, b, goal), d)?;
            return Ok((x, goal));
        }
        // The first arm gives the type, which can't mention its facts.
        let outer = self.ctx.len();
        let mut goal = None;
        let wants_yes = self.wants_facts(yes);
        let wants_no = self.wants_facts(no);
        if !wants_yes && !wants_no && name.is_none() {
            let (first, t) = self.infer(yes, d)?;
            let goal = self.a.zonk(t)?;
            let second = arm(no)(self, false, goal)?;
            let goal = self.a.zonk(goal)?;
            return Ok((self.chosen_plain(&c, goal, [first, second], d)?, goal));
        }
        let first = self.side(&c, true, wants_yes, name, E::NAT, &mut |el, _, _| {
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
        let second = self.side(&c, false, wants_no, name, goal, &mut arm(no))?;
        let goal = self.a.zonk(goal)?;
        Ok((self.chosen(&c, goal, [first, second], d)?, goal))
    }

    /// Plain choice on a condition bit when neither arm was elaborated under a condition binder.
    fn chosen_plain(&mut self, c: &Condition, goal: E, arms: [E; 2], d: usize) -> Result<E> {
        self.choices.push(Choice::Test(self.ctx.iter().map(|x| x.1).collect(), c.clone()));
        let shape = self.state_shape(c.bool, false)?;
        let elim = self.state_elim(c.bool, goal, d)?;
        self.a.apply(elim, &if shape.base_first { [arms[1], arms[0], c.bit] } else { [arms[0], arms[1], c.bit] })
    }

    /// The choice itself, on arms under their proofs. If no arm uses its
    /// proof the term is a plain choice on the bit.
    pub(super) fn chosen(&mut self, c: &Condition, goal: E, mut arms: [E; 2], d: usize) -> Result<E> {
        self.choices.push(Choice::Test(self.ctx.iter().map(|x| x.1).collect(), c.clone()));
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
    pub(super) fn decrease(&mut self, goal: E, d: usize) -> Result<E> { self.decrease_in(goal, 0, d) }

    fn decrease_in(&mut self, goal: E, splits: usize, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let goal = self.a.zonk(goal)?;
        if splits == 6 { return self.by_call("omega", &[], goal, d) }
        let c = if let Some(c) = self.choice_in(goal)? { c }
        else if splits > 0 && let Some(bit) = self.next_bit(goal)? {
            // A nested test can use a proof supplied by an outer test.
            // Its new proof variable replaces the original application.
            // Read the test in this context, as for `if _`.
            let id = self.library(BOOL, "Bool")?;
            let bool = self.global(id, None)?.0;
            self.read_test(bit, bool, d)?
        } else { return self.by_call("omega", &[], goal, d) };
        self.chosen_in(&c, goal, None, &mut |el, _, goal| el.decrease_in(goal, splits + 1, d + 1), d)
    }

    /// Prove a goal that chooses by `c`. Each arm gets the goal with its choice.
    pub(super) fn chosen_in(&mut self, c: &Condition, goal: E, name: Option<s::Name>, body: &mut dyn FnMut(&mut Self, bool, E) -> Result<E>, d: usize) -> Result<E> {
        let outer = self.ctx.len();
        let mut arms = [E::NAT; 2];
        for (x, yes) in arms.iter_mut().zip([true, false]) {
            let says = self.says(c, yes)?;
            let proof = self.arm(c, yes, name, goal, &mut |el, yes, goal| {
                let by = (el.ctx.len() - outer) as u32;
                let bit = el.a.shift(c.bit, by)?;
                let e = el.a.put(Var(by - 1))?;
                let first = el.state_shape(c.bool, false)?.base_first;
                let (ty, new) = (el.a.shift(c.bool, by)?, el.truth(c.bool, yes)?);
                let goal = el.chose(goal, bit, Some(Change { ty, new, same: e }), &mut |el, arms, same| {
                    let mut x = arms[usize::from(yes == first)];
                    if let Some(same) = same { x = el.a.put(App(x, same))? }
                    el.a.beta(x)
                }, d)?;
                let goal = el.named_facts(goal, c, yes, name.is_some(), outer)?;
                body(el, yes, goal)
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
        let ty = self.a.shift(bool, 1)?;
        let result = {
            self.ctx.extend([(None, c.bool), (None, says)]);
            let x = self.replaced(inside, bit, Some(Change { ty, new: b, same: e }), &mut |el, elim, same| el.on_new(elim, b, same), d);
            self.ctx.truncate(outer);
            x?
        };
        let motive = self.a.put(Pi(says, result))?;
        let level = self.carrier_level(goal, d)?;
        let elim = self.state_elim_over(c.bool, motive, level)?;
        let refl = self.a.put(Refl(c.bool, c.bit))?;
        self.a.apply(elim, &if shape.base_first { [arms[1], arms[0], c.bit, refl] } else { [arms[0], arms[1], c.bit, refl] })
    }

    /// `if h: _ { … } else { … }`: the test is the next one that the goal takes.
    /// So a proof never repeats a test, which can have proofs of its own inside.
    fn next_test(&mut self, at: Index, goal: E, name: Option<s::Name>, arms: [Index; 2], d: usize) -> Result<E> {
        let goal = self.a.stated(self.module, goal, d)?;
        let goal = self.a.plain(self.module, goal, d)?;
        let Some(bit) = self.next_bit(goal)? else {
            let mut text = format!("the goal takes no test\n  {}", self.format_local(goal, self.ctx.len()));
            text += &self.inside_of(goal, &mut |el, next| el.next_bit(next).is_ok_and(|bit| bit.is_some()), d)?;
            return Err(tactics::err(text).at(self.ast[at].span))
        };
        let bool = self.library(BOOL, "Bool")?;
        let bool = self.global(bool, None)?.0;
        let c = self.read_test(bit, bool, d)?;
        self.chosen_in(&c, goal, name, &mut |el, yes, goal| {
            // What was a part of a pair that the test chose is that part now.
            let goal = el.a.plain(el.module, goal, d)?;
            el.check(arms[usize::from(!yes)], goal, d)
        }, d)
    }

    /// The outermost bit that a term chooses by, if finding it out takes no
    /// other choice.
    fn next_bit(&mut self, x: E) -> Result<Option<E>> {
        let Some(own) = self.module.library(BOOL, "Bool") else { return Ok(None) };
        let (mut todo, mut seen) = (vec![x], heather_k1::hash::HashSet::default());
        while let Some(x) = todo.pop() {
            self.a.tick(0)?;
            if !seen.insert(x) { continue }
            let node = self.a.get(x);
            if matches!(node, Lam(..) | Pi(..) | Sigma(..)) { continue }
            if let App(f, bit) = node && self.splits_on(f)
                && matches!(self.a.head_of(f), Rec(id, _) if self.module.recursors.get(&id) == Some(&own))
            {
                return Ok(Some(self.next_bit(bit)?.unwrap_or(bit)))
            }
            let mut parts: Vec<_> = node.children().collect();
            parts.reverse();
            todo.extend(parts);
        }
        Ok(None)
    }

    /// The condition that computes this bit, as the program may have written it.
    fn read_test(&mut self, bit: E, bool: E, d: usize) -> Result<Condition> {
        self.a.tick(d)?;
        if let Some(c) = self.written_choice(&[bit])? { return Ok(c) }
        if let Some((claim, decision)) = self.decided_by(bit, d)? {
            // `n < k` is another name for `Succ(n) <= k`.
            let claim = match (self.module.operations(), self.a.head_args(claim)) {
                (Some([_, _, le, lt]), (Global(id, _), args)) if id == le && let Succ(n) = self.a.get(args[0]) => {
                    let lt = self.a.put(Global(lt, 0))?;
                    self.a.apply(lt, &[n, args[1]])?
                }
                _ => claim,
            };
            return Ok(Condition { bit, bool, shape: Shape::Claim, claim: Some((claim, decision)) })
        }
        let (head, args) = self.a.head_args(bit);
        let is = |home: &str, name: &str| matches!(head, Global(id, _) if self.module.library(home, name) == Some(id));
        let joined = [("not", 1), ("and", 2), ("or", 2)].into_iter().find(|&(name, n)| args.len() == n && is(BOOL, &format!("Bool::{name}")));
        let then = [("Condition::also", true), ("Condition::unless", false)].into_iter().find(|&(name, _)| args.len() == 2 && is(HOME, name));
        if let Some((name, _)) = joined {
            let parts = args.iter().map(|&x| self.read_test(x, bool, d + 1)).collect::<Result<Vec<_>>>()?;
            let mut boxed = parts.iter().cloned().map(Box::new);
            let mut next = || boxed.next().unwrap();
            let shape = match name { "not" => Shape::Not(next()), "and" => Shape::And(next(), next()), _ => Shape::Or(next(), next()) };
            let c = self.joined(name, &parts.iter().collect::<Vec<_>>(), shape)?;
            return Ok(Condition { bit, bool, ..c })
        }
        if let Some((_, yes)) = then && let Lam(says, inner) = self.a.get(args[1]) {
            let first = self.read_test(args[0], bool, d + 1)?;
            self.ctx.push((None, says));
            let second = self.read_test(inner, bool, d + 1);
            self.ctx.pop();
            return Ok(Condition { bit, bool, shape: Shape::Then(Box::new(first), Box::new(second?), yes), claim: None })
        }
        Ok(Condition { bit, bool, shape: Shape::Bit, claim: None })
    }

    /// The proposition that a bit decides, with the instance that says so.
    pub(super) fn decided_by(&mut self, bit: E, d: usize) -> Result<Option<(E, E)>> {
        let Some(class) = self.module.library(BOOL, "Decide") else { return Ok(None) };
        let (head, args) = self.a.head_args(bit);
        let Global(id_of_bit, _) = head else { return Ok(None) };
        // The bit of a decision that is in scope, or that a class has.
        if let Some(&(of, _)) = self.module.observations.get(&id_of_bit) && of == class && let [claim, decision] = args[..] { return Ok(Some((claim, decision))) }
        let decide_mk = self.module.families.get(&class).map(|f| f.first_ctor);
        let key = vec![instance::Head::Global(class), instance::Head::Any];
        let ids: Vec<_> = self.module.instances.candidates(key).map(|x| x.0).filter(|&id| self.module.knows(id)).collect();
        for id in ids {
            if let Some(mk) = decide_mk && let Some(head) = self.module.decide_bit_head(id, mk) && head != Some(id_of_bit) {
                continue
            }
            let found = self.tried(|el| {
                let (mut x, mut ty) = el.global(id, None)?;
                let modes = el.module.modes.get(&id);
                let mut at = 0;
                while let Pi(dom, rest) = el.a.get(ty) {
                    let instance = modes.and_then(|m| m.get(at)).is_some_and(|p| p.mode == Mode::Inst);
                    let hole = if instance { el.defer(dom)? } else { el.implicit(dom)? };
                    at += 1;
                    x = el.a.put(App(x, hole))?;
                    ty = el.a.sub(rest, hole)?;
                }
                let built = el.a.whnf(el.module, x, d)?;
                let (_, fields) = el.a.head_args(built);
                let [.., own, _] = fields[..] else { return Err("no decision".into()) };
                // One for every `Bool` says nothing about this one.
                ensure(el.a.head_args(own).1.len() == args.len() && matches!(el.a.head_of(own), Global(i, _) if i == id_of_bit), "another test")?;
                el.equate(own, bit)?;
                el.resolve_known()?;
                let App(_, claim) = el.a.get(ty) else { return Err("no decision".into()) };
                ensure(el.a.unsolved(claim)? + el.a.unsolved(x)? == 0, "another test")?;
                Ok((el.a.zonk(claim)?, el.a.zonk(x)?))
            })?;
            match found {
                Ok(claim) => return Ok(Some(claim)),
                Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                Err(_) => {}
            }
        }
        Ok(None)
    }

    /// The outermost condition that a term chooses by.
    pub(super) fn choice_in(&mut self, x: E) -> Result<Option<Condition>> {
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
        self.written_choice(&bits)
    }

    /// The condition of an `if` in this declaration that has one of these bits.
    fn written_choice(&mut self, bits: &[E]) -> Result<Option<Condition>> {
        if bits.is_empty() { return Ok(None) }
        let mut pending: Vec<(usize, usize, Box<[E]>)> = vec![];
        for i in (0..self.choices.len()).rev() {
            let (ctx, c) = match &self.choices[i] {
                Choice::Supplied { first, start, proofs } => {
                    pending.push((*first, *start, proofs.clone()));
                    continue
                }
                Choice::Test(ctx, c) => (ctx, c),
            };
            // The marker follows its tests, so a backwards search sees
            // outer scopes first. Restore the inside before the outside.
            pending.retain(|&(first, ..)| first <= i);
            let fits = |el: &Self, ctx: &[E]| ctx.len() <= el.ctx.len()
                && ctx.iter().zip(el.ctx.iter()).all(|(a, b)| *a == b.1);
            let (c, len) = if pending.is_empty() {
                if !fits(self, ctx) { continue }
                (c.clone(), ctx.len())
            } else {
                let (mut ctx, mut c) = (ctx.to_vec(), c.clone());
                for &(_, start, ref proofs) in pending.iter().rev() {
                    let end = start + proofs.len();
                    if ctx.len() < end { continue }
                    ctx.drain(start..end);
                    for (k, ty) in ctx[start..].iter_mut().enumerate() {
                        *ty = self.a.replace_at(*ty, proofs, k as u32)?;
                    }
                    let count = (ctx.len() - start) as u32;
                    c = self.over(&c, &mut |el, x| el.a.replace_at(x, proofs, count))?;
                }
                if !fits(self, &ctx) { continue }
                (c, ctx.len())
            };
            let by = (self.ctx.len() - len) as u32;
            let bit = self.a.shift(c.bit, by)?;
            for &x in bits { if self.a.alike(x, bit)? { return self.lifted(&c, by).map(Some) } }
        }
        Ok(None)
    }

    /// Put another term for each choice by this bit, given its two arms.
    #[allow(clippy::type_complexity)]
    fn chose(&mut self, x: E, bit: E, change: Option<Change>, with: &mut dyn FnMut(&mut Self, [E; 2], Option<E>) -> Result<E>, d: usize) -> Result<E> {
        self.replaced(x, bit, change, &mut |el, elim, same| {
            let App(f, second) = el.a.get(elim) else { return Err("expected a choice".into()) };
            let App(_, first) = el.a.get(f) else { return Err("expected a choice".into()) };
            with(el, [first, second], same)
        }, d)
    }

    /// Whether an eliminator in `x` is applied to this value.
    pub(super) fn chooses_by(&mut self, x: E, value: E, d: usize) -> Result<bool> {
        let mut found = false;
        self.replaced(x, value, None, &mut |_, elim, _| { found = true; Ok(elim) }, d)?;
        Ok(found)
    }

    /// Whether an eliminator's scrutinee `b` matches `old`, after reducing plain
    /// projections and concrete class fields/helpers.
    pub(super) fn same_scrutinee(&mut self, b: E, old: E, d: usize) -> Result<bool> {
        if self.a.alike(b, old)? { return Ok(true) }
        let pb = self.a.plain(self.module, b, d)?;
        let ob = self.canonical_bit(pb, d)?;
        if ob != b && self.a.alike(ob, old)? { return Ok(true) }
        let po = self.a.plain(self.module, old, d)?;
        let oo = self.canonical_bit(po, d)?;
        Ok(oo != old && self.a.alike(ob, oo)?)
    }

    /// Put another term for each eliminator applied to this value. It gets the
    /// eliminator, and for arms with facts the equation that they are given.
    /// With a `change`, what comes after the new term still has its type.
    #[allow(clippy::type_complexity)]
    pub(super) fn replaced(&mut self, x: E, old: E, change: Option<Change>, with: &mut dyn FnMut(&mut Self, E, Option<E>) -> Result<E>, d: usize) -> Result<E> {
        self.replaced_in(x, old, change, with, &mut HashMap::default(), d)
    }

    #[allow(clippy::type_complexity)]
    fn replaced_in(&mut self, x: E, old: E, change: Option<Change>, with: &mut dyn FnMut(&mut Self, E, Option<E>) -> Result<E>, memo: &mut HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.a.tick(d)?;
        let node = self.a.get(x);
        let y = match node {
            Lam(..) | Pi(..) | Sigma(..) => x,
            App(f, refl) if let App(f, b) = self.a.get(f) && matches!(self.a.get(refl), Refl(..)) && self.splits_on(f) && self.same_scrutinee(b, old, d)? =>
                with(self, f, Some(change.map_or(refl, |c| c.same)))?,
            App(f, b) if self.splits_on(f) && self.same_scrutinee(b, old, d)? => with(self, f, None)?,
            node => {
                let node = match node {
                    App(f, a) => {
                        let f2 = self.replaced_in(f, old, change, with, memo, d + 1)?;
                        let mut a2 = self.replaced_in(a, old, change, with, memo, d + 1)?;
                        if let Some(change) = change && f2 != f && (a2 == a || matches!(self.a.get(a2), Refl(..))) {
                            a2 = self.along_with([f, f2], [a, a2], old, change, d + 1)?;
                        }
                        App(f2, a2)
                    }
                    node => node.map(|child, _| self.replaced_in(child, old, change, with, memo, d + 1))?,
                };
                match node {
                    Fst(p) if let Pair(_, a, _) = self.a.get(p) => a,
                    Snd(p) if let Pair(_, _, b) = self.a.get(p) => b,
                    node => {
                        let y = self.a.put(node)?;
                        if y == x { x }
                        else if let App(f, _) = node && matches!(self.a.get(f), Lam(..)) { self.a.beta(y)? }
                        else {
                            let part = matches!(node, App(..)) && matches!(self.a.head_of(y), Global(id, _) if self.module.observations.contains_key(&id));
                            if part { self.a.plain_step(self.module, y, d)?.unwrap_or(y) } else { y }
                        }
                    }
                }
            }
        };
        memo.insert(x, y);
        Ok(y)
    }

    /// The eliminator on the new value, with the equation if its arms take one.
    pub(super) fn on_new(&mut self, elim: E, new: E, same: Option<E>) -> Result<E> {
        let x = self.a.put(App(elim, new))?;
        match same {
            Some(same) => self.a.put(App(x, same)),
            None => Ok(x),
        }
    }

    /// `f(a)` becomes `f2(a2)`, and `f2` can want an argument of another type:
    /// a proof about `b` in `also(b, λ h => …)`, when `b` changes. Then it gets
    /// `a`, carried along the equation of the change.
    fn along_with(&mut self, [f, f2]: [E; 2], [a, a2]: [E; 2], old: E, change: Change, d: usize) -> Result<E> {
        let (Some(dom), Some(dom2)) = (self.domain_of(f, d)?, self.domain_of(f2, d)?) else { return Ok(a2) };
        if dom == dom2 { return Ok(a2) }
        if a2 != a && let (Id(_, x, y), Refl(_, z)) = (self.a.get(dom2), self.a.get(a2)) && self.a.alike(x, z)? && self.a.alike(y, z)? { return Ok(a2) }
        // The type for any value `v` with an equation `e` in the place of the change.
        let [old1, ty1, v] = [self.a.shift(old, 1)?, self.a.shift(change.ty, 1)?, self.a.put(Var(0))?];
        let says = self.a.put(Id(ty1, old1, v))?;
        let [f, old, ty] = [self.a.shift(f, 2)?, self.a.shift(old, 2)?, self.a.shift(change.ty, 2)?];
        let [v, e] = [self.a.put(Var(1))?, self.a.put(Var(0))?];
        let outer = self.ctx.len();
        self.ctx.extend([(None, change.ty), (None, says)]);
        let any = self.replaced(f, old, Some(Change { ty, new: v, same: e }), &mut |el, elim, same| el.on_new(elim, v, same), d)
            .and_then(|f| self.domain_of(f, d));
        self.ctx.truncate(outer);
        let Some(any) = any? else { return Ok(a2) };
        let along = |el: &mut Self, goal: E, base: E| -> Result<E> {
            let motive = el.a.put(Lam(says, goal))?;
            let motive = el.a.put(Lam(change.ty, motive))?;
            el.a.put(J(motive, base, change.same))
        };
        // A function of a proof stays one, so that its body can still be read.
        let before = self.a.shift(dom, 2)?;
        if let (Pi(from, _), Pi(_, result), Pi(now, result2)) = (self.a.get(dom), self.a.get(before), self.a.get(any)) && result == result2 {
            let same = self.a.shift(change.same, 1)?;
            let now2 = self.a.sub(now, same)?;
            let now2 = self.a.sub(now2, change.new)?;
            let from3 = self.a.shift(from, 3)?;
            let goal = self.a.put(Pi(now, from3))?;
            let last = self.a.put(Var(0))?;
            let id = self.a.put(Lam(from, last))?;
            let back = along(self, goal, id)?;
            let [a, back] = [self.a.shift(a, 1)?, self.a.shift(back, 1)?];
            let h = self.a.put(App(back, last))?;
            let body = self.a.put(App(a, h))?;
            let body = self.a.beta(body)?;
            return self.a.put(Lam(now2, body))
        }
        along(self, any, a)
    }

    /// What a function takes, as far as its form tells.
    fn domain_of(&mut self, f: E, d: usize) -> Result<Option<E>> {
        if let Lam(dom, _) = self.a.get(f) { return Ok(Some(dom)) }
        let ty = match self.neutral_type(f, d) {
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => return Ok(None),
            Ok(ty) => self.a.whnf(self.module, ty, d)?,
        };
        Ok(if let Pi(dom, _) = self.a.get(ty) { Some(dom) } else { None })
    }

    /// Whether the next argument is what this eliminator takes apart.
    fn splits_on(&self, f: E) -> bool {
        let (head, args) = self.a.head_args(f);
        matches!(head, Rec(id, _) if Arena::major(self.module, id) == Some(args.len()))
    }

    /// Numbers that a loop with this test could count down, the likely ones first.
    pub(super) fn distances(&mut self, c: &Condition, d: usize) -> Result<Vec<E>> {
        let mut found = vec![];
        self.distances_in(c, true, &mut found, d)?;
        if found.len() > 1 {
            let add = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[0];
            let add = self.a.put(Global(add, 0))?;
            let mut sum = found[0];
            for &x in &found[1..] { sum = self.a.apply(add, &[sum, x])?; }
            found.push(sum);
        }
        Ok(found)
    }

    fn distances_in(&mut self, c: &Condition, yes: bool, out: &mut Vec<E>, d: usize) -> Result<()> {
        match &c.shape {
            Shape::Bit => {}
            Shape::Not(x) => self.distances_in(x, !yes, out, d)?,
            Shape::And(x, y) | Shape::Or(x, y) => {
                self.distances_in(x, yes, out, d)?;
                self.distances_in(y, yes, out, d)?;
            }
            Shape::Then(x, y, _) => {
                self.distances_in(x, yes, out, d)?;
                // What is compared can't mention the proof about `x`.
                let mut inner = vec![];
                self.ctx.push((None, E::NAT));
                let result = self.distances_in(y, yes, &mut inner, d);
                self.ctx.pop();
                result?;
                for x in inner { if !self.a.depends_on(x, 0, d)? { out.push(self.a.sub(x, E::NAT)?) } }
            }
            Shape::Claim => {
                let Some((claim, _)) = c.claim else { return Ok(()) };
                let Some((below, a, b)) = self.compared(claim, d)? else { return Ok(()) };
                let sub = self.module.library("std::num::nat", "sub").ok_or(omega::MISSING_ARITHMETIC)?;
                let sub = self.a.put(Global(sub, 0))?;
                let mut left = |el: &mut Self, a: E, b: E| -> Result<()> { out.push(el.a.apply(sub, &[b, a])?); Ok(()) };
                match (below, yes) {
                    (Some(true), true) => left(self, a, b)?,
                    (Some(false), true) => { let b = self.a.put(Succ(b))?; left(self, a, b)? }
                    (Some(true), false) => { let a = self.a.put(Succ(a))?; left(self, b, a)? }
                    (Some(false), false) => left(self, b, a)?,
                    (None, false) => {
                        left(self, b, a)?;
                        left(self, a, b)?;
                        self.around(claim, out, d)?
                    }
                    (None, true) => {}
                }
            }
        }
        Ok(())
    }

    /// `x - y` and `y - x` as they are in the type itself, for a claim `x == y`.
    /// On words they wrap, so `while i != n` ends wherever `i` starts.
    fn around(&mut self, claim: E, out: &mut Vec<E>, d: usize) -> Result<()> {
        let claim = self.a.whnf(self.module, claim, d)?;
        let Id(ty, x, y) = self.a.get(claim) else { return Ok(()) };
        if self.is_nat(ty, d)? { return Ok(()) }
        for given in [[y, x], [x, y]] {
            let Some(left) = self.operator_at("Sub", "sub", ty, &given, d)? else { return Ok(()) };
            out.extend(self.operator_at("Position", "position", ty, &[left], d)?);
        }
        Ok(())
    }

    /// The two numbers that a claim compares: `<` if true, `<=` if false, or `==`.
    fn compared(&mut self, claim: E, d: usize) -> Result<Option<(Option<bool>, E, E)>> {
        let Some([_, _, le, lt]) = self.module.operations() else { return Ok(None) };
        let mut claim = claim;
        for _ in 0..16 {
            self.a.tick(d)?;
            let (head, args) = self.a.head_args(claim);
            match (head, args.as_slice()) {
                (Global(i, _), &[a, b]) if i == lt || i == le => return Ok(Some((Some(i == lt), a, b))),
                (Global(i, _), _) => {
                    if !matches!(self.module.definitions.get(i as usize), Some(Some(_))) { return Ok(None) }
                    claim = self.a.unfold(self.module, claim)?;
                }
                (Id(ty, a, b), _) => {
                    if self.is_nat(ty, d)? { return Ok(Some((None, a, b))) }
                    let mut sides = [a, b];
                    for x in &mut sides {
                        let Some(n) = self.operator_at("Position", "position", ty, &[*x], d)? else { return Ok(None) };
                        *x = n;
                    }
                    return Ok(Some((None, sides[0], sides[1])))
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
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
