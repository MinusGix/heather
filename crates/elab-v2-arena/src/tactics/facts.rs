//! What `omega` knows about terms that aren't arithmetic, such as the number a
//! word holds. `register omega name;` adds a theorem. It says something linear
//! about a term, and is used wherever that term is:
//!
//! ```text
//! theorem BitVec::below(n: Nat, x: BitVec(n)): to_nat(x) < 2 ^ n
//! ```
//!
//! A theorem can also restate an assumption, or replace a goal:
//!
//! ```text
//! theorem BitVec::differ(n: Nat, x, y: BitVec(n), h: x != y): to_nat(x) != to_nat(y)
//! theorem BitVec::same(n: Nat, x, y: BitVec(n), h: to_nat(x) == to_nat(y)): x == y
//! ```
//!
//! Every other term becomes an unknown number. The terms are replaced before
//! the search, so its proof is about numbers alone.
use super::*;
use heather_k1_nat::{NatPrelude, nat_sub};
use super::super::omega::{NAMES, unfolded, known_field};

/// A larger literal is an unknown number too. The search multiplies literals
/// out, and only the order of large ones matters.
const LARGE: u64 = 100_000;
/// How many cases to look at before giving up.
const CASES: usize = 512;
/// Steps for reducing a term to arithmetic. Most terms that take more aren't.
const SHORT: u64 = 50_000;
const ROUNDS: usize = 256;
/// How many steps to follow `register omega` assumption rules and connectives.
const READ_DEPTH: usize = 64;
/// Unknown `i` is `Const(FIRST - i)` while the problem is read.
const FIRST: u32 = u32::MAX;
/// Stands for the proof of a case while the case is read.
const CASE: u32 = FIRST - (1 << 21);

/// Literal `i` whose value a theorem gives is `Const(VALUE - i)` until the
/// proof is done.
const VALUE: u32 = FIRST - (1 << 22);

/// What makes a theorem apply.
#[derive(Clone, Copy, PartialEq)]
enum Use { Term, Assumption, Goal }

struct Rule {
    id: u32,
    kind: Use,
    params: usize,
    levels: usize,
    /// Both under all parameters, except that an assumption is under those before it.
    trigger: E,
    claim: E,
}

/// The ids of what a claim is made of.
#[derive(Clone, Copy)]
struct Signature {
    add: u32, mul: u32, le: u32, lt: u32,
    or: Option<u32>, and: Option<u32>,
    bool_ty: Option<u32>, bool_false: Option<u32>, bool_true: Option<u32>,
    is_true: Option<u32>, bool_not: Option<u32>, bool_and: Option<u32>, bool_or: Option<u32>,
    also: Option<u32>, unless: Option<u32>,
}

/// How a `Bool` expression reflects into a proposition or smaller `Bool`s.
enum BitShape {
    Literal(bool),
    Decided(E, E, L),
    Not(E),
    And(E, E),
    Or(E, E),
    Also(E, E),
    Unless(E, E),
}

/// A term with nothing in the place of each proof in bars.
fn without_proofs(t: &E) -> E {
    if let MkSquash(..) = **t { return Zero.expr() }
    t.map(&mut (), |_, x, _| Ok(without_proofs(x)), |_, l| Ok(l.clone())).map_or_else(|_| t.clone(), |t| t.expr())
}

fn never(t: &E) -> bool { matches!(&**t, Empty(l) if *l == L::zero()) }

fn has_case(t: &E) -> bool {
    if matches!(**t, Const(CASE, _)) { return true }
    let mut found = false;
    let _ = t.map(&mut found, |found, x, _| { if !*found && has_case(x) { *found = true } Ok(x.clone()) }, |_, l| Ok(l.clone()));
    found
}

/// Prove `b = true` from `not_false : (b = false) → Empty(0)` via `Bool::rec`.
fn eq_true_of_not_false(module: &super::super::Module, signature: Signature, b: &E, not_false: E) -> Option<E> {
    let bool_id = signature.bool_ty?;
    let tru = signature.bool_const(true)?;
    let fls = signature.bool_const(false)?;
    let family = module.families.get(&bool_id)?;
    let bool_ty = Const(bool_id, vec![]).expr();
    let bool_rec = Const(family.rec, vec![L::zero()]).expr();
    let base_first = family.two_valued(false) == family.first_ctor;
    let motive = Lam(bool_ty.clone(), Pi(
        Pi(Id(bool_ty.clone(), var(0), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        Id(bool_ty.clone(), var(1), tru.clone()).expr(),
    ).expr()).expr();
    let target = Id(bool_ty.clone(), fls.clone(), tru.clone()).expr();
    let arm_false = Lam(
        Pi(Id(bool_ty.clone(), fls.clone(), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        ElimEmpty(Lam(Empty(L::zero()).expr(), target).expr(), var(0).app(Refl(bool_ty.clone(), fls.clone()).expr())).expr(),
    ).expr();
    let arm_true = Lam(
        Pi(Id(bool_ty.clone(), tru.clone(), fls.clone()).expr(), Empty(L::zero()).expr()).expr(),
        Refl(bool_ty.clone(), tru.clone()).expr(),
    ).expr();
    let (arm0, arm1) = if base_first { (arm_false, arm_true) } else { (arm_true, arm_false) };
    Some(bool_rec.apps([motive, arm0, arm1, b.clone(), not_false]))
}

impl Signature {
    fn of(module: &super::super::Module) -> Option<Self> {
        let [add, mul, le, lt] = module.operations()?;
        let [or, and] = ["Or", "And"].map(|name| module.library("std::core::logic", name));
        let bool_ty = module.library("std::core::bool", "Bool");
        let (bool_false, bool_true) = bool_ty
            .and_then(|id| module.families.get(&id))
            .filter(|f| f.ctors.len() == 2)
            .map_or((None, None), |f| (Some(f.two_valued(false)), Some(f.two_valued(true))));
        let [is_true, bool_not, bool_and, bool_or] = ["Bool::IsTrue", "Bool::not", "Bool::and", "Bool::or"]
            .map(|name| module.library("std::core::bool", name));
        let [also, unless] = ["Condition::also", "Condition::unless"]
            .map(|name| module.library("std::core::condition", name));
        Some(Self { add, mul, le, lt, or, and, bool_ty, bool_false, bool_true, is_true, bool_not, bool_and, bool_or, also, unless })
    }

    fn unary<'a>(&self, t: &'a E, id: Option<u32>) -> Option<&'a E> {
        let App(f, x) = &**t else { return None };
        (id.is_some() && matches!(**f, Const(i, _) if Some(i) == id)).then_some(x)
    }

    fn pair<'a>(&self, t: &'a E, id: Option<u32>) -> Option<(&'a E, &'a E)> {
        let App(f, q) = &**t else { return None };
        let App(f, p) = &**f else { return None };
        (id.is_some() && matches!(**f, Const(i, _) if Some(i) == id)).then_some((p, q))
    }

    fn bool_lit(&self, t: &E) -> Option<bool> {
        let Const(id, _) = **t else { return None };
        if self.bool_true == Some(id) { Some(true) } else if self.bool_false == Some(id) { Some(false) } else { None }
    }

    fn bool_const(&self, yes: bool) -> Option<E> {
        Some(Const(if yes { self.bool_true? } else { self.bool_false? }, vec![]).expr())
    }

    /// Extract `(bit, expected_bool, flipped)` from `Id(Bool, lhs, rhs)` when one side is `true`/`false`.
    fn bool_eq<'a>(&self, t: &'a E) -> Option<(&'a E, bool, bool)> {
        let Id(ty, lhs, rhs) = &**t else { return None };
        if self.bool_ty.is_none() || !matches!(**ty, Const(id, _) if Some(id) == self.bool_ty) { return None }
        if let Some(yes) = self.bool_lit(rhs) { Some((lhs, yes, false)) }
        else { self.bool_lit(lhs).map(|yes| (rhs, yes, true)) }
    }

    /// The numbers in a claim, or nothing if it isn't one.
    fn numbers(&self, t: &E, out: &mut Vec<E>) -> bool {
        if let Some((p, q)) = self.pair(t, self.or).or_else(|| self.pair(t, self.and)) {
            return self.numbers(p, out) && self.numbers(q, out)
        }
        match &**t {
            Pi(p, e) => never(e) && self.numbers(p, out),
            Id(ty, a, b) if matches!(**ty, Nat) => { self.terms(a, out); self.terms(b, out); true }
            _ => if let Some((a, b)) = self.pair(t, Some(self.le)).or_else(|| self.pair(t, Some(self.lt))) {
                self.terms(a, out);
                self.terms(b, out);
                true
            } else { false }
        }
    }

    fn terms(&self, t: &E, out: &mut Vec<E>) {
        if let Some((a, b)) = [Some(self.add), Some(self.mul)].into_iter().find_map(|id| self.pair(t, id)) {
            self.terms(a, out);
            return self.terms(b, out)
        }
        match &**t {
            Succ(x) => self.terms(x, out),
            Zero | NatLit(_) | NatBig(_) => {}
            _ => out.push(t.clone()),
        }
    }

    fn rule(&self, id: u32, levels: usize, ty: &E) -> Result<Rule> {
        let (mut doms, mut body) = (vec![], ty.clone());
        while let Pi(a, b) = &*body {
            if never(b) { break }
            doms.push(a.clone());
            body = b.clone();
        }
        let params = doms.len();
        // Whether a term under `depth` parameters names those before `known`.
        let covers = |t: &E, depth: usize, known: usize| (0..known).all(|i| mentions(t, (depth - 1 - i) as u32));
        let mut terms = vec![];
        if self.numbers(&body, &mut terms) {
            if let Some(t) = terms.into_iter().find(|t| matches!(**t, App(..)) && covers(t, params, params)) {
                // Any proof can stand in bars, so what is in there determines nothing.
                let bare = without_proofs(&t);
                if !covers(&bare, params, params) {
                    return Err(err("`omega` can't tell when to use this theorem: a proof that it takes only occurs in bars, where any other proof can stand. Take it in bars too, as `h: ∥i < n∥`"))
                }
                return Ok(Rule { id, kind: Use::Term, params, levels, trigger: t, claim: body })
            }
            if let Some(t) = doms.pop() && covers(&t, params - 1, params - 1) {
                return Ok(Rule { id, kind: Use::Assumption, params, levels, trigger: t, claim: body })
            }
            return Err(err("`omega` can't tell when to use this theorem: no term in it, and not its last assumption, determines all parameters"))
        }
        if let Some(claim) = doms.pop() && self.numbers(&claim, &mut vec![]) && covers(&body, params, params - 1) && !mentions(&body, 0) {
            let trigger = k::Fuel::new(GAS).sub(&body, &Zero.expr())?;
            return Ok(Rule { id, kind: Use::Goal, params, levels, trigger, claim })
        }
        Err(err("expected a theorem about numbers: `<`, `<=`, `==`, `¬`, `And` and `Or` of them"))
    }
}

/// The names in the term that makes a theorem apply. Without them in scope,
/// it can't. An `instance` without a name can't be looked up, so it isn't here.
pub(crate) fn triggers(module: &super::super::Module, id: u32, ty: &E) -> Result<Vec<String>> {
    let signature = Signature::of(module).ok_or_else(|| err(super::super::omega::MISSING_ARITHMETIC))?;
    let rule = signature.rule(id, usize::from(module.arity(id)), ty)?;
    fn constants(t: &E, out: &mut Vec<u32>) {
        if let Const(i, _) = **t && !out.contains(&i) { out.push(i) }
        let _ = t.map(out, |out, x, _| { constants(x, out); Ok(x.clone()) }, |_, l| Ok(l.clone()));
    }
    let mut ids = vec![];
    constants(&rule.trigger, &mut ids);
    Ok(ids.into_iter().map(|i| module.global_name(i)).filter(|name| !name.contains('$')).collect())
}

struct Match { args: Vec<Option<E>>, levels: Vec<Option<L>> }

impl Match {
    /// Whether `t` is the pattern with terms for its variables.
    fn matches(&mut self, pattern: &E, t: &E, scope: usize) -> bool {
        match (&**pattern, &**t) {
            (Var(i), _) => {
                let Some(slot) = scope.checked_sub(1 + *i as usize).and_then(|i| self.args.get_mut(i)) else { return false };
                match slot {
                    Some(old) => old == t,
                    None => { *slot = Some(t.clone()); true }
                }
            }
            (App(f, a), App(g, b)) => self.matches(f, g, scope) && self.matches(a, b, scope),
            (Id(p, a, b), Id(q, c, d)) => self.matches(p, q, scope) && self.matches(a, c, scope) && self.matches(b, d, scope),
            (Pi(p, e), Pi(q, n)) if never(e) && never(n) => self.matches(p, q, scope),
            (Const(i, ls), Const(j, ms)) => i == j && ls.len() == ms.len()
                && ls.iter().zip(ms).all(|(l, m)| {
                    let Some(slot) = (0..self.levels.len()).find(|&p| *l == L::param(p as u16)) else { return l == m };
                    match &self.levels[slot] {
                        Some(old) => old == m,
                        None => { self.levels[slot] = Some(m.clone()); true }
                    }
                }),
            _ => pattern == t,
        }
    }
}

#[derive(Clone)]
struct Unknown {
    term: E,
    /// Other convertible spellings merged into this unknown, so `Use::Term` rules still fire on them.
    aliases: Vec<E>,
    reduced: Option<E>,
    /// The words of a large literal.
    literal: Option<Vec<u64>>,
}

/// A term with a small value, and the proof of `value == term`. The kernel
/// would take long to compute it.
#[derive(Clone)]
struct Value { term: E, value: u64, proof: E }

/// A linear relation between the unknowns, and its proof.
#[derive(Clone)]
struct Known { claim: E, proof: E }

/// Two cases, in the terms of the source, and the proof of one of them.
#[derive(Clone)]
struct Choice { claim: E, proof: E, sides: std::rc::Rc<[Reading; 2]> }

/// What an assumption says. In a side of a choice, `CASE` proves it.
#[derive(Clone, Default)]
struct Reading { known: Vec<Known>, choices: Vec<Choice>, unknowns: Vec<usize> }

/// What the assumptions around a goal say, as it was read once.
#[derive(Clone)]
pub(in crate) struct Read {
    /// The assumptions and their universes, if other goals can use this.
    around: Option<(Vec<E>, u16)>,
    unknowns: Vec<Unknown>,
    values: Vec<Value>,
    assumed: Vec<Reading>,
    /// The goal, for another try of the same one.
    wanted: Option<E>,
    saw_bool: bool,
}

/// Numbers for the unknowns.
type Model = [(usize, i128)];

struct Problem<'a> {
    laws: &'a NatPrelude,
    env: &'a k::Draft,
    signature: Signature,
    rules: &'a [Rule],
    domains: &'a [E],
    universes: u16,
    unknowns: Vec<Unknown>,
    values: Vec<Value>,
    module: &'a super::super::Module,
    fields: [Option<u32>; 2],
    cases: usize,
    how: How,
    goal_level: Option<L>,
    saw_bool: bool,
}

/// What to try. Each needs more work than the one before it, and most proofs
/// need none of it.
#[derive(Clone, Copy, Default, PartialEq)]
struct How {
    /// Reflect `Bool` / `Decide` hypotheses (`b = true`, `Bool::IsTrue(b)`, etc.).
    bools: bool,
    /// Use every assumption, not only those that share an unknown with the goal.
    all: bool,
    /// Compute with large literals, and not only with their order. The small
    /// kernel counts up to them, so it can't check such a proof.
    exact: bool,
}

/// Why a search stopped, with the numbers that fit everything known.
enum Failure { Fits(Vec<(usize, i128)>), Other(Box<Error>) }

impl From<Box<Error>> for Failure { fn from(e: Box<Error>) -> Self { Failure::Other(e) } }
impl From<k::Error> for Failure { fn from(e: k::Error) -> Self { Failure::Other(e.into()) } }

pub(crate) fn up(t: &E, by: usize) -> k::Result<E> { k::Fuel::new(GAS).shift(t, by, 0) }

impl Problem<'_> {
    fn unknown(&mut self, term: E, reduced: Option<E>, literal: Option<Vec<u64>>) -> E {
        let same = |u: &Unknown| u.term == term || u.aliases.contains(&term)
            || reduced.is_some() && u.reduced == reduced
            || literal.is_some() && u.literal == literal;
        let found = self.unknowns.iter().position(same)
            .or_else(|| if literal.is_none() { self.convertible(&term).or_else(|| self.convertible(reduced.as_ref()?)) } else { None });
        let i = match found {
            Some(i) => {
                let u = &mut self.unknowns[i];
                if literal.is_none() && u.literal.is_none() && u.term != term && !u.aliases.contains(&term) {
                    u.aliases.push(term);
                }
                i
            }
            None => {
                self.unknowns.push(Unknown { term, aliases: vec![], reduced, literal });
                self.unknowns.len() - 1
            }
        };
        Const(FIRST - i as u32, vec![]).expr()
    }

    /// An unknown with the same head and equal arguments. Give up on a hard comparison.
    fn convertible(&self, t: &E) -> Option<usize> {
        let Const(head, _) = **t.spine().0 else { return None };
        self.unknowns.iter().position(|u| u.literal.is_none() && std::iter::once(&u.term).chain(&u.reduced).any(|x| {
            if constant(x) != Some(head) { return false }
            let scope = needed_scope(self.domains, &[x, t]);
            let close = |t: &E| bind(&scope, t.clone(), true);
            self.env.def_eq(self.universes, &close(x), &close(t), 100_000) == Ok(true)
        }))
    }

    /// A theorem about this term, applied to it.
    fn applied(&self, kind: Use, t: &E, proof: Option<&E>) -> Result<Option<(E, E, usize)>> {
        for (at, rule) in self.rules.iter().enumerate().filter(|(_, r)| r.kind == kind) {
            if let Some((claim, proof)) = applied(rule, t, proof)? { return Ok(Some((claim, proof, at))) }
        }
        Ok(None)
    }

    /// The value of a closed number, from the kernel that computes with
    /// literals of any size.
    fn value(&self, t: &E) -> Option<E> {
        let (mut t, mut over, mut fuel) = (t.clone(), 0u64, k::Fuel::new(GAS));
        // It can come one successor at a time, as the length of a list does.
        loop {
            let value = self.module.db.borrow_mut().evaluate(self.universes, &[], &t, &mut fuel);
            self.module.count_opened("facts");
            let value = value.ok()?;
            match &*value {
                Succ(x) => (t, over) = (x.clone(), over + 1),
                Zero => return Some(NatLit(over).expr()),
                NatLit(n) => return n.checked_add(over).map(|n| NatLit(n).expr()),
                NatBig(_) if over == 0 => return Some(value),
                _ => return None,
            }
        }
    }

    /// A word's literal, for which a theorem says what it holds.
    fn stated_value(&mut self, t: &E, value: u64) -> Option<E> {
        let at = self.values.iter().position(|v| v.term == *t).or_else(|| {
            let [to_nat, of_nat] = ["BitVec::to_nat", "BitVec::of_nat"].map(|name| self.module.library("std::data::bitvec::core", name));
            let law = self.module.library("std::data::bitvec::facts", "BitVec::literal_value")?;
            let (width, word) = self.signature.pair(t, to_nat)?;
            let (_, x) = self.signature.pair(word, of_nat)?;
            let written = matches!(**x, NatLit(m) if m == value) || matches!(**x, Zero);
            let (NatLit(n), true) = (&**width, written) else { return None };
            let j = u64::from(u64::BITS - value.leading_zeros());
            if j > *n { return None }
            let yes = truth(&self.env.decl(law).ok()?.ty)?;
            let proof = Const(law, vec![]).expr().apps([NatLit(j).expr(), width.clone(), x.clone(), yes.clone(), yes]);
            self.values.push(Value { term: t.clone(), value, proof });
            Some(self.values.len() - 1)
        })?;
        Some(Const(VALUE - at as u32, vec![]).expr())
    }

    /// A factor or a summand, such as the two `pow(2, 9)` in what a shift by 9
    /// does. A theorem says what they are. Without it, the small kernel would
    /// open `x` to see that `mul(pow(2, 9), x)` is `mul(512, x)`.
    fn part(&mut self, t: &E, d: usize) -> Result<E> {
        let pow = self.module.library("std::num::nat", "pow");
        if let Some((base, n)) = self.signature.pair(t, pow) && let (NatLit(2), NatLit(_)) = (&**base, &**n)
            && let Some(law) = self.module.library("std::num::facts", "Nat::power_value")
            && let Some(v) = self.value(t) && let NatLit(value) = *v && value <= LARGE
        {
            let at = self.values.iter().position(|v| v.term == *t).unwrap_or_else(|| {
                let proof = Const(law, vec![]).expr().apps([n.clone(), v.clone(), Refl(Nat.expr(), v.clone()).expr()]);
                self.values.push(Value { term: t.clone(), value, proof });
                self.values.len() - 1
            });
            return Ok(Const(VALUE - at as u32, vec![]).expr())
        }
        self.number(t, d)
    }

    /// The value that stands for a term, if `t` is one of `values`.
    fn valued(&self, t: &E) -> Option<&Value> {
        if let Const(i, _) = **t { VALUE.checked_sub(i).and_then(|i| self.values.get(i as usize)) } else { None }
    }

    /// A relation with literals for those terms.
    fn plain(&self, t: &E) -> k::Result<E> {
        if let Some(v) = self.valued(t) { return Ok(NatLit(v.value).expr()) }
        Ok(t.map(&mut (), |_, x, _| self.plain(x), |_, l| Ok(l.clone()))?.expr())
    }

    /// From a proof about the values to one about the terms, one at a time.
    fn along_values(&self, mut proof: E, claim: &E) -> k::Result<E> {
        // `at` picks what to show for each value that occurs.
        fn show(p: &Problem<'_>, t: &E, depth: u32, at: &dyn Fn(usize, u32) -> E) -> k::Result<E> {
            if let Const(i, _) = **t && p.valued(t).is_some() { return Ok(at((VALUE - i) as usize, depth)) }
            Ok(t.map(&mut (), |_, x, d| show(p, x, depth + d, at), |_, l| Ok(l.clone()))?.expr())
        }
        for (i, v) in self.values.iter().enumerate() {
            let there = std::cell::Cell::new(false);
            let goal = show(self, &up(claim, 2)?, 0, &|j, depth| match j.cmp(&i) {
                std::cmp::Ordering::Less => self.values[j].term.clone(),
                std::cmp::Ordering::Equal => { there.set(true); var(1 + depth as usize) }
                std::cmp::Ordering::Greater => NatLit(self.values[j].value).expr(),
            })?;
            if !there.get() { continue }
            let same = Id(Nat.expr(), NatLit(v.value).expr(), var(0)).expr();
            proof = J(Lam(Nat.expr(), Lam(same, goal).expr()).expr(), proof, v.proof.clone()).expr();
        }
        Ok(proof)
    }

    /// Whether `t` can be `x` if the unknowns have these values. The search
    /// takes a product, quotient or remainder for a number of its own.
    fn fits(&self, t: &E, x: i128, values: &[(usize, i128)]) -> Result<bool> {
        let mut t = t.clone();
        let [div, rem] = ["div", "mod"].map(|name| self.module.library("std::num::nat", name));
        let of = |t: &E, id| self.signature.pair(t, id).map(|(a, b)| (self.valued_at(a, values), self.valued_at(b, values)));
        for _ in 0..NAMES {
            if let Some(factors) = of(&t, Some(self.signature.mul)) {
                return Ok(match factors {
                    (Some(a), Some(b)) => a.checked_mul(b) == Some(x),
                    (Some(a), None) | (None, Some(a)) => x == 0 || a != 0 && x % a == 0,
                    (None, None) => true,
                })
            }
            if let Some((a, b)) = of(&t, div) { return Ok(a.zip(b).is_none_or(|(a, b)| x == a.checked_div(b).unwrap_or(0))) }
            if let Some((a, b)) = of(&t, rem) { return Ok(a.zip(b).is_none_or(|(a, b)| x == a.checked_rem(b).unwrap_or(a))) }
            match unfolded(self.env, &t)? { Some(next) => t = next, None => break }
        }
        Ok(true)
    }

    fn valued_at(&self, t: &E, values: &[(usize, i128)]) -> Option<i128> {
        if let Some(&(_, x)) = values.iter().find(|(i, _)| self.unknowns[*i].term == *t || self.unknowns[*i].aliases.contains(t)) { return Some(x) }
        match &**t {
            Zero => Some(0),
            NatLit(n) => Some((*n).into()),
            Succ(x) => self.valued_at(x, values)?.checked_add(1),
            _ => {
                let of = |id| self.signature.pair(t, Some(id)).and_then(|(a, b)| self.valued_at(a, values).zip(self.valued_at(b, values)));
                if let Some((a, b)) = of(self.signature.add) { return a.checked_add(b) }
                of(self.signature.mul).and_then(|(a, b)| a.checked_mul(b))
            }
        }
    }

    /// Whether this is arithmetic or a term that a theorem is about, maybe
    /// after some more names. A product of unknowns is arithmetic too: what it
    /// reduces to is of no use.
    fn about(&mut self, t: &E, d: usize) -> Result<bool> {
        let mut t = t.clone();
        for _ in 0..NAMES {
            if self.signature.pair(&t, Some(self.signature.mul)).is_some() || self.linear(&t, d)?.is_some() || self.applied(Use::Term, &t, None)?.is_some() { return Ok(true) }
            match unfolded(self.env, &t)? { Some(next) => t = next, None => return Ok(false) }
        }
        Ok(false)
    }

    fn number(&mut self, t: &E, d: usize) -> Result<E> {
        if d > 200 { return Err(Error::kernel(k::Error::Fuel, "omega: exhausted fuel or structural limit")) }
        if t.loose_bvars() == 0 && !matches!(**t, Zero | NatLit(_) | NatBig(_)) && let Some(value) = self.value(t) {
            // A large one keeps its spelling. Few proofs need its value.
            let large = match &*value {
                NatLit(n) if *n > LARGE => vec![*n],
                NatBig(n) => n.clone(),
                NatLit(n) if let Some(x) = self.stated_value(t, *n) => return Ok(x),
                _ => return self.number(&value, d + 1),
            };
            return Ok(self.unknown(t.clone(), None, Some(large)))
        }
        if let Some(t) = self.linear(t, d)? { return Ok(t) }
        // Before a theorem about every instance finds this one.
        if let Some(t) = known_field(self.env, t)? { return self.number(&t, d + 1) }
        if self.unknowns.iter().any(|u| u.term == *t || u.aliases.contains(t)) || self.applied(Use::Term, t, None)?.is_some() {
            return Ok(self.unknown(t.clone(), None, None))
        }
        // This would only take off one term after the other.
        if self.signature.pair(t, Some(self.signature.mul)).is_some() { return Ok(self.unknown(t.clone(), None, None)) }
        // A name for something known, such as a measure. Reducing it all the
        // way would unfold what is known as well.
        if let Some(t) = unfolded(self.env, t)? && self.about(&t, d)? { return self.number(&t, d + 1) }
        let reduced = match self.env.whnf_in(self.universes, &needed_scope(self.domains, &[t]), t, SHORT) {
            Ok(x) => super::super::omega::predecessors(&x, self.env, &mut k::Fuel::new(GAS))?,
            Err(k::Error::Fuel | k::Error::Depth) => t.clone(),
            Err(e) => return Err(e.into()),
        };
        if reduced != *t && let Some(x) = self.linear(&reduced, d)? { return Ok(x) }
        Ok(self.unknown(t.clone(), Some(reduced), None))
    }

    /// `64 * n`, if reduction made `n + 63 * n` of it. Without this, the product
    /// would come apart into 64 sums, which the search can't handle.
    fn product(&self, n: &E, rest: &E) -> Result<Option<E>> {
        let ElimNat(_, _, _, count) = &**rest else { return Ok(None) };
        let NatLit(count) = **count else { return Ok(None) };
        let times = |k| Const(self.signature.mul, vec![]).expr().apps([NatLit(k).expr(), n.clone()]);
        let Some(whole) = count.checked_add(1) else { return Ok(None) };
        Ok((unfolded(self.env, &times(count))?.as_ref() == Some(rest)).then(|| times(whole)))
    }

    fn linear(&mut self, t: &E, d: usize) -> Result<Option<E>> {
        let binary = |id: u32, a: E, b: E| Const(id, vec![]).expr().apps([a, b]);
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.add)) {
            return Ok(Some(binary(self.signature.add, self.part(a, d + 1)?, self.part(b, d + 1)?)))
        }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.mul)) {
            let (a, b) = (self.part(a, d + 1)?, self.part(b, d + 1)?);
            // A large factor counts with its value, unless the other one is large too.
            let factor = |t: &E| match **t {
                Const(i, _) => self.unknowns.get((FIRST - i) as usize).and_then(|u| match u.literal.as_deref() { Some(&[n]) => Some(NatLit(n).expr()), _ => None }),
                _ => None,
            };
            let (a, b) = match (factor(&a), factor(&b)) { (Some(a), None) => (a, b), (None, Some(b)) => (a, b), _ => (a, b) };
            let literal = |t: &E| matches!(**t, Zero | NatLit(_)) || self.valued(t).is_some();
            return Ok(if literal(&a) || literal(&b) { Some(binary(self.signature.mul, a, b)) } else { None })
        }
        Ok(Some(match &**t {
            Zero => t.clone(),
            NatLit(n) if *n <= LARGE => t.clone(),
            NatLit(n) => self.unknown(t.clone(), None, Some(vec![*n])),
            NatBig(n) => self.unknown(t.clone(), None, Some(n.clone())),
            Succ(x) => Succ(self.number(x, d + 1)?).expr(),
            App(f, a) if let ElimNat(_, _, _, b) = &**f && nat_sub(a.clone(), b.clone()) == *t =>
                nat_sub(self.number(a, d + 1)?, self.number(b, d + 1)?),
            // An addition that reduction unfolded, known_field, and that is stuck on `n`.
            ElimNat(_, base, step, n) if matches!(&**step, Lam(_, x) if matches!(&**x, Lam(_, x)
                if matches!(&**x, Succ(x) if matches!(**x, Var(0))))) => {
                if let Some(whole) = self.product(n, base)? { return self.linear(&whole, d) }
                binary(self.signature.add, self.number(n, d + 1)?, self.number(base, d + 1)?)
            }
            _ => {
                let plain = match super::super::omega::predecessors(t, self.env, &mut k::Fuel::new(SHORT)) {
                    Err(k::Error::Fuel | k::Error::Depth) => return Ok(None),
                    plain => plain?,
                };
                if plain == *t { return Ok(None) }
                return self.linear(&plain, d + 1)
            }
        }))
    }

    /// The relation of numbers that a proposition states.
    fn relation(&mut self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let mut t = el.beta(t, true, self.domains)?;
        if let Some(open) = known_field(self.env, &t)? { t = el.beta(&open, true, self.domains)?; }
        Ok(match &*t {
            Empty(_) => Some(t),
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta(e, true, &[])?) =>
                self.relation(p, el)?.map(|p| Pi(p, Empty(L::zero()).expr()).expr()),
            Id(ty, a, b) => {
                if !matches!(**ty, Nat) && !matches!(*el.beta(ty, true, self.domains)?, Nat) { return Ok(None) }
                Some(Id(Nat.expr(), self.number(a, 0)?, self.number(b, 0)?).expr())
            }
            _ => {
                let Some((id, (a, b))) = [self.signature.le, self.signature.lt].into_iter()
                    .find_map(|id| self.signature.pair(&t, Some(id)).map(|p| (id, p))) else { return Ok(None) };
                Some(Const(id, vec![]).expr().apps([self.number(a, 0)?, self.number(b, 0)?]))
            }
        })
    }

    /// Take apart what is assumed.
    fn read(&mut self, claim: &E, proof: &E, out: &mut Reading, el: &mut Elab<'_, '_>) -> Result<bool> {
        self.read_at(claim, proof, out, el, &mut vec![], 0)
    }

    fn read_at(&mut self, claim: &E, proof: &E, out: &mut Reading, el: &mut Elab<'_, '_>, seen: &mut Vec<E>, depth: usize) -> Result<bool> {
        if depth >= READ_DEPTH { return Ok(false) }
        // Catch `Bool::IsTrue(b)` before `stated` unfolds it to a `Bool::rec` over `Unit`/`Empty`.
        let whole = el.beta(claim, false, self.domains)?;
        if let Some(b) = self.signature.unary(&whole, self.signature.is_true) {
            if !self.how.bools { self.saw_bool = true; return Ok(false) }
            if let (Some(bool_id), Some(tru), Some(law)) = (self.signature.bool_ty, self.signature.bool_const(true), self.module.library("std::core::bool", "eq_true_of_is_true")) {
                let eq_claim = Id(Const(bool_id, vec![]).expr(), b.clone(), tru).expr();
                let eq_proof = self.at_zero(law).apps([b.clone(), proof.clone()]);
                return self.read_at(&eq_claim, &eq_proof, out, el, seen, depth + 1)
            }
        }
        let stated = el.stated(claim, self.domains)?;
        if !seen.contains(&stated) && let Some((claim, proof, _)) = self.applied(Use::Assumption, &stated, Some(proof))? {
            seen.push(stated);
            let res = self.read_at(&claim, &proof, out, el, seen, depth + 1);
            seen.pop();
            return res
        }
        if let Some((p, q)) = self.signature.pair(&whole, self.signature.and) {
            let Const(_, ls) = &**whole.spine().0 else { return Ok(false) };
            let mut found = false;
            for (field, part) in self.fields.into_iter().zip([p, q]) {
                let Some(field) = field else { return Ok(false) };
                let proof = Const(field, ls.clone()).expr().apps([p.clone(), q.clone(), proof.clone()]);
                found |= self.read_at(part, &proof, out, el, seen, depth + 1)?;
            }
            return Ok(found)
        }
        if let Some((p, q)) = self.signature.pair(&whole, self.signature.or) {
            let mut sides = [Reading::default(), Reading::default()];
            for (case, side) in [p, q].into_iter().zip(&mut sides) {
                if !self.read_at(case, &Const(CASE, vec![]).expr(), side, el, seen, depth + 1)? { return Ok(false) }
                out.unknowns.extend(&side.unknowns);
            }
            out.choices.push(Choice { claim: whole.clone(), proof: proof.clone(), sides: sides.into() });
            return Ok(true)
        }
        if let Some(parts) = self.denied(&whole, &stated, proof, el)? {
            let mut found = false;
            for (claim, proof) in parts { found |= self.read_at(&claim, &proof, out, el, seen, depth + 1)?; }
            return Ok(found)
        }
        if let Some((bit, yes, flipped)) = self.signature.bool_eq(&stated) && !seen.contains(&stated) {
            if !self.how.bools { self.saw_bool = true; return Ok(false) }
            let Some(bool_id) = self.signature.bool_ty else { return Ok(false) };
            let bool_ty = Const(bool_id, vec![]).expr();
            let norm_proof = if flipped {
                let Some(symm) = self.module.library("std::core::logic", "Eq::symm") else { return Ok(false) };
                let Some(lit) = self.signature.bool_const(yes) else { return Ok(false) };
                self.at_zero(symm).apps([bool_ty.clone(), lit, bit.clone(), proof.clone()])
            } else { proof.clone() };
            if let Some(shape) = el.classify_bit(bit, self.signature, self.domains)? {
                seen.push(stated.clone());
                let res = self.read_bool_shape(shape, yes, &bool_ty, &norm_proof, out, el, seen, depth + 1);
                seen.pop();
                return res
            }
        }
        let Some(claim) = self.relation(&whole, el)? else { return Ok(false) };
        mentioned(&claim, &mut out.unknowns);
        out.known.push(Known { claim, proof: proof.clone() });
        Ok(true)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_bool_shape(
        &mut self, shape: BitShape, yes: bool, bool_ty: &E, proof: &E,
        out: &mut Reading, el: &mut Elab<'_, '_>, seen: &mut Vec<E>, depth: usize,
    ) -> Result<bool> {
        let Some(tru) = self.signature.bool_const(true) else { return Ok(false) };
        let Some(fls) = self.signature.bool_const(false) else { return Ok(false) };
        let eq_bool = |x: &E, v: bool| Id(bool_ty.clone(), x.clone(), if v { tru.clone() } else { fls.clone() }).expr();
        let bool_law = |name| self.module.library("std::core::bool", name).map(|id| self.at_zero(id));
        match shape {
            BitShape::Literal(v) if v != yes => {
                let name = if v { "impossible_tf" } else { "impossible_ft" };
                let Some(id) = self.module.library("std::core::bool", name) else { return Ok(false) };
                let empty = Empty(L::zero()).expr();
                let absurd = self.at_zero(id).apps([empty.clone(), proof.clone()]);
                out.known.push(Known { claim: empty, proof: absurd });
                Ok(true)
            }
            BitShape::Literal(_) => Ok(false),
            BitShape::Decided(claim, dec, lvl) => {
                let name = if yes { "Decide::bit_true" } else { "Decide::bit_false" };
                let Some(id) = self.module.library("std::core::bool", name) else { return Ok(false) };
                let reflected_proof = self.at_level(id, &lvl).apps([claim.clone(), dec, proof.clone()]);
                let reflected_claim = if yes { claim } else { Pi(claim, Empty(L::zero()).expr()).expr() };
                self.read_at(&reflected_claim, &reflected_proof, out, el, seen, depth)
            }
            BitShape::Not(a) => {
                let Some(law) = bool_law(if yes { "Bool::not_true_split" } else { "Bool::not_false_split" }) else { return Ok(false) };
                let p = law.apps([a.clone(), proof.clone()]);
                self.read_at(&eq_bool(&a, !yes), &p, out, el, seen, depth)
            }
            BitShape::And(a, b) => {
                if yes {
                    let (Some(and_id), Some(law)) = (self.signature.and, bool_law("Bool::and_true_split")) else { return Ok(false) };
                    let c = self.at_zero(and_id).apps([eq_bool(&a, true), eq_bool(&b, true)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                } else {
                    let (Some(or_id), Some(law)) = (self.signature.or, bool_law("Bool::and_false_split")) else { return Ok(false) };
                    let c = self.at_zero(or_id).apps([eq_bool(&a, false), eq_bool(&b, false)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                }
            }
            BitShape::Or(a, b) => {
                if yes {
                    let (Some(or_id), Some(law)) = (self.signature.or, bool_law("Bool::or_true_split")) else { return Ok(false) };
                    let c = self.at_zero(or_id).apps([eq_bool(&a, true), eq_bool(&b, true)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                } else {
                    let (Some(and_id), Some(law)) = (self.signature.and, bool_law("Bool::or_false_split")) else { return Ok(false) };
                    let c = self.at_zero(and_id).apps([eq_bool(&a, false), eq_bool(&b, false)]);
                    let p = law.apps([a, b, proof.clone()]);
                    self.read_at(&c, &p, out, el, seen, depth)
                }
            }
            BitShape::Also(a, then) if yes => {
                let Some(left_law) = self.module.library("std::core::condition", "Condition::also_left").map(|id| self.at_zero(id)) else { return Ok(false) };
                let right_law = self.module.library("std::core::condition", "Condition::also_right").map(|id| self.at_zero(id));
                let left_p = left_law.apps([a.clone(), then.clone(), proof.clone()]);
                let mut found = self.read_at(&eq_bool(&a, true), &left_p, out, el, seen, depth)?;
                if !has_case(proof) && let Some(right_law) = right_law {
                    let right_p = right_law.apps([a, then.clone(), proof.clone()]);
                    let right_b = el.beta(&then.app(left_p), false, self.domains)?;
                    found |= self.read_at(&eq_bool(&right_b, true), &right_p, out, el, seen, depth)?;
                }
                Ok(found)
            }
            BitShape::Unless(a, then) if !yes => {
                let Some(left_law) = self.module.library("std::core::condition", "Condition::unless_left").map(|id| self.at_zero(id)) else { return Ok(false) };
                let right_law = self.module.library("std::core::condition", "Condition::unless_right").map(|id| self.at_zero(id));
                let left_p = left_law.apps([a.clone(), then.clone(), proof.clone()]);
                let mut found = self.read_at(&eq_bool(&a, false), &left_p, out, el, seen, depth)?;
                if !has_case(proof) && let Some(right_law) = right_law {
                    let right_p = right_law.apps([a, then.clone(), proof.clone()]);
                    let right_b = el.beta(&then.app(left_p), false, self.domains)?;
                    found |= self.read_at(&eq_bool(&right_b, false), &right_p, out, el, seen, depth)?;
                }
                Ok(found)
            }
            BitShape::Also(..) | BitShape::Unless(..) => Ok(false),
        }
    }

    /// What `¬(P ∨ Q)`, `¬(P ∧ Q)`, `¬¬P`, and negated `Bool` claims say without the `¬` outside.
    fn denied(&mut self, whole: &E, claim: &E, proof: &E, el: &Elab<'_, '_>) -> Result<Option<Vec<(E, E)>>> {
        // Catch `¬Bool::IsTrue(b)` before `Bool::IsTrue` unfolds.
        if let Some(raw_inner) = self.negated_shallow(whole, el)? {
            let raw_inner = el.beta(&raw_inner, false, self.domains)?;
            if let Some(b) = self.signature.unary(&raw_inner, self.signature.is_true) {
                if !self.how.bools { self.saw_bool = true; return Ok(None) }
                if let (Some(bool_id), Some(fls), Some(law)) = (self.signature.bool_ty, self.signature.bool_const(false), self.module.library("std::core::bool", "eq_false_of_not_is_true")) {
                    let eq_claim = Id(Const(bool_id, vec![]).expr(), b.clone(), fls).expr();
                    let eq_proof = self.at_zero(law).apps([b.clone(), proof.clone()]);
                    return Ok(Some(vec![(eq_claim, eq_proof)]))
                }
            }
        }
        let Some(inner) = self.negated(claim, el)? else { return Ok(None) };
        let inner = el.beta(&inner, false, self.domains)?;
        // `¬(b = true)` -> `b = false`; `¬(b = false)` -> `b = true` (including flipped).
        if let Some((b, yes, flipped)) = self.signature.bool_eq(&inner) {
            if !self.how.bools { self.saw_bool = true; return Ok(None) }
            if let (Some(bool_id), Some(tru), Some(fls)) = (self.signature.bool_ty, self.signature.bool_const(true), self.signature.bool_const(false)) {
                let bool_ty = Const(bool_id, vec![]).expr();
                let norm_proof = if flipped {
                    let Some(symm) = self.module.library("std::core::logic", "Eq::symm") else { return Ok(None) };
                    let lit = if yes { tru.clone() } else { fls.clone() };
                    // λ (e: b = lit) => proof(Eq::symm(Bool, b, lit, e))
                    let dom = Id(bool_ty.clone(), b.clone(), lit.clone()).expr();
                    let sym = self.at_zero(symm).apps([bool_ty.clone(), up(b, 1)?, lit, var(0)]);
                    Lam(dom, up(proof, 1)?.app(sym)).expr()
                } else { proof.clone() };
                if yes {
                    if let Some(law) = self.module.library("std::core::bool", "Bool::eq_false_of_not_true") {
                        return Ok(Some(vec![(Id(bool_ty, b.clone(), fls).expr(), self.at_zero(law).apps([b.clone(), norm_proof]))]))
                    }
                } else if let Some(p) = eq_true_of_not_false(self.module, self.signature, b, norm_proof) {
                    return Ok(Some(vec![(Id(bool_ty, b.clone(), tru).expr(), p)]))
                }
            }
        }
        let not = |p: &E| Pi(p.clone(), Empty(L::zero()).expr()).expr();
        let law = |name| self.module.library("std::core::condition", name).map(|id| self.at_zero(id));
        if let Some((p, q)) = self.signature.pair(&inner, self.signature.or) {
            let (Some(left), Some(right)) = (law("Condition::not_left"), law("Condition::not_right")) else { return Ok(None) };
            return Ok(Some([(p, left), (q, right)].map(|(part, law)| (not(part), law.apps([p.clone(), q.clone(), proof.clone()]))).to_vec()))
        }
        if let Some((p, q)) = self.signature.pair(&inner, self.signature.and) {
            let (Some(or), Some(law)) = (self.signature.or, law("Condition::not_both")) else { return Ok(None) };
            let Some(d) = self.decision(p, el)? else { return Ok(None) };
            return Ok(Some(vec![(self.at_zero(or).apps([not(p), not(q)]), law.apps([p.clone(), q.clone(), d, proof.clone()]))]))
        }
        if let Some(p) = self.negated(&inner, el)? {
            let (Some(law), Some(d)) = (law("Condition::not_not"), self.decision(&p, el)?) else { return Ok(None) };
            return Ok(Some(vec![(p.clone(), law.apps([p, d, proof.clone()]))]))
        }
        Ok(None)
    }

    /// `P`, for `¬P` without unfolding `P` itself.
    fn negated_shallow(&self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        if let Some(not_id) = self.module.library("std::core::logic", "Not")
            && let Some(p) = self.signature.unary(t, Some(not_id))
        {
            return Ok(Some(p.clone()))
        }
        Ok(match &**t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    /// `P`, for `¬P`.
    fn negated(&self, t: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let t = el.beta(t, true, self.domains)?;
        Ok(match &*t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&el.beta(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    fn at_zero(&self, id: u32) -> E { Const(id, vec![L::zero(); usize::from(self.module.arity(id))]).expr() }

    fn at_level(&self, id: u32, level: &L) -> E { Const(id, vec![level.clone(); usize::from(self.module.arity(id))]).expr() }

    /// The instance of `Decide` for a claim about numbers or booleans.
    fn decision(&self, claim: &E, el: &Elab<'_, '_>) -> Result<Option<E>> {
        let known = |home: &str, name: &str| self.module.library(home, name).map(|id| self.at_zero(id));
        let whole = el.beta(claim, false, self.domains)?;
        if let Some(b) = self.signature.unary(&whole, self.signature.is_true) {
            return Ok(known("std::core::bool", "Decide::bool_dec").map(|law| law.app(b.clone())))
        }
        for (id, name) in [(self.signature.and, "Decide::and_dec"), (self.signature.or, "Decide::or_dec")] {
            let Some((p, q)) = self.signature.pair(&whole, id) else { continue };
            let (Some(law), Some(a), Some(b)) = (known("std::core::bool", name), self.decision(p, el)?, self.decision(q, el)?) else { return Ok(None) };
            return Ok(Some(law.apps([p.clone(), q.clone(), a, b])))
        }
        if let Some(p) = self.negated(&whole, el)? {
            let (Some(law), Some(d)) = (known("std::core::bool", "Decide::not_dec"), self.decision(&p, el)?) else { return Ok(None) };
            return Ok(Some(law.apps([p, d])))
        }
        let t = el.beta(claim, true, self.domains)?;
        let numbers = |a: &E, b: &E, name| Ok(known("std::core::condition", name).map(|law| law.apps([a.clone(), b.clone()])));
        if let Some((a, b)) = self.signature.pair(&t, Some(self.signature.le)) { return numbers(a, b, "Nat::le_decide") }
        if let Some((a, b)) = self.signature.pair(&t, Some(self.signature.lt)) { return numbers(&Succ(a.clone()).expr(), b, "Nat::le_decide") }
        match &*t {
            Id(ty, a, b) if matches!(**ty, Nat) || matches!(*el.beta(ty, true, self.domains)?, Nat) => numbers(a, b, "Nat::eq_decide"),
            Id(ty, a, b) if self.signature.bool_ty.is_some()
                && (matches!(**ty, Const(id, _) if Some(id) == self.signature.bool_ty)
                    || matches!(*el.beta(ty, true, self.domains)?, Const(id, _) if Some(id) == self.signature.bool_ty)) =>
                Ok(known("std::core::bool", "Decide::eq_dec").map(|law| law.apps([a.clone(), b.clone()]))),
            _ => Ok(None),
        }
    }

    /// What a number is in a model that has all of its unknowns.
    fn at(&self, t: &E, model: &Model) -> Option<i128> {
        if let Some(v) = self.valued(t) { return Some(v.value.into()) }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.add)) { return self.at(a, model)?.checked_add(self.at(b, model)?) }
        if let Some((a, b)) = self.signature.pair(t, Some(self.signature.mul)) { return self.at(a, model)?.checked_mul(self.at(b, model)?) }
        match &**t {
            Zero => Some(0),
            NatLit(n) => Some((*n).into()),
            Succ(x) => self.at(x, model)?.checked_add(1),
            Const(i, _) => model.iter().find(|x| x.0 == (FIRST - i) as usize).map(|x| x.1),
            App(f, a) if let ElimNat(_, _, _, b) = &**f && nat_sub(a.clone(), b.clone()) == *t =>
                Some((self.at(a, model)? - self.at(b, model)?).max(0)),
            _ => None,
        }
    }

    /// Whether a relation is seen to be true in a model.
    fn holds(&self, claim: &E, model: &Model) -> Option<bool> {
        let both = |a, b| Some((self.at(a, model)?, self.at(b, model)?));
        if let Some((a, b)) = self.signature.pair(claim, Some(self.signature.le)) { return both(a, b).map(|(a, b)| a <= b) }
        if let Some((a, b)) = self.signature.pair(claim, Some(self.signature.lt)) { return both(a, b).map(|(a, b)| a < b) }
        match &**claim {
            Pi(p, _) => self.holds(p, model).map(|yes| !yes),
            Id(_, a, b) => both(a, b).map(|(a, b)| a == b),
            Empty(_) => Some(false),
            _ => None,
        }
    }

    fn allows(&self, choice: &Choice, model: &Model) -> bool {
        choice.sides.iter().any(|side| side.known.iter().all(|x| self.holds(&x.claim, model) == Some(true))
            && side.choices.iter().all(|c| self.allows(c, model)))
    }

    /// The universe level of `goal` in `self.domains`, without re-checking value subterms.
    fn infer_level(&self, goal: &E) -> k::Result<L> {
        self.sort_level(goal, self.domains, 0)
    }

    fn sort_level(&self, t: &E, domains: &[E], depth: usize) -> k::Result<L> {
        if depth > 64 { return Ok(L::zero()) }
        match &**t {
            Nat => Ok(L::zero()),
            Empty(l) | SEmpty(l) | Unit(l) => Ok(l.clone()),
            Sort(l) => l.succ(),
            Squash(a) | Id(a, ..) | SEq(a, ..) => self.sort_level(a, domains, depth + 1),
            Pi(a, b) | Sigma(a, b) => {
                let l = self.sort_level(a, domains, depth + 1)?;
                let mut inner = domains.to_vec();
                inner.push(a.clone());
                let r = self.sort_level(b, &inner, depth + 1)?;
                Ok(l.max(&r))
            }
            Var(i) => {
                let Some(dom) = domains.len().checked_sub(1 + *i as usize).and_then(|at| domains.get(at)) else {
                    return Ok(L::zero())
                };
                if let Sort(l) = &**dom { return Ok(l.clone()) }
                let scope = needed_scope(domains, &[t]);
                let closed = bind(&scope, t.clone(), true);
                let mut ty = self.env.infer(self.universes, &closed, GAS)?;
                for _ in &scope {
                    let Pi(_, b) = &*ty else { return Ok(L::zero()) };
                    ty = b.clone();
                }
                let ty = self.env.whnf_in(self.universes, &scope, &ty, GAS)?;
                Ok(match &*ty {
                    Sort(l) => l.clone(),
                    _ => L::zero(),
                })
            }
            _ => {
                let (head, args) = t.spine();
                if let Lam(dom, body) = &**head && args.len() == 1 {
                    let mut inner = domains.to_vec();
                    inner.push(dom.clone());
                    return self.sort_level(body, &inner, depth + 1)
                }
                if let Const(id, ls) = &**head {
                    let mut ty = self.env.decl(*id)?.ty.clone();
                    let mut fuel = k::Fuel::new(GAS);
                    if !ls.is_empty() { ty = fuel.levels(&ty, ls)?; }
                    let mut peeled = 0;
                    while peeled < args.len() {
                        if !matches!(&*ty, Pi(..)) && ty.loose_bvars() == 0 {
                            ty = self.env.whnf(self.universes, &ty, SHORT)?;
                        }
                        let Pi(_, rest) = &*ty else { break };
                        ty = rest.clone();
                        peeled += 1;
                    }
                    if peeled == args.len() {
                        if !matches!(&*ty, Sort(_)) && ty.loose_bvars() == 0 {
                            ty = self.env.whnf(self.universes, &ty, SHORT)?;
                        }
                        if let Sort(l) = &*ty { return Ok(l.clone()) }
                    }
                }
                let scope = needed_scope(domains, &[t]);
                let closed = bind(&scope, t.clone(), true);
                let mut ty = self.env.infer(self.universes, &closed, GAS)?;
                for _ in &scope {
                    let Pi(_, b) = &*ty else { return Ok(L::zero()) };
                    ty = b.clone();
                }
                let ty = self.env.whnf_in(self.universes, &scope, &ty, GAS)?;
                Ok(match &*ty {
                    Sort(l) => l.clone(),
                    _ => L::zero(),
                })
            }
        }
    }

    /// Prove the goal from what is known, `under` binders for earlier cases.
    ///
    /// A model of what is known is a counterexample if every choice allows it.
    /// If one doesn't, its cases are next. So the choices that have
    /// nothing to do with the goal are never taken apart.
    fn settle(&mut self, known: &[Known], choices: &[Choice], (goal, wanted): (&E, &E), under: usize) -> std::result::Result<E, Failure> {
        self.cases += 1;
        let (failed, at) = match self.leaf(known, (goal, wanted), under) {
            Err(Failure::Fits(model)) => {
                // Without numbers, any of them can help.
                let at = if model.is_empty() { 0 } else { choices.iter().position(|c| !self.allows(c, &model)).unwrap_or(choices.len()) };
                (Failure::Fits(model), at)
            }
            // Too hard as it is. Knowing which case it is can make it easy.
            Err(Failure::Other(e)) if e.message.starts_with("omega: exhausted fuel") => (Failure::Other(e), 0),
            done => return done,
        };
        let Some(choice) = choices.get(at) else { return Err(failed) };
        if self.cases > CASES { return Err(err(format!("omega: gave up after {CASES} cases")).into()) }
        let (head, sides) = choice.claim.spine();
        let (Const(id, ls), [p, q]) = (&**head, sides.as_slice()) else { return Err(failed) };
        let k::Kind::Ctor { rec, .. } = self.env.decl(id + 1)?.kind else { return Err(failed) };
        let level = match &self.goal_level {
            Some(l) => l.clone(),
            None => {
                let l = self.infer_level(goal)?;
                self.goal_level = Some(l.clone());
                l
            }
        };
        let mut arms = vec![];
        for (case, found) in [p, q].into_iter().zip(&*choice.sides) {
            let mut inside = known.iter().map(|x| Ok(Known { claim: x.claim.clone(), proof: up(&x.proof, 1)? })).collect::<k::Result<Vec<_>>>()?;
            for x in &found.known { inside.push(Known { claim: x.claim.clone(), proof: placed(&x.proof, under)? }) }
            let mut later = vec![];
            for c in &found.choices { later.push(Choice { claim: up(&c.claim, under + 1)?, proof: placed(&c.proof, under)?, sides: c.sides.clone() }) }
            for (i, c) in choices.iter().enumerate() {
                if i != at { later.push(Choice { claim: up(&c.claim, 1)?, proof: up(&c.proof, 1)?, sides: c.sides.clone() }) }
            }
            let proof = self.settle(&inside, &later, (&up(goal, 1)?, wanted), under + 1)?;
            // Then it doesn't matter which case it is.
            if !mentions(&proof, 0) { return Ok(k::Fuel::new(GAS).sub(&proof, &Zero.expr())?) }
            arms.push(Lam(case.clone(), proof).expr());
        }
        let mut ls = ls.clone();
        ls.push(level);
        let motive = Lam(choice.claim.clone(), up(goal, 1)?).expr();
        Ok(Const(rec, ls).expr().apps([p.clone(), q.clone(), motive]).apps(arms).app(choice.proof.clone()))
    }

    fn leaf(&self, known: &[Known], (orig_goal, goal): (&E, &E), under: usize) -> std::result::Result<E, Failure> {
        let higher_empty = matches!(&**goal, Empty(l) if *l != L::zero());
        let wanted = if higher_empty { Empty(L::zero()).expr() } else { goal.clone() };
        let mut used = vec![];
        for x in known { mentioned(&x.claim, &mut used) }
        mentioned(&wanted, &mut used);
        let n = used.len();
        let mut telescope = vec![Nat.expr(); n];
        for (i, x) in known.iter().enumerate() { telescope.push(numbered(&x.claim, &used, i)?) }
        let goal = numbered(&wanted, &used, known.len())?;
        let plain = telescope.iter().map(|t| self.plain(t)).collect::<k::Result<Vec<_>>>()?;
        let plain_goal = self.plain(&goal)?;
        match if self.how.exact { heather_k1_omega::prove_large(self.laws, &plain, &plain_goal, GAS) } else { heather_k1_omega::prove(self.laws, &plain, &plain_goal, GAS) } {
            Ok(k::Decl::Def { body, .. }) => {
                let mut args = used.iter().map(|&i| up(&self.unknowns[i].term, under)).collect::<k::Result<Vec<_>>>()?;
                args.extend(known.iter().map(|x| x.proof.clone()));
                let (proof, claim, args) = needed(&body, &telescope, &goal, args)?;
                let proof = self.along_values(proof, &claim)?.apps(args);
                if higher_empty {
                    Ok(ElimEmpty(Lam(Empty(L::zero()).expr(), up(orig_goal, 1)?).expr(), proof).expr())
                } else {
                    Ok(proof)
                }
            }
            Ok(_) => Err(err("omega expected a proof").into()),
            Err(OmegaError::Unproved(values)) => Err(Failure::Fits(values.into_iter().flatten()
                .filter_map(|(i, x)| used.get(telescope.len() - 1 - i as usize).map(|&u| (u, x))).collect())),
            Err(OmegaError::Kernel(e)) => Err(e.into()),
            Err(OmegaError::Fuel) => Err(Error::kernel(k::Error::Fuel, "omega: exhausted fuel or structural limit").into()),
            Err(OmegaError::Overflow) => Err(Error::kernel(k::Error::Overflow, "omega: arithmetic overflow").into()),
            Err(OmegaError::Nonlinear) => Err(err("omega: nonlinear Nat multiplication").into()),
            Err(OmegaError::Unsupported) => Err(err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)").into()),
        }
    }
}

/// A proof of `goal` over a telescope, over only those entries that it uses,
/// with what it proves and the arguments for them.
fn needed(f: &E, telescope: &[E], goal: &E, args: Vec<E>) -> k::Result<(E, E, Vec<E>)> {
    let (mut doms, mut body, mut claim) = (vec![], f.clone(), goal.clone());
    for _ in &args {
        let Lam(a, b) = &*body else { return Err(k::Error::Mismatch) };
        doms.push(a.clone());
        body = b.clone();
    }
    let mut kept = vec![];
    for ((dom, shown), x) in doms.into_iter().zip(telescope).zip(args).rev() {
        if mentions(&body, 0) || mentions(&claim, 0) {
            (body, claim) = (Lam(dom, body).expr(), Pi(shown.clone(), claim).expr());
            kept.push(x);
        } else {
            let drop = |t: &E| k::Fuel::new(GAS).sub(t, &Zero.expr());
            (body, claim) = (drop(&body)?, drop(&claim)?);
        }
    }
    kept.reverse();
    Ok((body, claim, kept))
}

/// A proof read outside of a case, `under` earlier ones and its own binder.
fn placed(t: &E, under: usize) -> k::Result<E> {
    fn case(t: &E, depth: usize) -> k::Result<E> {
        if matches!(**t, Const(CASE, _)) { return Ok(var(depth)) }
        Ok(t.map(&mut (), |_, x, d| case(x, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
    }
    case(&up(t, under + 1)?, 0)
}

/// The unknowns in a relation, in order.
fn mentioned(t: &E, out: &mut Vec<usize>) {
    if let Const(i, ls) = &**t && ls.is_empty() && *i > FIRST - (1 << 20) {
        let i = (FIRST - i) as usize;
        if !out.contains(&i) { out.push(i) }
        return
    }
    let _ = t.map(out, |out, x, _| { mentioned(x, out); Ok(x.clone()) }, |_, l| Ok(l.clone()));
}

/// The relation with variables for the unknowns, under `depth` more binders.
fn numbered(t: &E, used: &[usize], depth: usize) -> k::Result<E> {
    if let Const(i, _) = **t && let Some(at) = used.iter().position(|&u| u == (FIRST - i) as usize) {
        return Ok(var(depth + used.len() - 1 - at))
    }
    Ok(t.map(&mut (), |_, x, d| numbered(x, used, depth + d as usize), |_, l| Ok(l.clone()))?.expr())
}

fn applied(rule: &Rule, t: &E, proof: Option<&E>) -> Result<Option<(E, E)>> {
    let known = rule.params - usize::from(rule.kind != Use::Term);
    let mut found = Match { args: vec![None; known], levels: vec![None; rule.levels] };
    if !found.matches(&rule.trigger, t, known) { return Ok(None) }
    let (Some(mut args), Some(levels)) = (found.args.into_iter().collect::<Option<Vec<_>>>(), found.levels.into_iter().collect::<Option<Vec<_>>>())
        else { return Ok(None) };
    if rule.kind == Use::Assumption { args.extend(proof.cloned()) }
    let mut fuel = k::Fuel::new(GAS);
    let claim = fuel.levels(&rule.claim, &levels)?;
    Ok(Some((fuel.replace(&claim, &args, 0, 0)?, Const(rule.id, levels).expr().apps(args))))
}

fn is_atomic_nat(signature: Signature, t: &E) -> bool {
    match &**t {
        Id(ty, ..) => matches!(**ty, Nat),
        _ => signature.pair(t, Some(signature.le)).is_some() || signature.pair(t, Some(signature.lt)).is_some(),
    }
}

impl Elab<'_, '_> {
    /// Prove a goal that needs to know more about its terms than arithmetic.
    pub(super) fn omega_facts(&mut self, goal: &E) -> Result<E> {
        self.module.reads.borrow_mut().record_table("omega");
        let ids = self.module.facts();
        self.module.settled()?;
        let signature = Signature::of(self.module).ok_or_else(|| err(super::super::omega::MISSING_ARITHMETIC))?;
        let mut rules = vec![];
        for id in ids {
            let db = self.module.db.borrow();
            let ty = db.export(db.decl_type(id)?)?;
            rules.push(signature.rule(id, usize::from(self.module.arity(id)), &ty)?);
        }
        let domains = self.domains()?;
        self.solve_goal(goal, &rules, signature, &domains, 0)
    }

    /// Push a local assumption onto both `domains` and `self.ctx` while `f` runs.
    fn under_domain<T>(
        &mut self, domains: &[E], dom: E, f: impl FnOnce(&mut Self, &[E]) -> Result<T>,
    ) -> Result<T> {
        let local = self.a.proof(self.module, &dom, &mut Default::default(), 0)?;
        let mut inner = domains.to_vec();
        inner.push(dom);
        self.ctx.push((None, local));
        let res = f(self, &inner);
        self.ctx.pop();
        res
    }

    fn const_at(&self, id: u32, level: &L) -> E {
        Const(id, vec![level.clone(); usize::from(self.module.arity(id))]).expr()
    }

    /// `P`, for `¬P` without unfolding `P` itself.
    fn shallow_negation(&self, t: &E, signature: Signature) -> Result<Option<E>> {
        if let Some(not_id) = self.module.library("std::core::logic", "Not")
            && let Some(p) = signature.unary(t, Some(not_id))
        {
            return Ok(Some(p.clone()))
        }
        Ok(match &**t {
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&self.beta(e, true, &[])?) => Some(p.clone()),
            _ => None,
        })
    }

    /// Fast path and `std::num::nat`-only fallback for `Nat::le_bool`/`Nat::eq_bool` without requiring `std::core::condition`.
    fn decide_nat_bit(&self, bit: &E, signature: Signature) -> Option<(E, E, L)> {
        let leb = self.module.library("std::num::nat", "Nat::le_bool");
        if let Some((a, b)) = signature.pair(bit, leb) {
            let claim = Const(signature.le, vec![]).expr().apps([a.clone(), b.clone()]);
            if let Some(inst) = self.module.library("std::core::condition", "Nat::le_decide") {
                return Some((claim, self.const_at(inst, &L::zero()).apps([a.clone(), b.clone()]), L::zero()))
            }
            let decide_id = self.module.library("std::core::bool", "Decide")?;
            let mk = self.module.families.get(&decide_id)?.first_ctor;
            let dec_fn = self.module.library("std::num::nat", "le_decb")?;
            let refl_fn = self.module.library("std::num::nat", "leb_reflects")?;
            let dec = self.const_at(mk, &L::zero()).apps([
                claim.clone(),
                self.const_at(dec_fn, &L::zero()).apps([a.clone(), b.clone()]),
                bit.clone(),
                self.const_at(refl_fn, &L::zero()).apps([a.clone(), b.clone()]),
            ]);
            return Some((claim, dec, L::zero()))
        }
        let same = self.module.library("std::num::nat", "Nat::eq_bool");
        if let Some((a, b)) = signature.pair(bit, same) {
            let claim = Id(Nat.expr(), a.clone(), b.clone()).expr();
            if let Some(inst) = self.module.library("std::core::condition", "Nat::eq_decide") {
                return Some((claim, self.const_at(inst, &L::zero()).apps([a.clone(), b.clone()]), L::zero()))
            }
            let decide_id = self.module.library("std::core::bool", "Decide")?;
            let mk = self.module.families.get(&decide_id)?.first_ctor;
            let dec_fn = self.module.library("std::num::nat", "eq_dec")?;
            let refl_fn = self.module.library("std::num::nat", "same_reflects")?;
            let dec = self.const_at(mk, &L::zero()).apps([
                claim.clone(),
                self.const_at(dec_fn, &L::zero()).apps([a.clone(), b.clone()]),
                bit.clone(),
                self.const_at(refl_fn, &L::zero()).apps([a.clone(), b.clone()]),
            ]);
            return Some((claim, dec, L::zero()))
        }
        None
    }

    fn classify_bit(&mut self, bit: &E, signature: Signature, domains: &[E]) -> Result<Option<BitShape>> {
        self.classify_bit_at(bit, signature, domains, true)
    }

    fn classify_bit_at(&mut self, bit: &E, signature: Signature, domains: &[E], can_canon: bool) -> Result<Option<BitShape>> {
        let bit = self.beta(bit, false, domains)?;
        if let Some(v) = signature.bool_lit(&bit) { return Ok(Some(BitShape::Literal(v))) }
        if let Some(a) = signature.unary(&bit, signature.bool_not) { return Ok(Some(BitShape::Not(a.clone()))) }
        if let Some((a, b)) = signature.pair(&bit, signature.bool_and) { return Ok(Some(BitShape::And(a.clone(), b.clone()))) }
        if let Some((a, b)) = signature.pair(&bit, signature.bool_or) { return Ok(Some(BitShape::Or(a.clone(), b.clone()))) }
        if let Some((a, then)) = signature.pair(&bit, signature.also) { return Ok(Some(BitShape::Also(a.clone(), then.clone()))) }
        if let Some((a, then)) = signature.pair(&bit, signature.unless) { return Ok(Some(BitShape::Unless(a.clone(), then.clone()))) }
        if let Some((claim, dec, lvl)) = self.decide_nat_bit(&bit, signature) {
            return Ok(Some(BitShape::Decided(claim, dec, lvl)))
        }
        let Const(head_id, _) = **bit.spine().0 else { return Ok(None) };
        if !self.module.may_classify_bit(head_id) { return Ok(None) }
        enum Found { Decided(E, E, L), Canon(E), None }
        let found = self.peeked(|el| {
            let local_bit = el.a.proof(el.module, &bit, &mut Default::default(), 0)?;
            let mut hit = el.decided_by(local_bit, 0)?;
            let mut canon = local_bit;
            if hit.is_none() && can_canon {
                canon = el.canonical_bit(local_bit, 0)?;
                if canon != local_bit { hit = el.decided_by(canon, 0)?; }
            }
            if let Some((claim_local, dec_local)) = hit {
                let level_id = el.carrier_level(claim_local, 0)?;
                el.a.levels.settle(level_id)?;
                let lvl = el.a.levels.tactic_level(level_id)?;
                let claim = el.kernel_term(claim_local)?;
                let dec = el.kernel_term(dec_local)?;
                return Ok(Found::Decided(claim, dec, lvl))
            }
            if can_canon && canon != local_bit {
                let canon_k = el.kernel_term(canon)?;
                return Ok(Found::Canon(canon_k))
            }
            Ok(Found::None)
        });
        match found {
            Ok(Found::Decided(claim, dec, lvl)) => {
                // Skip trivial circular reflections (`b = true` or `Bool::IsTrue(b)`).
                if signature.unary(&claim, signature.is_true) == Some(&bit)
                    || matches!(&*claim, Id(_, l, r) if l == &bit && signature.bool_lit(r) == Some(true))
                {
                    return Ok(None)
                }
                Ok(Some(BitShape::Decided(claim, dec, lvl)))
            }
            Ok(Found::Canon(canon_k)) => self.classify_bit_at(&canon_k, signature, domains, false),
            Ok(Found::None) => Ok(None),
            Err(e) if e.is_resource_error() || e.wants_more() => Err(e),
            Err(_) => Ok(None),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_bool_shape(
        &mut self, shape: BitShape, bit: &E, yes: bool, bool_ty: &E,
        rules: &[Rule], signature: Signature, domains: &[E], depth: usize,
    ) -> Result<E> {
        let tru = signature.bool_const(true).ok_or_else(|| err("omega: missing Bool::true"))?;
        let fls = signature.bool_const(false).ok_or_else(|| err("omega: missing Bool::false"))?;
        let eq_bool = |x: &E, v: bool| Id(bool_ty.clone(), x.clone(), if v { tru.clone() } else { fls.clone() }).expr();
        match shape {
            BitShape::Literal(v) if v == yes => Ok(Refl(bool_ty.clone(), bit.clone()).expr()),
            BitShape::Literal(_) => {
                let target = eq_bool(bit, yes);
                let absurd = self.with_facts(&Empty(L::zero()).expr(), rules, signature, domains)?;
                Ok(ElimEmpty(Lam(Empty(L::zero()).expr(), up(&target, 1)?).expr(), absurd).expr())
            }
            BitShape::Decided(claim, dec, lvl) => {
                if yes {
                    if signature.pair(&claim, signature.or).is_some()
                        && eq_true_of_not_false(self.module, signature, bit, var(0)).is_some()
                    {
                        let hyp = eq_bool(bit, false);
                        let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                            el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                        })?;
                        return eq_true_of_not_false(self.module, signature, bit, Lam(hyp, absurd).expr())
                            .ok_or_else(|| err("omega: missing Bool recursor"))
                    }
                    let id = self.module.library("std::core::bool", "Decide::bit_of")
                        .ok_or_else(|| err("omega: missing Decide::bit_of"))?;
                    let p = self.solve_goal(&claim, rules, signature, domains, depth)?;
                    Ok(self.const_at(id, &lvl).apps([claim, dec, p]))
                } else {
                    let id = self.module.library("std::core::bool", "Decide::bit_of_not")
                        .ok_or_else(|| err("omega: missing Decide::bit_of_not"))?;
                    let neg = Pi(claim.clone(), Empty(L::zero()).expr()).expr();
                    let np = self.solve_goal(&neg, rules, signature, domains, depth)?;
                    Ok(self.const_at(id, &lvl).apps([claim, dec, np]))
                }
            }
            BitShape::Not(a) => {
                let not_id = signature.bool_not.ok_or_else(|| err("omega: missing Bool::not"))?;
                let symm_id = self.module.library("std::core::logic", "Eq::symm")
                    .ok_or_else(|| err("omega: missing Eq::symm"))?;
                let pa = self.solve_goal(&eq_bool(&a, !yes), rules, signature, domains, depth)?;
                let (from, to) = if yes { (fls, tru) } else { (tru, fls) };
                let symm = self.const_at(symm_id, &L::zero()).apps([bool_ty.clone(), a, from.clone(), pa]);
                let motive = Lam(bool_ty.clone(), Lam(
                    Id(bool_ty.clone(), from, var(0)).expr(),
                    Id(bool_ty.clone(), Const(not_id, vec![]).expr().app(var(1)), to.clone()).expr(),
                ).expr()).expr();
                Ok(J(motive, Refl(bool_ty.clone(), to).expr(), symm).expr())
            }
            BitShape::And(a, b) if yes => {
                let law = self.module.library("std::core::bool", "Bool::and_true_of")
                    .ok_or_else(|| err("omega: missing Bool::and_true_of"))?;
                let pa = self.solve_goal(&eq_bool(&a, true), rules, signature, domains, depth)?;
                let pb = self.solve_goal(&eq_bool(&b, true), rules, signature, domains, depth)?;
                Ok(self.const_at(law, &L::zero()).apps([a, b, pa, pb]))
            }
            BitShape::And(..) => {
                let law = self.module.library("std::core::bool", "Bool::eq_false_of_not_true")
                    .ok_or_else(|| err("omega: missing Bool::eq_false_of_not_true"))?;
                let hyp = eq_bool(bit, true);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                Ok(self.const_at(law, &L::zero()).apps([bit.clone(), Lam(hyp, absurd).expr()]))
            }
            BitShape::Or(a, b) if !yes => {
                let law = self.module.library("std::core::bool", "Bool::or_false_of")
                    .ok_or_else(|| err("omega: missing Bool::or_false_of"))?;
                let pa = self.solve_goal(&eq_bool(&a, false), rules, signature, domains, depth)?;
                let pb = self.solve_goal(&eq_bool(&b, false), rules, signature, domains, depth)?;
                Ok(self.const_at(law, &L::zero()).apps([a, b, pa, pb]))
            }
            BitShape::Or(..) => {
                let hyp = eq_bool(bit, false);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                eq_true_of_not_false(self.module, signature, bit, Lam(hyp, absurd).expr())
                    .ok_or_else(|| err("omega: missing Bool recursor"))
            }
            BitShape::Also(a, then) if yes => {
                let law = self.module.library("std::core::condition", "Condition::also_yes")
                    .ok_or_else(|| err("omega: missing Condition::also_yes"))?;
                let h = self.solve_goal(&eq_bool(&a, true), rules, signature, domains, depth)?;
                let right_b = self.beta(&then.app(h.clone()), false, domains)?;
                let holds = self.solve_goal(&eq_bool(&right_b, true), rules, signature, domains, depth)?;
                Ok(self.const_at(law, &L::zero()).apps([a, then, h, holds]))
            }
            BitShape::Also(..) => {
                let law = self.module.library("std::core::bool", "Bool::eq_false_of_not_true")
                    .ok_or_else(|| err("omega: missing Bool::eq_false_of_not_true"))?;
                let hyp = eq_bool(bit, true);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                Ok(self.const_at(law, &L::zero()).apps([bit.clone(), Lam(hyp, absurd).expr()]))
            }
            BitShape::Unless(..) if yes => {
                let hyp = eq_bool(bit, false);
                let absurd = self.under_domain(domains, hyp.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth)
                })?;
                eq_true_of_not_false(self.module, signature, bit, Lam(hyp, absurd).expr())
                    .ok_or_else(|| err("omega: missing Bool recursor"))
            }
            BitShape::Unless(..) => Err(err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)")),
        }
    }

    fn solve_goal(&mut self, goal: &E, rules: &[Rule], signature: Signature, domains: &[E], depth: usize) -> Result<E> {
        if depth >= READ_DEPTH {
            let shown = self.stated(goal, domains)?;
            return self.with_facts(&shown, rules, signature, domains)
        }
        let whole = self.beta(goal, false, domains)?;
        // Catch `Bool::IsTrue(b)` before `stated` unfolds it to a `Bool::rec` over `Unit`/`Empty`.
        if let Some(b) = signature.unary(&whole, signature.is_true)
            && let (Some(bool_id), Some(tru), Some(law)) = (signature.bool_ty, signature.bool_const(true), self.module.library("std::core::bool", "Bool::is_true_of_eq"))
        {
            let eq_goal = Id(Const(bool_id, vec![]).expr(), b.clone(), tru).expr();
            let eq_proof = self.solve_goal(&eq_goal, rules, signature, domains, depth + 1)?;
            return Ok(self.const_at(law, &L::zero()).apps([b.clone(), eq_proof]))
        }
        if let Some((p, q)) = signature.pair(&whole, signature.and)
            && let Some(and_id) = signature.and
            && let Some(family) = self.module.families.get(&and_id)
            && let Const(_, ls) = &**whole.spine().0
        {
            let pa = self.solve_goal(p, rules, signature, domains, depth + 1)?;
            let pb = self.solve_goal(q, rules, signature, domains, depth + 1)?;
            return Ok(Const(family.first_ctor, ls.clone()).expr().apps([p.clone(), q.clone(), pa, pb]))
        }
        // Catch `¬Bool::IsTrue(b)` before `stated` unfolds `Bool::IsTrue`.
        if let Some(p) = self.shallow_negation(&whole, signature)? {
            let p_whole = self.beta(&p, false, domains)?;
            if signature.unary(&p_whole, signature.is_true).is_some() {
                let absurd = self.under_domain(domains, p.clone(), |el, inner| {
                    el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth + 1)
                })?;
                return Ok(Lam(p, absurd).expr())
            }
        }
        let shown = self.stated(goal, domains)?;
        // Reflect `Id(Bool, ...)` before `Use::Goal` rules (which can match any `Bool` equality,
        // e.g. `bit_equal_if`), falling back to `Use::Goal` if reflection does not apply or fails.
        let mut bool_err = None;
        if let Id(ty, lhs, rhs) = &*shown && signature.bool_ty.is_some()
            && matches!(**ty, Const(id, _) if Some(id) == signature.bool_ty)
        {
            if let (Some(a), Some(b)) = (signature.bool_lit(lhs), signature.bool_lit(rhs)) {
                if a == b { return Ok(Refl(ty.clone(), lhs.clone()).expr()) }
                match self.with_facts(&Empty(L::zero()).expr(), rules, signature, domains) {
                    Ok(absurd) => return Ok(ElimEmpty(Lam(Empty(L::zero()).expr(), up(&shown, 1)?).expr(), absurd).expr()),
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => bool_err = Some(e),
                }
            } else if let Some((bit, yes, flipped)) = signature.bool_eq(&shown)
                && let Some(shape) = self.classify_bit(bit, signature, domains)?
            {
                match self.solve_bool_shape(shape, bit, yes, ty, rules, signature, domains, depth + 1) {
                    Ok(proof) => {
                        if !flipped { return Ok(proof) }
                        if let Some(symm) = self.module.library("std::core::logic", "Eq::symm")
                            && let Some(lit) = signature.bool_const(yes)
                        {
                            return Ok(self.const_at(symm, &L::zero()).apps([ty.clone(), bit.clone(), lit, proof]))
                        }
                    }
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => bool_err = Some(e),
                }
            }
        }
        // An equality of words is one of the numbers they hold.
        for rule in rules.iter().filter(|r| r.kind == Use::Goal) {
            if let Some((claim, proof)) = applied(rule, &shown, None)? {
                match self.solve_goal(&claim, rules, signature, domains, depth + 1) {
                    Ok(known) => return Ok(proof.app(known)),
                    Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                    Err(e) => return Err(bool_err.unwrap_or(e)),
                }
            }
        }
        if let Some(e) = bool_err { return Err(e) }
        // To refute a compound, `Bool`, or rule-handled proposition, assume it and prove `Empty`.
        let neg_hyp = if let Some(p) = self.shallow_negation(&whole, signature)? {
            Some(p)
        } else if let Pi(p, e) = &*shown && never(e) {
            Some(p.clone())
        } else {
            None
        };
        if let Some(p) = neg_hyp {
            let p_beta = self.beta(&p, true, domains)?;
            if !is_atomic_nat(signature, &p_beta) {
                let p_whole = self.beta(&p, false, domains)?;
                let p_stated = self.stated(&p, domains)?;
                let worth_refuting = signature.pair(&p_whole, signature.and).is_some()
                    || signature.pair(&p_whole, signature.or).is_some()
                    || signature.unary(&p_whole, signature.is_true).is_some()
                    || signature.bool_eq(&p_stated).is_some()
                    || self.shallow_negation(&p_whole, signature)?.is_some()
                    || rules.iter().any(|r| r.kind == Use::Assumption || r.kind == Use::Goal);
                if worth_refuting {
                    let absurd = self.under_domain(domains, p.clone(), |el, inner| {
                        el.solve_goal(&Empty(L::zero()).expr(), rules, signature, inner, depth + 1)
                    })?;
                    return Ok(Lam(p, absurd).expr())
                }
            }
        }
        self.with_facts(&shown, rules, signature, domains)
    }

    /// A proposition without names for it or for the type of an equality.
    fn stated(&self, t: &E, domains: &[E]) -> Result<E> {
        let t = self.beta(t, true, domains)?;
        Ok(match &*t {
            Id(ty, a, b) => Id(self.beta(ty, true, &[])?, a.clone(), b.clone()).expr(),
            Pi(p, e) if never(e) || matches!(**e, Const(..)) && never(&self.beta(e, true, &[])?) =>
                Pi(self.stated(p, domains)?, Empty(L::zero()).expr()).expr(),
            _ => t,
        })
    }

    fn with_facts(&mut self, goal: &E, rules: &[Rule], signature: Signature, domains: &[E]) -> Result<E> {
        let (mut how, mut more, mut read) = (How::default(), How::default(), None);
        let mut found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        if self.one_try { return found }
        let retryable = |r: &Result<E>| r.as_ref().is_err_and(|e| !e.wants_more());
        // A fact can link the others to the goal, and numbers that break them
        // are no counterexample. Neither are numbers for which a literal would
        // have another value.
        if more.all && retryable(&found) {
            how.all = true;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        }
        if more.bools && retryable(&found) {
            how.bools = true;
            how.all = false;
            more.all = false;
            read = None;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
            if more.all && retryable(&found) {
                how.all = true;
                found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
            }
        }
        if more.exact && retryable(&found) {
            how.exact = true;
            found = self.with_assumptions(goal, rules, signature, domains, how, &mut more, &mut read);
        }
        found
    }

    /// `more` says what else could help if this fails. The assumptions are only
    /// read if `read` doesn't have them.
    #[allow(clippy::too_many_arguments)]
    fn with_assumptions(&mut self, goal: &E, rules: &[Rule], signature: Signature, domains: &[E], how: How, more: &mut How, read: &mut Option<Read>) -> Result<E> {
        // Many guesses are tried in the same place. A term there can hold large
        // proofs, and reading `a[j] < a[i]` can take longer than all the rest.
        let around = (!how.bools && self.guessing_kept && read.is_none()).then(|| (domains.to_vec(), self.a.levels.tactic_params()));
        if let Some(around) = &around { *read = self.read_before.borrow().as_ref().filter(|r| r.around.as_ref() == Some(around)).cloned(); }
        let compare = self.module.library("std::num::nat", "le_of_leb");
        let [large_power, power_gap] = ["large_power", "power_gap"].map(|n| self.module.library("std::num::facts", &format!("Nat::{n}")));
        let pow = self.module.library("std::num::nat", "pow");
        let power = |t: &E| match signature.pair(t, pow) {
            Some((b, n)) if matches!(**b, NatLit(2)) => if let NatLit(n) = **n { Some(n) } else { None },
            _ => None,
        };
        let module = self.module;
        let state = module.tactics.as_ref().unwrap();
        let laws = state.omega.as_ref().ok_or_else(|| err("omega needs Nat arithmetic"))?;
        let env = &state.env;
        let fields = signature.and.map_or([None; 2], |id| [0, 1].map(|i| {
            (0..).map_while(|n| env.decl(id + n).ok().map(|d| (id + n, &d.kind)))
                .find(|(_, kind)| matches!(kind, k::Kind::StructProj { field, .. } if *field == i)).map(|(id, _)| id)
        }));
        let mut p = Problem { laws, env, signature, rules, domains, universes: self.a.levels.tactic_params(),
            unknowns: vec![], values: vec![], module, fields, cases: 0, how, goal_level: None, saw_bool: false };
        let unsupported = || err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)");
        // Read every assumption, and keep those that share an unknown with
        // the goal, directly or through others.
        let read_all = |p: &mut Problem<'_>, el: &mut Self| -> Result<Vec<Reading>> {
            let mut assumed = vec![];
            for (level, t) in domains.iter().enumerate() {
                if matches!(**t, Nat | Sort(_)) { continue }
                let by = domains.len() - level;
                let mut r = Reading::default();
                if p.read(&up(t, by)?, &var(by - 1), &mut r, el)? { assumed.push(r) }
            }
            Ok(assumed)
        };
        let (mut assumed, wanted) = if let Some(read) = read {
            (p.unknowns, p.values, p.saw_bool) = (read.unknowns.clone(), read.values.clone(), read.saw_bool);
            let wanted = match &read.wanted { Some(x) => x.clone(), None => p.relation(goal, self)?.ok_or_else(unsupported)? };
            (read.assumed.clone(), wanted)
        } else if let Some(around) = around {
            let assumed = read_all(&mut p, self)?;
            *self.read_before.borrow_mut() = Some(Read { around: Some(around), unknowns: p.unknowns.clone(), values: p.values.clone(), assumed: assumed.clone(), wanted: None, saw_bool: p.saw_bool });
            let wanted = p.relation(goal, self)?.ok_or_else(unsupported)?;
            (assumed, wanted)
        } else {
            let wanted = p.relation(goal, self)?.ok_or_else(unsupported)?;
            (read_all(&mut p, self)?, wanted)
        };
        *read = Some(Read { around: None, unknowns: p.unknowns.clone(), values: p.values.clone(), assumed: assumed.clone(), wanted: Some(wanted.clone()), saw_bool: p.saw_bool });
        let (mut known, mut choices) = (vec![], vec![]);
        let (mut live, mut fired, mut fired_total) = (vec![], vec![], 0usize);
        mentioned(&wanted, &mut live);
        let all = how.all || matches!(&*wanted, Empty(_));
        for _ in 0..ROUNDS {
            let before = (live.len(), assumed.len(), fired_total);
            assumed.retain_mut(|r| {
                if !all && !r.unknowns.is_empty() && !r.unknowns.iter().any(|u| live.contains(u)) { return true }
                known.append(&mut r.known);
                choices.append(&mut r.choices);
                for u in std::mem::take(&mut r.unknowns) { if !live.contains(&u) { live.push(u) } }
                false
            });
            let mut idx = 0;
            while idx < live.len() && fired_total < ROUNDS {
                let u = live[idx];
                if fired.len() <= u { fired.resize(u + 1, 0); }
                let total = 1 + p.unknowns[u].aliases.len();
                if fired[u] < total {
                    let term = if fired[u] == 0 {
                        p.unknowns[u].term.clone()
                    } else {
                        p.unknowns[u].aliases[fired[u] - 1].clone()
                    };
                    fired[u] += 1;
                    fired_total += 1;
                    for rule in rules.iter().filter(|r| r.kind == Use::Term) {
                        let Some((claim, proof)) = applied(rule, &term, None)? else { continue };
                        let mut r = Reading::default();
                        p.read(&claim, &proof, &mut r, self)?;
                        known.append(&mut r.known);
                        choices.append(&mut r.choices);
                        for u in r.unknowns { if !live.contains(&u) { live.push(u) } }
                    }
                    continue
                }
                idx += 1;
            }
            if before == (live.len(), assumed.len(), fired_total) { break }
        }
        // How the large literals compare. Each is more than the one before it by
        // more than the small numbers here add up to.
        let mut large: Vec<_> = live.iter().filter_map(|&i| p.unknowns[i].literal.clone().map(|n| (n, i))).collect();
        large.sort_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())));
        let mut most = 16;
        for t in known.iter().map(|x| &x.claim).chain(choices.iter().map(|x| &x.claim)).chain([&wanted]) { largest(t, &mut most) }
        most = p.values.iter().fold(most, |most, v| most.max(v.value));
        let j = u64::from((8 * most).ilog2());
        let mut last: Option<(Vec<u64>, E, E)> = None;
        more.exact = p.unknowns.iter().any(|u| u.literal.is_some());
        more.bools = !how.bools && p.saw_bool;
        for (n, i) in large {
            let (here, term) = (Const(FIRST - i as u32, vec![]).expr(), p.unknowns[i].term.clone());
            if how.exact && n.len() <= 2 {
                let value = if let [n] = n[..] { NatLit(n) } else { NatBig(n) }.expr();
                known.push(Known { claim: Id(Nat.expr(), here, value).expr(), proof: Refl(Nat.expr(), term).expr() });
                continue
            }
            let sum = |x: Option<&E>, k: u64| match x {
                Some(x) => Const(signature.add, vec![]).expr().apps([NatLit(k).expr(), x.clone()]),
                None => NatLit(k).expr(),
            };
            let (unknown, before) = (last.as_ref().map(|l| &l.1), last.as_ref().map(|l| &l.2));
            let gap = k1_arena::nat::sub(&n, last.as_ref().map_or(&[], |l| &l.0)).unwrap_or_default();
            if let [k] = gap[..] && k < 1 << j {
                known.push(Known { claim: Id(Nat.expr(), sum(unknown, k), here.clone()).expr(), proof: Refl(Nat.expr(), term.clone()).expr() });
            } else if let Some(law) = compare {
                let ty = env.decl(law)?.ty.clone();
                let yes = truth(&ty).ok_or_else(|| err("omega: le_of_leb"))?;
                let call = |law, numbers: &[u64], shown: usize| Const(law, vec![]).expr()
                    .apps(numbers.iter().map(|&n| NatLit(n).expr())).apps(vec![yes.clone(); shown]);
                // The kernel would count to a power of two to find its value.
                let proof = match (before.map(power), power(&term), large_power, power_gap) {
                    (None, Some(n), Some(law), _) if n >= j => call(law, &[j, n], 1),
                    (Some(Some(m)), Some(n), _, Some(law)) if m >= j && n > m => call(law, &[j, m, n], 2),
                    _ => Const(law, vec![]).expr().apps([sum(before, 1 << j), term.clone(), yes]),
                };
                known.push(Known { claim: Const(signature.le, vec![]).expr().apps([sum(unknown, 1 << j), here.clone()]), proof });
            }
            last = Some((n, here, term));
        }
        match p.settle(&known, &choices, (goal, &wanted), 0) {
            Ok(proof) => Ok(proof),
            Err(Failure::Other(e)) => Err(e),
            Err(Failure::Fits(values)) => {
                more.all = !assumed.is_empty();
                let goal = self.tactic_term(goal);
                let mut wrong = vec![];
                for &(i, x) in &values {
                    let term = &p.unknowns[i].term;
                    if !p.fits(term, x, &values)? { wrong.push(self.tactic_term(term)) }
                }
                if !wrong.is_empty() { return Err(err(format!("omega: unproved: {goal}. It can't work out {} from the other numbers", wrong.join(", ")))) }
                let values = values.iter().filter(|(i, _)| p.unknowns[*i].literal.is_none())
                    .map(|(i, x)| format!("{} = {x}", self.tactic_term(&p.unknowns[*i].term))).collect::<Vec<_>>().join(", ");
                Err(if values.is_empty() { err(format!("omega: unproved: {goal}")) }
                    else { err(format!("omega: counterexample to {goal} [{values}]")) })
            }
        }
    }
}

/// The largest of the literals that the search computes with.
fn largest(t: &E, most: &mut u64) {
    if let NatLit(n) = **t && n <= LARGE { *most = n.max(*most) }
    let _ = t.map(most, |most, x, _| { largest(x, most); Ok(x.clone()) }, |_, l| Ok(l.clone()));
}

/// `Refl(true)`, taken from the last assumption of `(a, b, Nat::le_bool(a, b) == true): a <= b`.
fn truth(ty: &E) -> Option<E> {
    let mut t = ty;
    while let Pi(a, b) = &**t {
        if let Id(bool, _, yes) = &**a { return Some(Refl(bool.clone(), yes.clone()).expr()) }
        t = b;
    }
    None
}
