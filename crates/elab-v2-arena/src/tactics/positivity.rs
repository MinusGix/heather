//! `positivity` finds on which side of zero a number is, from how it is made:
//!
//! ```text
//! theorem t({ a, b: K }, ha: 0 < a, hb: 0 <= b): 0 < a * (b + 1) { by positivity }
//! ```
//!
//! It proves `0 < x`, `x < 0`, `0 <= x`, `x <= 0`, and `x < 0 ∨ 0 < x`, which
//! is what `x⁻¹` needs. It looks for a fact in scope about `x`, then for a
//! theorem about the operation that made `x`, and asks the same of its parts.
//! `register positivity name;` adds such a theorem. A part that no theorem is about
//! is left to `linarith`.
//!
//! The proof in `x⁻¹` is a part of the number, so which one is found shouldn't
//! change when a proof goes on. Only as much of the context counts as it takes:
//! what comes later is as if it weren't there.
use super::*;
use super::ordered::{Fact, Goal, Order, Relation};
use super::relation::Reader;
use crate::solve::Node as S;
use heather_k1::hash::{HashMap, HashSet};

/// What can be known about a number, or asked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Sign { Pos, Neg, NonNeg, NonPos, Apart, OrApart }

impl Sign {
    /// Whether knowing this is enough.
    fn gives(self, wanted: Sign) -> bool {
        use Sign::*;
        self == wanted || matches!(
            (self, wanted),
            (Pos, NonNeg | Apart | OrApart)
                | (Neg, NonPos | Apart | OrApart)
                | (Apart, OrApart)
                | (OrApart, Apart)
        )
    }
    fn says(self, x: &str, ordered: bool) -> String {
        match self {
            Sign::Pos => format!("`{x}` is above 0"),
            Sign::Neg => format!("`{x}` is below 0"),
            Sign::NonNeg => format!("`{x}` is not below 0"),
            Sign::NonPos => format!("`{x}` is not above 0"),
            Sign::Apart if !ordered => format!("`{x}` is apart from 0"),
            Sign::Apart | Sign::OrApart => format!("`{x}` is above or below 0"),
        }
    }
}

/// The function that a number is a call of, before and after it is computed.
#[derive(Clone, Copy)]
struct Made { written: S, computed: S }

impl Made {
    /// Whether one of these can be the other. This saves most of the tries.
    fn fits(self, x: Made) -> bool {
        match (self.computed, x.computed) {
            _ if matches!((self.written, x.written), (S::Global(i, _), S::Global(j, _)) if i == j) => true,
            (S::Global(i, _), S::Global(j, _)) => i == j,
            (S::Global(..), _) | (_, S::Global(..)) => false,
            _ => true,
        }
    }
}

/// A registered theorem: the function that it is about, and what it says of a call.
pub(in super::super) struct SignRule { id: u32, about: u32, sign: Sign }

/// Fast structural pattern for a positivity rule of the form
/// `∀ v_0..v_{k-1}, h_0..h_{m-1}, sign(op(fixed..., v_{p(0)}, ..., v_{p(k-1)}))`
/// where each `h_j` depends only on `v_0..v_{k-1}`.
struct SimpleRule {
    sign: Sign,
    op: u32,
    op_levels: u32,
    fixed: Vec<Local>,
    arg_to_val: Vec<usize>,
    hyps: Vec<Local>,
}

/// A theorem about signs, or a hypothesis that is a `∀`.
struct Rule { f: Local, ty: Local, age: u64, made: Made, sign: Option<Sign>, simple: Option<SimpleRule> }

/// Something in scope about one number.
struct Known { sign: Sign, x: Local, proof: Local, age: u64 }

/// A proof before it is built. Trying things out leaves no terms behind.
#[derive(Clone)]
enum Plan {
    Known(usize),
    Rule(usize, Vec<Plan>),
    /// `linarith` proves this much.
    Sum(Sign),
    /// Something in scope with exactly this type.
    Exact(usize),
    Omega,
}

impl Signs {
    /// The age of the last thing that a proof uses, as far as that is known.
    fn newest(&self, plan: &Plan) -> u64 {
        match plan {
            Plan::Known(i) => self.known[*i].age,
            Plan::Exact(i) => self.scope[*i].2,
            Plan::Rule(i, parts) => parts.iter().map(|p| self.newest(p)).max().unwrap_or(0).max(self.rules[*i].age),
            Plan::Sum(..) => self.limit,
            // It doesn't say what it used.
            Plan::Omega => 0,
        }
    }
}

type Seen = HashMap<(Sign, [u64; 2]), Option<Plan>>;

struct Signs {
    o: Option<Order>,
    carrier: Local,
    zero: Local,
    apart: Option<Local>,
    /// Which terms are zero.
    zeros: HashMap<Local, bool>,
    /// Memoized structural fingerprints across `find_sign` calls (pruned on rollback).
    fingerprints: HashMap<Local, [u64; 2]>,
    /// Memoized definitional equality of fixed rule arguments (e.g. class projections).
    fixed_eq: HashMap<(Local, Local), bool>,
    r: Option<Reader>,
    /// Pre-read polynomials for `sums` with `age <= limit` during `sign_within(..., true, ...)`.
    fact_rows: Vec<(heather_k1_tactics::Poly, bool)>,
    fact_rows_ready: bool,
    rules: Vec<Rule>,
    known: Vec<Known>,
    /// All of the context, and what `linarith` can use of it.
    scope: Vec<(Local, Local, u64)>,
    sums: Vec<(Fact, u64)>,
    /// How much of the context counts.
    limit: u64,
    /// Whether `linarith` may be asked.
    arithmetic: bool,
    seen: Seen,
}

impl crate::Module {
    /// The theorems that `positivity` can use. Those that were declared first
    /// come first, so a new rule doesn't change the proof in an old `x⁻¹`.
    fn sign_rules(&self) -> Result<std::sync::Arc<[SignRule]>> {
        if let Some(rules) = self.registrations.signs.get() { return Ok(rules.clone()) }
        let mut ids = self.laws("positivity");
        ids.sort_unstable();
        let mut rules = vec![];
        for id in ids {
            let mut ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
            while let Pi(_, rest) = &*ty.clone() { ty = rest.clone(); }
            let found = self.signed(&ty).and_then(|(sign, x)| if let Const(about, _) = **x.spine().0 { Some(SignRule { id, about, sign }) } else { None });
            rules.push(found.ok_or_else(|| err("a rule of `positivity` says nothing about a sign"))?);
        }
        Ok(self.registrations.signs.get_or_init(|| rules.into()).clone())
    }

    /// Whether `positivity` can use a theorem. It has to say on which side of zero
    /// a call of some function is, and may only ask that about what the function
    /// is called with, so that a search with it ends.
    pub(super) fn sign_rule(&self, name: &str, ty: &E) -> Result<()> {
        let mut ty = ty.clone();
        let mut given = vec![];
        while let Pi(dom, rest) = &*ty.clone() { given.push(dom.clone()); ty = rest.clone(); }
        let refuse = |why: &str| Err(err(format!("`{name}` can't be a rule of `positivity`: {why}")));
        let Some((_, x)) = self.signed(&ty) else { return refuse("it doesn't end in `0 < x`, `x < 0`, `0 <= x`, `x <= 0`, `x # 0` or `x < 0 ∨ 0 < x`") };
        if !matches!(**x.spine().0, Const(..)) { return refuse("it is about any number, and not about an operation") }
        fn has(x: &E, y: &E) -> bool { x == y || matches!(&**x, App(f, a) if has(f, y) || has(a, y)) }
        for (i, dom) in given.iter().enumerate() {
            let Some((_, y)) = self.signed(dom) else { continue };
            let y = super::facts::up(&y, given.len() - i)?;
            if x == y || !has(&x, &y) { return refuse("it asks for the sign of something that isn't a part of the number it is about") }
        }
        Ok(())
    }

    /// What a claim about signs says, and about which number.
    fn signed(&self, ty: &E) -> Option<(Sign, E)> {
        let (head, args) = ty.spine();
        let [.., x, y] = &args[..] else { return None };
        let Const(id, _) = **head else { return None };
        if self.library("std::core::logic", "Or") == Some(id) { return Some((Sign::OrApart, self.signed(y)?.1)) }
        let zero = |t: &E| matches!(**t.spine().0, Const(id, _) if self.stands_for(id, "0"));
        if self.stands_for(id, "#") {
            return if zero(y) { Some((Sign::Apart, x.clone())) }
                else if zero(x) { Some((Sign::Apart, y.clone())) }
                else { None }
        }
        let strict = self.stands_for(id, "<");
        if !strict && !self.stands_for(id, "<=") { return None }
        if zero(x) { Some((if strict { Sign::Pos } else { Sign::NonNeg }, y.clone())) }
        else if zero(y) { Some((if strict { Sign::Neg } else { Sign::NonPos }, x.clone())) }
        else { None }
    }

    /// Whether this is the field of a class that an operator means.
    fn stands_for(&self, id: u32, op: &str) -> bool {
        self.observations.get(&id).is_some_and(|&(class, _)| {
            self.families[&class].operators.iter().any(|o| o.0 == op && id == class + 2 + o.1 as u32)
        })
    }
}

impl Elab<'_, '_> {
    fn is_apart_relation(&self, relation: Local) -> bool {
        matches!(self.a.head_of(relation), S::Global(id, _) if self.module.stands_for(id, "#"))
    }

    fn relation_carrier(&mut self, relation: Local) -> Result<Option<Local>> {
        let (S::Global(own, ls), args) = self.a.head_args(relation) else { return Ok(None) };
        if self.unpublished(own) { return Ok(None) }
        let ty = self.a.fields(self.module, own, ls, &args)?;
        let ty = self.a.whnf(self.module, ty, 0)?;
        Ok(match self.a.get(ty) { S::Pi(carrier, _) => Some(carrier), _ => None })
    }

    fn flip_apart(&mut self, apart: Local, x: Local, y: Local, proof: Local) -> Result<Local> {
        let (S::Global(proj, _), args) = self.a.head_args(apart) else { return Err(err("positivity lost its apartness")) };
        let Some(&(class, _)) = self.module.observations.get(&proj) else { return Err(err("positivity lost its apartness")) };
        let f = &self.module.families[&class];
        let &inst = args.get(f.params.len()).ok_or_else(|| err("positivity lost its apartness"))?;
        let ty = self.neutral_type(inst, 0)?;
        let ty = self.a.whnf(self.module, ty, 0)?;
        let (symm, _) = self.project(inst, ty, "apart_symm")?;
        self.a.apply(symm, &[x, y, proof])
    }

    pub(super) fn positivity(&mut self, goal: Local, d: usize) -> Result<Local> {
        let goal = self.a.zonk(goal)?;
        let goal = self.a.beta(goal)?;
        if self.a.unsolved(goal)? > 0 {
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("positivity needs to know the number, and in `{text}` a part is still open")))
        }
        let scope = self.aged_facts()?;
        // A class that is still being declared has no order to work with.
        let mut order = None;
        for part in self.either(goal).map_or(vec![goal], |e| e.1.to_vec()) {
            if order.is_none() { order = self.goal_order(part, 0)?; }
        }
        if order.is_none() && let Some((relation, ..)) = self.sides(goal)? && self.is_apart_relation(relation)
            && let Some(carrier) = self.relation_carrier(relation)? {
            order = self.ordered_ring_of(carrier)?;
        }
        // An `Order` alone has no 0, as that of ℕ with `std::finite::compare`.
        let order = order.filter(Order::has_sums);
        let (o, carrier, zero, apart) = if let Some(o) = order {
            let carrier = o.carrier;
            let zero = self.order_field(&o, "zero")?.0;
            let apart = self.declared("#", carrier)?.map(|x| x.0);
            (Some(o), carrier, zero, apart)
        } else if let Some((relation, ..)) = self.sides(goal)? && self.is_apart_relation(relation)
            && let Some(carrier) = self.relation_carrier(relation)?
            && let Some((zero, _)) = self.declared("0", carrier)? {
            (None, carrier, zero, Some(relation))
        } else {
            for &(proof, ty, _) in &scope { if self.a.equal_within(self.module, ty, goal) { return Ok(proof) } }
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("positivity proves `0 < x`, `0 <= x`, `x < 0`, `x <= 0`, `x # 0` and `x < 0 ∨ 0 < x` in an ordered ring, and `x # 0` in a field, and this is `{text}`")))
        };
        let mut s = self.signs(o, carrier, zero, apart, scope)?;
        let (goal, flipped) = if let Some(rel) = s.apart && let Some((relation, x, y)) = self.sides(goal)?
            && self.same(relation, rel)? && self.is_zero(&mut s, x)? && !self.is_zero(&mut s, y)? {
            (self.a.apply(rel, &[y, s.zero])?, true)
        } else { (goal, false) };
        let found = self.sign_of(&mut s, goal)?;
        if let Some((_, x)) = found { self.rules_about(&mut s, x)?; }
        let Some((sign, x)) = found else {
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("positivity proves `0 < x`, `0 <= x`, `x < 0`, `x <= 0`, `x # 0` and `x < 0 ∨ 0 < x`, and this is `{text}`. Try `linarith`")))
        };
        let mut ages: Vec<u64> = s.scope.iter().map(|x| x.2).collect();
        ages.sort_unstable();
        ages.dedup();
        ages.insert(0, 0);
        // The least that is enough: without `linarith` the search finds that by
        // itself. Then `linarith` can still do with less, which has to be tried.
        let least = self.sign_within(&mut s, u64::MAX, false, sign, x, d)?;
        let plan = if s.o.is_some() {
            let needed = |s: &Signs, plan: &Plan| { let age = s.newest(plan); ages.partition_point(|&a| a < age) };
            let mut high = least.as_ref().map_or(ages.len(), |plan| needed(&s, plan));
            let (mut low, mut near, mut summed) = (0, true, None);
            while low < high {
                let mid = if near { high - 1 } else { (low + high) / 2 };
                near = false;
                match self.sign_within(&mut s, ages[mid], true, sign, x, d)? {
                    Some(plan) => { high = needed(&s, &plan).min(mid); summed = Some((plan, mid)); }
                    None => low = mid + 1,
                }
            }
            match (summed, least) {
                (Some((plan, at)), _) => {
                    s.limit = ages[high];
                    // It was made with more in view, and could differ.
                    if at == high { plan } else { self.sign_within(&mut s, ages[high], true, sign, x, d)?.unwrap_or(plan) }
                }
                (None, Some(plan)) => plan,
                (None, None) => return Err(self.no_sign(&mut s, sign, x, d)?),
            }
        } else {
            match least {
                Some(plan) => plan,
                None => return Err(self.no_sign(&mut s, sign, x, d)?),
            }
        };
        if let Some(r) = &mut s.r { r.forget(); }
        s.fact_rows.clear();
        s.fact_rows_ready = false;
        let proof = self.sign_proof(&mut s, &plan, goal, d)?;
        if flipped { self.flip_apart(s.apart.unwrap(), x, s.zero, proof) } else { Ok(proof) }
    }

    fn signs(&mut self, o: Option<Order>, carrier: Local, zero: Local, apart: Option<Local>, scope: Vec<(Local, Local, u64)>) -> Result<Signs> {
        let mut s = Signs { o, carrier, zero, apart, zeros: HashMap::default(), fingerprints: HashMap::default(), fixed_eq: HashMap::default(), r: None, fact_rows: vec![], fact_rows_ready: false, rules: vec![], known: vec![], scope, sums: vec![], limit: u64::MAX, arithmetic: false, seen: Seen::default() };
        for (proof, ty, age) in s.scope.clone() {
            if let Some(rel) = s.apart && let Some((relation, x, y)) = self.sides(ty)?
                && self.same(relation, rel)? && self.is_zero(&mut s, x)? && !self.is_zero(&mut s, y)? {
                let proof = self.flip_apart(rel, x, y, proof)?;
                s.known.push(Known { sign: Sign::Apart, x: y, proof, age });
                continue
            }
            if let Some((sign, x)) = self.sign_of(&mut s, ty)? {
                s.known.push(Known { sign, x, proof, age });
                if matches!(sign, Sign::Apart | Sign::OrApart) { continue }
            } else if self.for_all(ty)? {
                let made = self.rule_made(zero, None, ty)?;
                let simple = self.simple_rule(&mut s, proof, ty)?;
                s.rules.push(Rule { f: proof, ty, age, made, sign: None, simple });
                continue
            }
            if let Some(mut o) = s.o.take() {
                let mut facts = vec![];
                self.facts_in(&mut o, proof, ty, 0, &mut facts)?;
                s.o = Some(o);
                for f in facts {
                    let (low, high) = (self.is_zero(&mut s, f.left)?, self.is_zero(&mut s, f.right)?);
                    if low { s.known.push(Known { sign: if f.strict { Sign::Pos } else { Sign::NonNeg }, x: f.right, proof: f.proof, age }); }
                    if high { s.known.push(Known { sign: if f.strict { Sign::Neg } else { Sign::NonPos }, x: f.left, proof: f.proof, age }); }
                    s.sums.push((f, age));
                }
            }
        }
        s.known.sort_by_key(|k| k.age);
        Ok(s)
    }

    /// Bring the registered theorems about the operations in this number, and
    /// in what the hypotheses ask for. The others can't be of use.
    fn rules_about(&mut self, s: &mut Signs, x: Local) -> Result<()> {
        let rules = self.module.sign_rules()?;
        let known: HashSet<u32> = rules.iter().map(|r| r.about).collect();
        let mut used = HashSet::default();
        let mut seen = HashSet::default();
        let mut all = !self.operations_in(s, x, &known, &mut used, &mut seen)?;
        for rule in &s.rules {
            let mut todo = vec![rule.ty];
            while let Some(x) = todo.pop() {
                if let S::Global(id, _) = self.a.get(x) && known.contains(&id) { used.insert(id); }
                todo.extend(self.a.get(x).children());
            }
        }
        all |= used.is_empty() && s.rules.is_empty();
        let mut instances = HashMap::default();
        let no_order = s.o.is_none();
        for r in rules.iter().filter(|r| all || used.contains(&r.about) || (no_order && r.sign == Sign::Apart)) {
            if no_order && r.sign != Sign::Apart { continue }
            let mark = self.a.mark();
            match self.rule_here(r.id, s.carrier, &mut instances) {
                Ok((f, ty)) => {
                    let made = self.rule_made(s.zero, Some(r.sign), ty)?;
                    let simple = self.simple_rule(s, f, ty)?;
                    s.rules.push(Rule { f, ty, age: 0, made, sign: Some(r.sign), simple });
                }
                Err(e) if e.is_resource_error() => return Err(e),
                // It is about a class that this type isn't in.
                Err(_) => { self.a.rollback(mark); instances.clear(); }
            }
        }
        Ok(())
    }

    fn unshift(&mut self, mut x: Local, n: u32) -> Result<Local> {
        if n == 0 { return Ok(x) }
        let zero = self.a.put(S::Zero)?;
        for _ in 0..n { x = self.a.sub(x, zero)?; }
        Ok(x)
    }

    /// Pre-analyze a positivity rule for direct structural matching without metas or rollback.
    fn simple_rule(&mut self, s: &mut Signs, f: Local, mut ty: Local) -> Result<Option<SimpleRule>> {
        if !self.a.is_ground(f) || !self.a.is_ground(ty) {
            return Ok(None);
        }
        if let S::Global(_, f_ls) = self.a.head_of(f) {
            let cl = self.carrier_level(s.carrier, 0)?;
            let args = self.a.levels.args(f_ls).to_vec();
            for l in args {
                if !self.a.levels.is_closed(l)? && self.a.levels.agree_one(l, cl).is_err() {
                    return Ok(None);
                }
            }
        }
        let mut doms = vec![];
        loop {
            ty = self.a.beta(ty)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            doms.push(dom);
            ty = rest;
        }
        let n = doms.len();
        if n == 0 { return Ok(None) }
        let (sign, subject) = if let Some((_, [below, above])) = self.either(ty) {
            let Some((lt1, x1, z1)) = self.sides(below)? else { return Ok(None) };
            let Some((lt2, z2, x2)) = self.sides(above)? else { return Ok(None) };
            if x1 != x2
                || self.a.has_free_below(lt1, n as u32)? || self.a.has_free_below(lt2, n as u32)?
                || self.a.has_free_below(z1, n as u32)? || self.a.has_free_below(z2, n as u32)?
            { return Ok(None) }
            let [lt1, lt2, z1, z2] = [self.unshift(lt1, n as u32)?, self.unshift(lt2, n as u32)?, self.unshift(z1, n as u32)?, self.unshift(z2, n as u32)?];
            let Some(mut o) = s.o.take() else { return Ok(None) };
            let ok = self.relation(&mut o, lt1)? == Some(Relation::Lt) && self.relation(&mut o, lt2)? == Some(Relation::Lt);
            s.o = Some(o);
            if !ok || !self.is_zero(s, z1)? || !self.is_zero(s, z2)? { return Ok(None) }
            (Sign::OrApart, x1)
        } else {
            if matches!(self.a.get(ty), S::Id(..) | S::Pi(..)) { return Ok(None) }
            let Some((rel, x, y)) = self.sides(ty)? else { return Ok(None) };
            if self.a.has_free_below(rel, n as u32)? { return Ok(None) }
            let rel_out = self.unshift(rel, n as u32)?;
            if let Some(apart) = s.apart && self.same(rel_out, apart)? {
                if !self.a.has_free_below(y, n as u32)? {
                    let y_out = self.unshift(y, n as u32)?;
                    if self.is_zero(s, y_out)? { (Sign::Apart, x) } else { return Ok(None) }
                } else { return Ok(None) }
            } else {
                let Some(mut o) = s.o.take() else { return Ok(None) };
                let rel_kind = self.relation(&mut o, rel_out)?;
                s.o = Some(o);
                let strict = match rel_kind {
                    Some(Relation::Lt) => true,
                    Some(Relation::Le) => false,
                    _ => return Ok(None),
                };
                if !self.a.has_free_below(x, n as u32)? && { let x_out = self.unshift(x, n as u32)?; self.is_zero(s, x_out)? } {
                    (if strict { Sign::Pos } else { Sign::NonNeg }, y)
                } else if !self.a.has_free_below(y, n as u32)? && { let y_out = self.unshift(y, n as u32)?; self.is_zero(s, y_out)? } {
                    (if strict { Sign::Neg } else { Sign::NonPos }, x)
                } else { return Ok(None) }
            }
        };
        let (S::Global(op, op_levels), args) = self.a.head_args(subject) else { return Ok(None) };
        let mut fixed = vec![];
        let mut first_var = 0;
        while first_var < args.len() && !self.a.has_free_below(args[first_var], n as u32)? {
            fixed.push(self.unshift(args[first_var], n as u32)?);
            first_var += 1;
        }
        let k = args.len() - first_var;
        if k == 0 || k > n { return Ok(None) }
        let mut arg_to_val = Vec::with_capacity(k);
        let mut seen = vec![false; k];
        for &a in &args[first_var..] {
            let S::Var(v) = self.a.get(a) else { return Ok(None) };
            let Some(binder) = n.checked_sub(1 + v as usize) else { return Ok(None) };
            if binder >= k || seen[binder] { return Ok(None) }
            seen[binder] = true;
            arg_to_val.push(binder);
        }
        let mut hyps = Vec::with_capacity(n - k);
        for (j, &dom) in doms.iter().enumerate().skip(k) {
            let drop = (j - k) as u32;
            if self.a.has_free_below(dom, drop)? { return Ok(None) }
            hyps.push(self.unshift(dom, drop)?);
        }
        Ok(Some(SimpleRule { sign, op, op_levels, fixed, arg_to_val, hyps }))
    }

    fn fixed_equal(&mut self, s: &mut Signs, a: Local, b: Local) -> Result<bool> {
        if a == b || self.a.alike(a, b)? { return Ok(true) }
        if let Some(&eq) = s.fixed_eq.get(&(a, b)) { return Ok(eq) }
        let eq = self.a.equal_within(self.module, a, b);
        s.fixed_eq.insert((a, b), eq);
        Ok(eq)
    }

    fn match_simple(&mut self, s: &mut Signs, simple: &SimpleRule, sign: Sign, x: Local) -> Result<Option<(Vec<Local>, Vec<Local>)>> {
        if !simple.sign.gives(sign) { return Ok(None) }
        let (S::Global(op, ls), args) = self.a.head_args(x) else { return Ok(None) };
        let k = simple.arg_to_val.len();
        if op != simple.op || args.len() != simple.fixed.len() + k { return Ok(None) }
        if self.a.levels.agree(simple.op_levels, ls).is_err() { return Ok(None) }
        for (p, &fix) in simple.fixed.iter().enumerate() {
            if !self.fixed_equal(s, args[p], fix)? { return Ok(None) }
        }
        let mut vals = vec![x; k];
        for (offset, &val_idx) in simple.arg_to_val.iter().enumerate() {
            vals[val_idx] = args[simple.fixed.len() + offset];
        }
        let mut subgoals = Vec::with_capacity(simple.hyps.len());
        for &h in &simple.hyps {
            let g = self.a.instantiate(h, &vals)?;
            subgoals.push(self.a.beta(g)?);
        }
        Ok(Some((vals, subgoals)))
    }

    /// Collect the operations that a number is made with. `false` if it is made
    /// in another way, as a pair of integers for example.
    fn operations_in(&mut self, s: &Signs, x: Local, known: &HashSet<u32>, used: &mut HashSet<u32>, seen: &mut HashSet<Local>) -> Result<bool> {
        self.a.tick(0)?;
        let mut x = self.a.zonk(x)?;
        if !seen.insert(x) { return Ok(true) }
        loop {
            let S::Global(id, _) = self.a.head_of(x) else { return Ok(matches!(self.a.head_of(x), S::Var(_) | S::Meta(_))) };
            if known.contains(&id) { used.insert(id); break }
            let inside = self.a.whnf(self.module, x, 0)?;
            if matches!(self.a.head_of(inside), S::Global(i, _) if i == id) { return Ok(true) }
            x = inside;
        }
        let (_, args) = self.a.head_args(x);
        for &y in args.iter() {
            if matches!(self.a.get(y), S::Var(_)) || seen.contains(&y) { continue }
            let Ok(ty) = self.neutral_type(y, 0) else { continue };
            if self.same(ty, s.carrier)? && !self.operations_in(s, y, known, used, seen)? { return Ok(false) }
        }
        Ok(true)
    }

    /// Whether this is a `∀`, and not `¬P`.
    fn for_all(&mut self, mut ty: Local) -> Result<bool> {
        let S::Pi(..) = self.a.get(ty) else { return Ok(false) };
        while let S::Pi(_, rest) = self.a.get(ty) { ty = rest; }
        Ok(!matches!(self.a.get(ty), S::Empty(_)))
    }

    /// What makes the number that a rule is about.
    fn rule_made(&mut self, zero: Local, sign: Option<Sign>, mut ty: Local) -> Result<Made> {
        let mut n = 0;
        while let S::Pi(_, rest) = self.a.get(ty) { (n, ty) = (n + 1, rest); }
        if let Some((_, [_, above])) = self.either(ty) { ty = above; }
        let Some((mut relation, x, y)) = self.sides(ty)? else { return Ok(Made { written: S::Zero, computed: S::Zero }) };
        let above = match sign {
            Some(Sign::Pos | Sign::NonNeg | Sign::OrApart) => true,
            Some(Sign::Neg | Sign::NonPos) => false,
            Some(Sign::Apart) | None => { let zero = self.a.shift(zero, n)?; x == zero || self.a.equal_within(self.module, x, zero) }
        };
        let (mut low, x) = if above { (x, y) } else { (y, x) };
        // These two aren't about the variables of the rule. Make them now as they
        // are outside of it, so that what is found out about them is kept.
        for _ in 0..n { (relation, low) = (self.a.sub(relation, zero)?, self.a.sub(low, zero)?); }
        self.made(x)
    }

    fn made(&mut self, x: Local) -> Result<Made> {
        let inside = self.a.whnf(self.module, x, 0)?;
        Ok(Made { written: self.a.head_of(x), computed: self.a.head_of(inside) })
    }

    /// A theorem about all types of a class, at this one.
    fn rule_here(&mut self, id: u32, carrier: Local, instances: &mut HashMap<Local, Local>) -> Result<(Local, Local)> {
        let (f, ty) = self.global(id, None)?;
        let S::Pi(sort, rest) = self.a.get(ty) else { return Err(err("a sign rule is about any type of a class")) };
        let level = self.carrier_level(carrier, 0)?;
        let own = self.a.put(S::Sort(level))?;
        self.a.attempt(self.module, sort, own, false)?;
        let mut ty = self.a.sub(rest, carrier)?;
        let mut f = self.a.put(S::App(f, carrier))?;
        loop {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            let S::Global(class, _) = self.a.head_of(dom) else { break };
            if !self.module.families.get(&class).is_some_and(|f| f.class) { break }
            let own = if let Some(&own) = instances.get(&dom) { own } else {
                let own = self.algebra_instance(dom)?;
                let own = self.a.zonk(own)?;
                instances.insert(dom, own);
                own
            };
            f = self.a.put(S::App(f, own))?;
            ty = self.a.sub(rest, own)?;
        }
        Ok((self.a.zonk(f)?, self.a.zonk(ty)?))
    }

    /// `A ∨ B`, as the head and the parts.
    fn either(&self, t: Local) -> Option<(S, [Local; 2])> {
        let (head @ S::Global(id, _), args) = self.a.head_args(t) else { return None };
        if self.module.library("std::core::logic", "Or") != Some(id) { return None }
        Some((head, args.try_into().ok()?))
    }

    fn is_zero(&mut self, s: &mut Signs, x: Local) -> Result<bool> {
        if x == s.zero { return Ok(true) }
        if let Some(&known) = s.zeros.get(&x) { return Ok(known) }
        if self.a.open_head(x) || matches!(self.a.head_of(x), S::Var(_)) { return Ok(false) }
        let zero = self.a.equal_within(self.module, x, s.zero);
        s.zeros.insert(x, zero);
        Ok(zero)
    }

    /// What a statement says about one number.
    fn sign_of(&mut self, s: &mut Signs, ty: Local) -> Result<Option<(Sign, Local)>> {
        if let Some((_, [below, above])) = self.either(ty) {
            let Some(mut o) = s.o.take() else { return Ok(None) };
            let (Some((lt, x, zero)), Some((also, low, y))) = (self.sides(below)?, self.sides(above)?) else { s.o = Some(o); return Ok(None) };
            let ok = self.relation(&mut o, lt)? == Some(Relation::Lt) && self.relation(&mut o, also)? == Some(Relation::Lt);
            s.o = Some(o);
            if !ok || !self.is_zero(s, zero)? || !self.is_zero(s, low)? { return Ok(None) }
            return Ok((x == y || self.a.equal_within(self.module, x, y)).then_some((Sign::OrApart, x)))
        }
        if matches!(self.a.get(ty), S::Id(..) | S::Pi(..)) { return Ok(None) }
        let Some((relation, x, y)) = self.sides(ty)? else { return Ok(None) };
        if let Some(apart) = s.apart && self.same(relation, apart)? {
            if self.is_zero(s, y)? { return Ok(Some((Sign::Apart, x))) }
            return Ok(None)
        }
        let Some(mut o) = s.o.take() else { return Ok(None) };
        let rel = self.relation(&mut o, relation)?;
        s.o = Some(o);
        let strict = match rel {
            Some(Relation::Lt) => true,
            Some(Relation::Le) => false,
            _ => return Ok(None),
        };
        if self.is_zero(s, x)? { return Ok(Some((if strict { Sign::Pos } else { Sign::NonNeg }, y))) }
        if self.is_zero(s, y)? { return Ok(Some((if strict { Sign::Neg } else { Sign::NonPos }, x))) }
        Ok(None)
    }

    /// With only this much of the context. Without `linarith` this finds the
    /// proof that needs the least of it.
    fn sign_within(&mut self, s: &mut Signs, limit: u64, arithmetic: bool, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        (s.limit, s.arithmetic) = (limit, arithmetic);
        s.seen.clear();
        s.fact_rows.clear();
        s.fact_rows_ready = false;
        // It lasts, and what is tried is undone.
        if arithmetic && s.r.is_none() && let Some(o) = &s.o { s.r = self.reader(o.same)?; }
        if let Some(r) = &mut s.r { r.start_over(false); }
        self.find_sign(s, sign, x, d)
    }

    /// Try something and undo it, with what was noted about its terms. What was
    /// found out about older terms stays.
    fn trying<T>(&mut self, s: &mut Signs, f: impl FnOnce(&mut Self, &mut Signs) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let end = self.a.term_count();
        let r_before = s.r.as_ref().map_or(0, Reader::cache_len);
        let result = self.undoing(|_| true, |el| f(el, s));
        if let Some(o) = &mut s.o { o.seen.retain(|x, _| x.index() < end); }
        s.zeros.retain(|x, _| x.index() < end);
        s.fingerprints.retain(|x, _| x.index() < end);
        s.fixed_eq.retain(|&(a, b), _| a.index() < end && b.index() < end);
        if s.r.as_ref().is_some_and(|r| r.cache_len() != r_before) {
            if let Some(r) = &mut s.r { r.start_over(false); }
            s.fact_rows.clear();
            s.fact_rows_ready = false;
        }
        result
    }

    fn find_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        self.a.tick(d)?;
        let x = self.a.zonk(x)?;
        let x = self.a.beta(x)?;
        if self.a.unsolved(x)? > 0 { return Ok(None) }
        let key = (sign, self.a.fingerprint(x, &mut s.fingerprints, 0)?);
        if let Some(found) = s.seen.get(&key) { return Ok(found.clone()) }
        // A rule that leads back here is no help.
        s.seen.insert(key, None);
        let plan = self.new_sign(s, sign, x, d)?;
        s.seen.insert(key, plan.clone());
        Ok(plan)
    }

    fn solve_parts(&mut self, s: &mut Signs, tys: &[Local], d: usize) -> Result<Option<Vec<Plan>>> {
        if tys.is_empty() { return Ok(Some(vec![])) }
        let mut order: Vec<usize> = (0..tys.len()).collect();
        // Check smaller subgoals first so cheap failures (like `2 < 0`) prune before deep recursion.
        if order.len() > 1 { order.sort_by_key(|&j| tys[j].index()); }
        let mut out: Vec<Option<Plan>> = vec![None; tys.len()];
        for j in order {
            let Some(part) = self.find_part(s, tys[j], d)? else { return Ok(None) };
            out[j] = Some(part);
        }
        Ok(Some(out.into_iter().map(Option::unwrap).collect()))
    }

    fn new_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        let mut best: Option<(u64, Plan)> = None;
        for i in 0..s.known.len() {
            let k = &s.known[i];
            if k.age <= s.limit && k.sign.gives(sign) && (k.x == x || self.a.equal_within(self.module, k.x, x)) {
                if s.arithmetic { return Ok(Some(Plan::Known(i))) }
                // They are in the order of their age.
                best = Some((k.age, Plan::Known(i)));
                break
            }
        }
        let made = self.made(x)?;
        for i in 0..s.rules.len() {
            if best.as_ref().is_some_and(|b| s.rules[i].age >= b.0) { continue }
            if s.rules[i].age > s.limit || s.rules[i].sign.is_some_and(|own| !own.gives(sign)) || !s.rules[i].made.fits(made) { continue }
            let simple_match = if let Some(simple) = s.rules[i].simple.take() {
                let matched = self.match_simple(s, &simple, sign, x);
                s.rules[i].simple = Some(simple);
                matched?
            } else { None };
            let parts = if let Some((_, subgoals)) = simple_match {
                self.solve_parts(s, &subgoals, d)?
            } else {
                self.trying(s, |el, s| {
                    let Some((_, _, holes)) = el.applied_rule(s, i, sign, x)? else { return Ok(None) };
                    let tys: Vec<Local> = holes.into_iter().map(|(_, ty)| ty).collect();
                    el.solve_parts(s, &tys, d)
                })??
            };
            let Some(parts) = parts else { continue };
            let plan = Plan::Rule(i, parts);
            if s.arithmetic { return Ok(Some(plan)) }
            let age = s.newest(&plan);
            if best.as_ref().is_none_or(|b| age < b.0) { best = Some((age, plan)); }
        }
        if !s.arithmetic { return Ok(best.map(|b| b.1)) }
        let sides = if matches!(sign, Sign::Apart | Sign::OrApart) { &[Sign::Pos, Sign::Neg][..] } else { &[sign][..] };
        for &side in sides {
            if !self.can_sum_sign(s, side, x, d)? { continue }
            let found = self.trying(s, |el, s| el.sum_sign(s, side, x, d))?;
            match found {
                Ok(_) => return Ok(Some(Plan::Sum(side))),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
        }
        Ok(None)
    }

    fn can_sum_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<bool> {
        if s.o.is_none() { return Ok(false) }
        if matches!(self.a.get(x), S::Var(_)) && s.sums.iter().all(|f| f.1 > s.limit) { return Ok(false) }
        let Some(mut r) = s.r.take() else { return Ok(false) };
        let res = (|| -> Result<bool> {
            if !s.fact_rows_ready {
                s.fact_rows.clear();
                for (f, age) in &s.sums {
                    if *age <= s.limit { s.fact_rows.push(self.fact_poly(&mut r, f, d)?); }
                }
                s.fact_rows_ready = true;
            }
            let goal = match sign {
                Sign::Pos => Goal::Lt(s.zero, x),
                Sign::Neg => Goal::Lt(x, s.zero),
                Sign::NonNeg => Goal::Le(s.zero, x),
                Sign::NonPos | Sign::Apart | Sign::OrApart => Goal::Le(x, s.zero),
            };
            self.can_sum(&mut r, goal, &s.fact_rows, d)
        })();
        s.r = Some(r);
        match res {
            Ok(ok) => Ok(ok),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(false),
        }
    }

    /// A theorem at this number, with what it still asks for.
    #[allow(clippy::type_complexity)]
    fn applied_rule(&mut self, s: &mut Signs, i: usize, sign: Sign, x: Local) -> Result<Option<(Sign, Local, Vec<(Local, Local)>)>> {
        // What nothing made has no operation.
        if matches!(self.a.get(x), S::Var(_)) { return Ok(None) }
        let (mut f, mut ty) = (s.rules[i].f, s.rules[i].ty);
        let mut holes = vec![];
        loop {
            ty = self.a.beta(ty)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            let hole = self.a.fresh(self.ctx, dom)?;
            holes.push((hole, dom));
            f = self.a.put(S::App(f, hole))?;
            ty = self.a.sub(rest, hole)?;
        }
        let Some((own, y)) = self.sign_of(s, ty)? else { return Ok(None) };
        if !own.gives(sign) || self.a.open_head(y) { return Ok(None) }
        match self.a.attempt(self.module, y, x, false) {
            Ok(()) => {}
            Err(e) if e.is_resource_error() && e.message != "fuel" => return Err(e),
            Err(_) => return Ok(None),
        }
        let mut open = vec![];
        for (hole, dom) in holes {
            let found = self.a.zonk(hole)?;
            if !self.a.open_head(found) { continue }
            let dom = self.a.zonk(dom)?;
            if self.a.unsolved(dom)? > 0 { return Ok(None) }
            open.push((hole, self.a.beta(dom)?));
        }
        Ok(Some((own, f, open)))
    }

    fn find_part(&mut self, s: &mut Signs, ty: Local, d: usize) -> Result<Option<Plan>> {
        if let Some((sign, x)) = self.sign_of(s, ty)? { return self.find_sign(s, sign, x, d + 1) }
        for i in 0..s.scope.len() {
            let (_, own, age) = s.scope[i];
            if age <= s.limit && self.a.equal_within(self.module, own, ty) { return Ok(Some(Plan::Exact(i))) }
        }
        // `0 < n` for a count.
        match self.undoing(|_| true, |el| el.by_call("omega", &[], ty, d + 1))? {
            Ok(_) => Ok(Some(Plan::Omega)),
            Err(e) if e.message == SYNC => { self.module.asked.set(true); Err(e) }
            Err(_) => Ok(None),
        }
    }

    fn sum_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Local> {
        let goal = match sign {
            Sign::Pos => Goal::Lt(s.zero, x),
            Sign::Neg => Goal::Lt(x, s.zero),
            Sign::NonNeg => Goal::Le(s.zero, x),
            Sign::NonPos | Sign::Apart | Sign::OrApart => Goal::Le(x, s.zero),
        };
        let o = s.o.as_ref().ok_or_else(|| err("positivity needs a ring, and this order has none"))?;
        let mut r = s.r.take().ok_or_else(|| err("positivity needs a ring, and this order has none"))?;
        r.start_over(false);
        let facts: Vec<_> = s.sums.iter().filter(|f| f.1 <= s.limit).map(|f| f.0.clone()).collect();
        let result = self.sum(o, &mut r, goal, &facts, d).and_then(|x| x.ok_or_else(|| err("no sum")));
        r.forget();
        s.r = Some(r);
        result
    }

    fn sign_proof(&mut self, s: &mut Signs, plan: &Plan, ty: Local, d: usize) -> Result<Local> {
        if let Plan::Omega = plan { return self.by_call("omega", &[], ty, d) }
        if let Plan::Exact(i) = plan { return Ok(s.scope[*i].0) }
        let Some((sign, x)) = self.sign_of(s, ty)? else { return Err(err("positivity lost its goal")) };
        let (own, proof) = match plan {
            Plan::Known(i) => (s.known[*i].sign, s.known[*i].proof),
            Plan::Sum(side) => (*side, self.sum_sign(s, *side, x, d)?),
            Plan::Rule(i, parts) => {
                let simple_match = if let Some(simple) = s.rules[*i].simple.take() {
                    let matched = self.match_simple(s, &simple, sign, x);
                    let own = simple.sign;
                    s.rules[*i].simple = Some(simple);
                    matched?.map(|(vals, subgoals)| (own, vals, subgoals))
                } else { None };
                if let Some((own, mut args, subgoals)) = simple_match {
                    for (subgoal, part) in subgoals.into_iter().zip(parts) {
                        args.push(self.sign_proof(s, part, subgoal, d + 1)?);
                    }
                    let f = s.rules[*i].f;
                    (own, self.a.apply(f, &args)?)
                } else {
                    let (own, f, holes) = self.applied_rule(s, *i, sign, x)?.ok_or_else(|| err("positivity lost a rule"))?;
                    for ((hole, ty), part) in holes.into_iter().zip(parts) {
                        let proof = self.sign_proof(s, part, ty, d + 1)?;
                        self.a.attempt(self.module, hole, proof, false)?;
                    }
                    (own, self.a.zonk(f)?)
                }
            }
            Plan::Exact(_) | Plan::Omega => unreachable!(),
        };
        if own == sign { return Ok(proof) }
        let o = s.o.as_ref().ok_or_else(|| err("positivity lost its order"))?;
        match (own, sign) {
            (Sign::Pos, Sign::NonNeg) => Ok(self.order_law(o, "le_of_lt", &[s.zero, x, proof])?.0),
            (Sign::Neg, Sign::NonPos) => Ok(self.order_law(o, "le_of_lt", &[x, s.zero, proof])?.0),
            (Sign::Pos, Sign::Apart) => Ok(self.order_law(o, "apart_of_pos", &[x, proof])?.0),
            (Sign::Neg, Sign::Apart) => Ok(self.order_law(o, "apart_of_neg", &[x, proof])?.0),
            (Sign::OrApart, Sign::Apart) => Ok(self.order_law(o, "apart_of_or", &[x, proof])?.0),
            (Sign::Apart, Sign::OrApart) => Ok(self.order_law(o, "lt_of_apart_zero", &[x, proof])?.0),
            (Sign::Pos | Sign::Neg, Sign::OrApart) => {
                let Some((S::Global(or, levels), [below, above])) = self.either(ty) else { return Err(err("positivity lost its goal")) };
                let side = self.module.families[&or].constructors().start + u32::from(own == Sign::Pos);
                let f = self.a.put(S::Global(side, levels))?;
                self.a.apply(f, &[below, above, proof])
            }
            _ => Err(err("positivity lost its goal")),
        }
    }

    /// Which part of the number nothing is known about.
    fn no_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Box<Error>> {
        s.limit = u64::MAX;
        s.arithmetic = s.o.is_some();
        s.seen.clear();
        let other = match sign { Sign::Pos | Sign::NonNeg => Sign::Neg, Sign::Neg | Sign::NonPos => Sign::Pos, Sign::Apart | Sign::OrApart => sign };
        if s.o.is_some() && other != sign && self.find_sign(s, other, x, d)?.is_some() {
            let x = self.format_local(x, self.ctx.len());
            return Ok(err(format!("it is the other way around: {}", other.says(&x, true))))
        }
        self.missing_sign(s, sign, x, d, 0).map(err)
    }

    fn negates(&mut self, s: &Signs, x: Local) -> Result<bool> {
        let S::App(f, _) = self.a.get(x) else { return Ok(false) };
        let neg = if let Some(o) = &s.o { self.order_field(o, "neg")?.0 }
            else if let Some((neg, _)) = self.declared(crate::declared::NEGATE, s.carrier)? { neg }
            else { return Ok(false) };
        Ok(self.a.equal_within(self.module, f, neg))
    }

    fn missing_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize, depth: usize) -> Result<String> {
        // A rule that ends with just this says it best, and of those the one
        // that got furthest.
        let mut best: Option<((bool, usize), String)> = None;
        for i in 0..s.rules.len() {
            if depth == 16 { break }
            let found = self.trying(s, |el, s| {
                let Some((own, _, holes)) = el.applied_rule(s, i, sign, x)? else { return Ok(None) };
                let (mut missing, mut known) = (None, 0);
                for (_, ty) in holes {
                    if el.find_part(s, ty, d)?.is_some() { known += 1 } else if missing.is_none() { missing = Some(ty); }
                }
                let Some(ty) = missing else { return Ok(None) };
                let rank = (own == sign, known);
                // For `x - x` nobody forgot what `x` is.
                if rank == (false, 0) && el.sign_of(s, ty)?.is_some() { return Ok(None) }
                // In `1 - c` it isn't the sign of `c` that somebody forgot.
                if let Some((_, part)) = el.sign_of(s, ty)? && el.negates(s, part)? && !el.negates(s, x)? { return Ok(None) }
                if best.as_ref().is_some_and(|b| b.0 >= rank) { return Ok(None) }
                let text = if let Some((sign, x)) = el.sign_of(s, ty)? { el.missing_sign(s, sign, x, d, depth + 1)? } else {
                    let ty = el.format_local(ty, el.ctx.len());
                    format!("nothing here proves `{ty}`")
                };
                Ok(Some((rank, text)))
            })??;
            if found.is_some() { best = found; }
        }
        if let Some((_, text)) = best { return Ok(text) }
        let part = self.format_local(x, self.ctx.len());
        let ordered = s.o.is_some();
        if self.is_zero(s, x)? { return Ok(if matches!(sign, Sign::Apart | Sign::OrApart) { "this is 0, and 0 has no inverse".into() } else { format!("this is 0, and not {}", if sign == Sign::Pos { "above it" } else { "below it" }) }) }
        let mut text = format!("nothing here says that {}", sign.says(&part, ordered));
        for known in &s.known {
            if self.a.equal_within(self.module, known.x, x) { text += &format!(", only that {}", known.sign.says("it", ordered).replace('`', "")); break }
        }
        Ok(text)
    }
}
