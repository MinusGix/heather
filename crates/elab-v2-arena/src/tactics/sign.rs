//! `sign` finds on which side of zero a number is, from how it is made:
//!
//! ```text
//! theorem t({ a, b: K }, ha: 0 < a, hb: 0 <= b): 0 < a * (b + 1) { by sign }
//! ```
//!
//! It proves `0 < x`, `x < 0`, `0 <= x`, `x <= 0`, and `x < 0 ∨ 0 < x`, which
//! is what `x⁻¹` needs. It looks for a fact in scope about `x`, then for a
//! theorem about the operation that made `x`, and asks the same of its parts.
//! `register sign name;` adds such a theorem. A part that no theorem is about
//! is left to `linarith`.
//!
//! The proof in `x⁻¹` is a part of the number, so which one is found shouldn't
//! change when a proof goes on. Only as much of the context counts as it takes:
//! what comes later is as if it weren't there.
use super::*;
use super::ordered::{Fact, Goal, Order, Relation};
use super::relation::Reader;
use crate::solve::Node as S;
use heather_k1::hash::HashMap;

/// What can be known about a number, or asked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Sign { Pos, Neg, NonNeg, NonPos, Apart }

impl Sign {
    /// Whether knowing this is enough.
    fn gives(self, wanted: Sign) -> bool {
        use Sign::*;
        self == wanted || matches!((self, wanted), (Pos, NonNeg | Apart) | (Neg, NonPos | Apart))
    }
    fn says(self, x: &str) -> String {
        match self {
            Sign::Pos => format!("`{x}` is above 0"),
            Sign::Neg => format!("`{x}` is below 0"),
            Sign::NonNeg => format!("`{x}` is not below 0"),
            Sign::NonPos => format!("`{x}` is not above 0"),
            Sign::Apart => format!("`{x}` is above or below 0"),
        }
    }
}

/// A theorem about signs, or a hypothesis that is a `∀`.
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

struct Rule { f: Local, ty: Local, age: u64, made: Made }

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
            Plan::Sum(..) | Plan::Omega => self.limit,
        }
    }
}

type Seen = HashMap<(Sign, [u64; 2]), Option<Plan>>;

struct Signs {
    o: Order,
    zero: Local,
    r: Option<Reader>,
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
    /// The theorems that `sign` can use, in an order that doesn't depend on
    /// how they were imported.
    fn sign_rules(&self) -> Vec<u32> {
        let mut rules = self.registrations.sign.clone();
        rules.sort_by_cached_key(|&id| self.global_name(id));
        rules
    }

    /// Whether `sign` can use a theorem. It has to say on which side of zero a
    /// call of some function is, and may only ask that about what the function
    /// is called with, so that a search with it ends.
    pub(crate) fn sign_rule(&self, id: u32) -> Result<()> {
        let mut ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
        let mut given = vec![];
        while let Pi(dom, rest) = &*ty.clone() { given.push(dom.clone()); ty = rest.clone(); }
        let refuse = |why: &str| Err(err(format!("`{}` can't be a rule for `sign`: {why}", self.global_name(id))));
        let Some(x) = self.signed(&ty) else { return refuse("it doesn't end in `0 < x`, `x < 0`, `0 <= x`, `x <= 0` or `x < 0 ∨ 0 < x`") };
        if !matches!(**x.spine().0, Const(..)) { return refuse("it is about any number, and not about an operation") }
        fn has(x: &E, y: &E) -> bool { x == y || matches!(&**x, App(f, a) if has(f, y) || has(a, y)) }
        for (i, dom) in given.iter().enumerate() {
            let Some(y) = self.signed(dom) else { continue };
            let y = super::facts::up(&y, given.len() - i)?;
            if x == y || !has(&x, &y) { return refuse("it asks for the sign of something that isn't a part of the number it is about") }
        }
        Ok(())
    }

    /// The number that a claim about signs is about.
    fn signed(&self, ty: &E) -> Option<E> {
        let (head, args) = ty.spine();
        let [.., x, y] = &args[..] else { return None };
        if matches!(**head, Const(id, _) if self.library("std::core::logic", "Or") == Some(id)) { return self.signed(y) }
        let zero = |t: &E| matches!(**t.spine().0, Const(id, _) if self.observations.get(&id).is_some_and(|&(class, _)| {
            let f = &self.families[&class];
            f.operators.iter().any(|o| o.0 == "0" && id == class + 2 + o.1 as u32)
        }));
        if zero(x) { Some(y.clone()) } else if zero(y) { Some(x.clone()) } else { None }
    }
}

impl Elab<'_, '_> {
    pub(super) fn sign(&mut self, goal: Local, d: usize) -> Result<Local> {
        let goal = self.a.zonk(goal)?;
        let goal = self.a.beta(goal)?;
        if self.a.unsolved(goal)? > 0 {
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("sign needs to know the number, and in `{text}` a part is still open")))
        }
        let scope = self.aged_facts()?;
        // A class that is still being declared has no order to work with.
        let mut order = None;
        for part in self.either(goal).map_or(vec![goal], |e| e.1.to_vec()) {
            if order.is_none() { order = self.goal_order(part, 0)?; }
        }
        let Some(o) = order else {
            for &(proof, ty, _) in &scope { if self.a.equal_within(self.module, ty, goal) { return Ok(proof) } }
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("sign proves `0 < x`, `0 <= x`, `x < 0`, `x <= 0` and `x < 0 ∨ 0 < x` in an ordered ring, and this is `{text}`")))
        };
        let mut s = self.signs(o, scope)?;
        let Some((sign, x)) = self.sign_of(&mut s, goal)? else {
            let text = self.format_local(goal, self.ctx.len());
            return Err(err(format!("sign proves `0 < x`, `0 <= x`, `x < 0`, `x <= 0` and `x < 0 ∨ 0 < x`, and this is `{text}`. Try `linarith`")))
        };
        let mut ages: Vec<u64> = s.scope.iter().map(|x| x.2).collect();
        ages.sort_unstable();
        ages.dedup();
        ages.insert(0, 0);
        let Some(mut plan) = self.sign_within(&mut s, u64::MAX, sign, x, d)? else { return Err(self.no_sign(&mut s, sign, x, d)?) };
        // The least that is enough. More never makes it fail. Most often it
        // is what the first proof used, so ask next for a bit less than that.
        let needed = |s: &Signs, plan: &Plan| { let age = s.newest(plan); ages.partition_point(|&a| a < age) };
        let (mut low, mut high, mut near) = (0, needed(&s, &plan).min(ages.len() - 1), true);
        while low < high {
            let mid = if near { high - 1 } else { (low + high) / 2 };
            near = false;
            match self.sign_within(&mut s, ages[mid], sign, x, d)? {
                Some(found) => { high = needed(&s, &found).min(mid); plan = found; }
                None => low = mid + 1,
            }
        }
        // The first proof was made with more in view, and could differ.
        s.limit = ages[high];
        if let Some(found) = self.sign_within(&mut s, ages[high], sign, x, d)? { plan = found; }
        self.sign_proof(&mut s, &plan, goal, d)
    }

    fn signs(&mut self, o: Order, scope: Vec<(Local, Local, u64)>) -> Result<Signs> {
        let zero = self.order_field(&o, "zero")?.0;
        let mut s = Signs { o, zero, r: None, rules: vec![], known: vec![], scope, sums: vec![], limit: u64::MAX, arithmetic: false, seen: Seen::default() };
        for (proof, ty, age) in s.scope.clone() {
            if let Some((sign, x)) = self.sign_of(&mut s, ty)? {
                s.known.push(Known { sign, x, proof, age });
                if sign == Sign::Apart { continue }
            } else if self.for_all(ty)? {
                let made = self.rule_made(zero, ty)?;
                s.rules.push(Rule { f: proof, ty, age, made });
                continue
            }
            let mut facts = vec![];
            self.facts_in(&mut s.o, proof, ty, 0, &mut facts)?;
            for f in facts {
                let (low, high) = (self.is_zero(&s, f.left)?, self.is_zero(&s, f.right)?);
                if low { s.known.push(Known { sign: if f.strict { Sign::Pos } else { Sign::NonNeg }, x: f.right, proof: f.proof, age }); }
                if high { s.known.push(Known { sign: if f.strict { Sign::Neg } else { Sign::NonPos }, x: f.left, proof: f.proof, age }); }
                s.sums.push((f, age));
            }
        }
        for id in self.module.sign_rules() {
            let mark = self.a.mark();
            match self.rule_here(id, &s.o) {
                Ok((f, ty)) => { let made = self.rule_made(zero, ty)?; s.rules.push(Rule { f, ty, age: 0, made }); }
                Err(e) if e.is_resource_error() => return Err(e),
                // It is about a class that this type isn't in.
                Err(_) => self.a.rollback(mark),
            }
        }
        s.known.sort_by_key(|k| k.age);
        Ok(s)
    }

    /// Whether this is a `∀`, and not `¬P`.
    fn for_all(&mut self, mut ty: Local) -> Result<bool> {
        let S::Pi(..) = self.a.get(ty) else { return Ok(false) };
        while let S::Pi(_, rest) = self.a.get(ty) { ty = rest; }
        Ok(!matches!(self.a.get(ty), S::Empty(_)))
    }

    /// What makes the number that a rule is about.
    fn rule_made(&mut self, zero: Local, mut ty: Local) -> Result<Made> {
        let mut n = 0;
        while let S::Pi(_, rest) = self.a.get(ty) { (n, ty) = (n + 1, rest); }
        if let Some((_, [_, above])) = self.either(ty) { ty = above; }
        let zero = self.a.shift(zero, n)?;
        let Some((_, x, y)) = self.sides(ty)? else { return Ok(Made { written: S::Zero, computed: S::Zero }) };
        let x = if x == zero || self.a.equal_within(self.module, x, zero) { y } else { x };
        self.made(x)
    }

    fn made(&mut self, x: Local) -> Result<Made> {
        let inside = self.a.whnf(self.module, x, 0)?;
        Ok(Made { written: self.a.head_of(x), computed: self.a.head_of(inside) })
    }

    /// A theorem about all types of a class, at this one.
    fn rule_here(&mut self, id: u32, o: &Order) -> Result<(Local, Local)> {
        let (f, ty) = self.global(id, None)?;
        let S::Pi(sort, rest) = self.a.get(ty) else { return Err(err("a sign rule is about any type of a class")) };
        let level = self.carrier_level(o.carrier, 0)?;
        let own = self.a.put(S::Sort(level))?;
        self.a.attempt(self.module, sort, own, false)?;
        let mut ty = self.a.sub(rest, o.carrier)?;
        let mut f = self.a.put(S::App(f, o.carrier))?;
        loop {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            let S::Global(class, _) = self.a.head_of(dom) else { break };
            if !self.module.families.get(&class).is_some_and(|f| f.class) { break }
            let own = self.algebra_instance(dom)?;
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

    fn is_zero(&mut self, s: &Signs, x: Local) -> Result<bool> {
        if x == s.zero { return Ok(true) }
        if self.a.open_head(x) || matches!(self.a.head_of(x), S::Var(_)) { return Ok(false) }
        Ok(self.a.equal_within(self.module, x, s.zero))
    }

    /// What a statement says about one number.
    fn sign_of(&mut self, s: &mut Signs, ty: Local) -> Result<Option<(Sign, Local)>> {
        if let Some((_, [below, above])) = self.either(ty) {
            let (Some((lt, x, zero)), Some((also, low, y))) = (self.sides(below)?, self.sides(above)?) else { return Ok(None) };
            for relation in [lt, also] { if self.relation(&mut s.o, relation)? != Some(Relation::Lt) { return Ok(None) } }
            if !self.is_zero(s, zero)? || !self.is_zero(s, low)? { return Ok(None) }
            return Ok((x == y || self.a.equal_within(self.module, x, y)).then_some((Sign::Apart, x)))
        }
        if matches!(self.a.get(ty), S::Id(..) | S::Pi(..)) { return Ok(None) }
        let Some((relation, x, y)) = self.sides(ty)? else { return Ok(None) };
        let strict = match self.relation(&mut s.o, relation)? {
            Some(Relation::Lt) => true,
            Some(Relation::Le) => false,
            _ => return Ok(None),
        };
        if self.is_zero(s, x)? { return Ok(Some((if strict { Sign::Pos } else { Sign::NonNeg }, y))) }
        if self.is_zero(s, y)? { return Ok(Some((if strict { Sign::Neg } else { Sign::NonPos }, x))) }
        Ok(None)
    }

    /// With only this much of the context, and `linarith` last.
    fn sign_within(&mut self, s: &mut Signs, limit: u64, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        s.limit = limit;
        for arithmetic in [false, true] {
            s.arithmetic = arithmetic;
            s.seen.clear();
            // It lasts, and what is tried is undone.
            if arithmetic && s.r.is_none() { s.r = self.reader(s.o.same)?; }
            let plan = self.find_sign(s, sign, x, d)?;
            if plan.is_some() { return Ok(plan) }
        }
        Ok(None)
    }

    /// Try something and undo it, with what was noted about its terms.
    fn trying<T>(&mut self, s: &mut Signs, f: impl FnOnce(&mut Self, &mut Signs) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let seen = s.o.seen.clone();
        let result = self.undoing(|_| true, |el| f(el, s));
        s.o.seen = seen;
        result
    }

    fn find_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        self.a.tick(d)?;
        let x = self.a.zonk(x)?;
        let x = self.a.beta(x)?;
        if self.a.unsolved(x)? > 0 { return Ok(None) }
        let key = (sign, self.a.fingerprint(x, &mut Default::default(), 0)?);
        if let Some(found) = s.seen.get(&key) { return Ok(found.clone()) }
        // A rule that leads back here is no help.
        s.seen.insert(key, None);
        let plan = self.new_sign(s, sign, x, d)?;
        s.seen.insert(key, plan.clone());
        Ok(plan)
    }

    fn new_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Option<Plan>> {
        for i in 0..s.known.len() {
            let k = &s.known[i];
            if k.age <= s.limit && k.sign.gives(sign) && (k.x == x || self.a.equal_within(self.module, k.x, x)) { return Ok(Some(Plan::Known(i))) }
        }
        let made = self.made(x)?;
        for i in 0..s.rules.len() {
            if s.rules[i].age > s.limit || !s.rules[i].made.fits(made) { continue }
            let parts = self.trying(s, |el, s| {
                let Some((_, _, holes)) = el.applied_rule(s, i, sign, x)? else { return Ok(None) };
                let mut parts = vec![];
                for (_, ty) in holes {
                    let Some(part) = el.find_part(s, ty, d)? else { return Ok(None) };
                    parts.push(part);
                }
                Ok(Some(parts))
            })??;
            if let Some(parts) = parts { return Ok(Some(Plan::Rule(i, parts))) }
        }
        if !s.arithmetic { return Ok(None) }
        let sides = if sign == Sign::Apart { &[Sign::Pos, Sign::Neg][..] } else { &[sign][..] };
        for &side in sides {
            let found = self.trying(s, |el, s| el.sum_sign(s, side, x, d))?;
            match found {
                Ok(_) => return Ok(Some(Plan::Sum(side))),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
        }
        Ok(None)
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
            Sign::NonPos | Sign::Apart => Goal::Le(x, s.zero),
        };
        let mut r = s.r.take().ok_or_else(|| err("sign needs a ring, and this order has none"))?;
        r.seen.clear();
        let facts: Vec<_> = s.sums.iter().filter(|f| f.1 <= s.limit).map(|f| f.0.clone()).collect();
        (r.unfold, r.atoms) = (false, vec![]);
        let result = self.sum(&s.o, &mut r, goal, &facts, d).and_then(|x| x.ok_or_else(|| err("no sum")));
        r.seen.clear();
        r.atoms.clear();
        s.r = Some(r);
        result
    }

    fn sign_proof(&mut self, s: &mut Signs, plan: &Plan, ty: Local, d: usize) -> Result<Local> {
        if let Plan::Omega = plan { return self.by_call("omega", &[], ty, d) }
        if let Plan::Exact(i) = plan { return Ok(s.scope[*i].0) }
        let Some((sign, x)) = self.sign_of(s, ty)? else { return Err(err("sign lost its goal")) };
        let (own, proof) = match plan {
            Plan::Known(i) => (s.known[*i].sign, s.known[*i].proof),
            Plan::Sum(side) => (*side, self.sum_sign(s, *side, x, d)?),
            Plan::Rule(i, parts) => {
                let (own, f, holes) = self.applied_rule(s, *i, sign, x)?.ok_or_else(|| err("sign lost a rule"))?;
                for ((hole, ty), part) in holes.into_iter().zip(parts) {
                    let proof = self.sign_proof(s, part, ty, d + 1)?;
                    self.a.attempt(self.module, hole, proof, false)?;
                }
                (own, self.a.zonk(f)?)
            }
            Plan::Exact(_) | Plan::Omega => unreachable!(),
        };
        if own == sign { return Ok(proof) }
        match (own, sign) {
            (Sign::Pos, Sign::NonNeg) => Ok(self.order_law(&s.o, "le_of_lt", &[s.zero, x, proof])?.0),
            (Sign::Neg, Sign::NonPos) => Ok(self.order_law(&s.o, "le_of_lt", &[x, s.zero, proof])?.0),
            _ => {
                let Some((S::Global(or, levels), [below, above])) = self.either(ty) else { return Err(err("sign lost its goal")) };
                let side = self.module.families[&or].constructors().start + u32::from(own == Sign::Pos);
                let f = self.a.put(S::Global(side, levels))?;
                self.a.apply(f, &[below, above, proof])
            }
        }
    }

    /// Which part of the number nothing is known about.
    fn no_sign(&mut self, s: &mut Signs, sign: Sign, x: Local, d: usize) -> Result<Box<Error>> {
        s.limit = u64::MAX;
        s.arithmetic = true;
        s.seen.clear();
        let other = match sign { Sign::Pos | Sign::NonNeg => Sign::Neg, Sign::Neg | Sign::NonPos => Sign::Pos, Sign::Apart => sign };
        if other != sign && self.find_sign(s, other, x, d)?.is_some() {
            let x = self.format_local(x, self.ctx.len());
            return Ok(err(format!("it is the other way around: {}", other.says(&x))))
        }
        self.missing_sign(s, sign, x, d, 0).map(err)
    }

    fn negates(&mut self, s: &Signs, x: Local) -> Result<bool> {
        let S::App(f, _) = self.a.get(x) else { return Ok(false) };
        let neg = self.order_field(&s.o, "neg")?.0;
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
        if self.is_zero(s, x)? { return Ok(if sign == Sign::Apart { "this is 0, and 0 has no inverse".into() } else { format!("this is 0, and not {}", if sign == Sign::Pos { "above it" } else { "below it" }) }) }
        let mut text = format!("nothing here says that {}", sign.says(&part));
        for i in 0..s.known.len() {
            let known = (s.known[i].x, s.known[i].sign);
            if self.a.equal_within(self.module, known.0, x) { text += &format!(", only that {}", known.1.says("it").replace('`', "")); break }
        }
        Ok(text)
    }
}
