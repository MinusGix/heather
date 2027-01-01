//! Equations with variables, and rewriting before another proof.
use super::*;

/// `left == right` for all values of the variables that fit.
#[derive(Clone)]
pub(super) struct Rule {
    vars: Vec<Local>,
    /// Claims about the variables that must be known, with their proofs' variables.
    conditions: Vec<(Local, Local)>,
    ty: Local,
    left: Local,
    right: Local,
    proof: Local,
    /// Universes that each use tells.
    loose: Vec<u16>,
    /// Whether each use has to find a proof in bars.
    finds: bool,
}

/// Rewriting stops after this many steps.
const STEPS: usize = 2000;

/// Only rigid heads can rule out a match. Universe arguments are matched
/// later, and a variable of a rule may stand for a function.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Head { Global(u32), Rec(u32), Local(crate::solve::MetaId) }

fn rigid(head: N) -> Option<Head> {
    match head {
        N::Global(id, _) => Some(Head::Global(id)),
        N::Rec(id, _) => Some(Head::Rec(id)),
        N::Meta(m) => Some(Head::Local(m)),
        _ => None,
    }
}

/// Merge the matching and wildcard rules in source order with a single
/// bit mask. Extra rules (including temporary offers) are tried as usual.
#[derive(Default)]
pub(super) struct ByHead {
    heads: HashMap<Head, u64>,
    indexed: u64,
}

impl ByHead {
    fn candidates(&self, head: N, count: usize) -> impl Iterator<Item = usize> + use<> {
        let hits = rigid(head).and_then(|key| self.heads.get(&key)).copied().unwrap_or(0);
        let mut bits = hits | !self.indexed;
        if count < 64 { bits &= (1 << count) - 1; }
        std::iter::from_fn(move || {
            if bits == 0 { return None }
            let i = bits.trailing_zeros();
            bits &= bits - 1;
            Some(i as usize)
        }).chain(64..count)
    }
}

#[test]
fn rule_order_includes_wildcards_and_unindexed_rules() {
    let mut index = ByHead::default();
    index.heads.insert(Head::Global(7), 0b1010);
    index.heads.insert(Head::Global(8), 0b0001);
    index.indexed = 0b1011;
    assert!(index.candidates(N::Global(7, 1), 4).eq([1, 2, 3]));
    assert!(index.candidates(N::Global(8, 0), 5).eq([0, 2, 4]));
    assert!(index.candidates(N::Rec(7, 0), 4).eq([2]));
    assert!(index.candidates(N::Global(7, 0), 0).next().is_none());
    index.indexed = u64::MAX;
    assert!(index.candidates(N::Global(7, 0), 66).eq([1, 3, 64, 65]));
}

impl Rule {
    fn none(x: Local) -> Rule { Rule { vars: vec![], conditions: vec![], ty: x, left: x, right: x, proof: x, loose: vec![], finds: false } }
    pub(super) fn is_conditional(&self) -> bool { self.finds || !self.conditions.is_empty() }
}

impl Ground<'_, '_, '_> {
    /// Keep a fact as a rule if it has variables: arguments that it still
    /// takes, or holes that nothing filled.
    pub(super) fn general(&mut self, f: Fact, back: bool) -> Result<bool> {
        let rule = self.rule_from(f, back)?;
        let Some(rule) = rule else { return Ok(false) };
        // Without variables it is an equation or an implication.
        if rule.vars.is_empty() { return Ok(false) }
        // `0 + x == x` computes, so it says nothing.
        if rule.left == rule.right { return Ok(true) }
        self.rules.push(rule);
        // `f(x) == f(g(x))` only comes to an end from right to left.
        if self.repeats(self.rules.len() - 1)? && let Some(turned) = self.rule_from(f, !back)? {
            let repeats = self.rules.pop();
            self.rules.push(turned);
            if self.repeats(self.rules.len() - 1)? { self.rules.pop(); self.rules.extend(repeats); }
        }
        Ok(true)
    }

    /// Whether a rule fits a part of what it gives.
    fn repeats(&mut self, i: usize) -> Result<bool> {
        let right = self.rules[i].right;
        if self.rules[i].vars.contains(&right) { return Ok(false) }
        let (mut todo, mut seen) = (vec![right], self.walks.start());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) || self.rules[i].vars.contains(&x) { continue }
            self.el.a.tick(0)?;
            let mut fit = HashMap::default();
            if self.fits_left(i, x, &mut fit)? { return Ok(true) }
            todo.extend(self.el.a.get(x).children());
        }
        Ok(false)
    }

    /// Keep a claim with variables, such as `Member::head(_)`, to use it for a
    /// goal that it fits.
    pub(super) fn offer(&mut self, f: Fact) -> Result<()> {
        let loose = self.loose_in(f.prop)?;
        self.loose = !loose.is_empty();
        let offer = self.offer_from(f, loose);
        self.loose = false;
        self.offers.extend(offer?);
        Ok(())
    }

    /// Keep `P(x) ↔ Q(x)` with variables as a rule for claims: where a fact or the goal says
    /// `P`, it says `Q`.
    pub(super) fn both_ways(&mut self, f: Fact, back: bool) -> Result<bool> {
        let loose = self.loose_in(f.prop)?;
        self.loose = !loose.is_empty();
        let rule = self.sides_from(f, back, loose);
        self.loose = false;
        let Some(rule) = rule? else { return Ok(false) };
        self.sides.push((rule, back));
        Ok(true)
    }

    fn sides_from(&mut self, f: Fact, back: bool, loose: Vec<u16>) -> Result<Option<Rule>> {
        let (mut vars, mut conditions, mut memo) = (vec![], vec![], HashMap::default());
        let (mut prop, mut proof) = (self.unfilled(f.prop, &mut vars, &mut memo)?, self.unfilled(f.proof, &mut vars, &mut memo)?);
        loop {
            if let N::Pi(a, b) = self.el.a.get(prop) {
                let x = self.variable(a)?;
                if self.is_condition(a, b)? { conditions.push((x, self.value(a)?)) } else { vars.push(x) }
                prop = self.el.a.sub(b, x)?;
                proof = self.el.a.put(N::App(proof, x))?;
                continue
            }
            let shape = self.exposed(prop)?;
            if shape == prop { break }
            prop = shape;
        }
        let prop = self.value(prop)?;
        let Some((left, right, ..)) = self.directions(prop, proof)? else { return Ok(None) };
        let (left, right) = if back { (right, left) } else { (left, right) };
        let (left, right) = (self.value(left)?, self.value(right)?);
        if vars.is_empty() || left == right || vars.contains(&left) { return Ok(None) }
        for &x in &vars { if !self.mentions(left, x)? { return Ok(None) } }
        Ok(Some(Rule { vars, conditions, ty: prop, left, right, proof, loose, finds: false }))
    }

    /// `P` and `Q`, and the proofs of `P → Q` and `Q → P`, from one of `P ↔ Q`.
    fn directions(&mut self, prop: Local, proof: Local) -> Result<Option<(Local, Local, Local, Local)>> {
        let Some(parts) = self.parts_of(prop, proof)? else { return Ok(None) };
        let &[there, back] = &parts[..] else { return Ok(None) };
        let (N::Pi(p, q), N::Pi(r, s)) = (self.el.a.get(there.prop), self.el.a.get(back.prop)) else { return Ok(None) };
        Ok(if p == s && q == r && self.el.a.is_closed(q) && self.el.a.is_closed(s) { Some((p, q, there.proof, back.proof)) } else { None })
    }

    /// What a rule says instead of this claim, with the proofs of one from the other.
    pub(super) fn side_of(&mut self, s: &State, claim: Local) -> Result<Option<(Local, Local, Local)>> {
        if let Some(found) = self.side_for(s, claim)? { return Ok(Some(found)) }
        // An equation can stand the other way round.
        let N::Id(ty, x, y) = self.el.a.get(claim) else { return Ok(None) };
        let turned = self.equal(ty, y, x)?;
        let Some((other, there, back)) = self.side_for(s, turned)? else { return Ok(None) };
        let h = self.variable(claim)?;
        let same = self.turned(ty, x, h)?;
        let there = self.el.a.put(N::App(there, same))?;
        let there = self.lambda(claim, h, there)?;
        let h = self.variable(other)?;
        let same = self.el.a.put(N::App(back, h))?;
        let same = self.turned(ty, y, same)?;
        let back = self.lambda(other, h, same)?;
        Ok(Some((other, there, back)))
    }

    fn side_for(&mut self, s: &State, claim: Local) -> Result<Option<(Local, Local, Local)>> {
        for i in 0..self.sides.len() {
            // Rules are looked up by place, so it takes a turn as the last one.
            let turned = self.sides[i].1;
            let side = std::mem::replace(&mut self.sides[i].0, Rule::none(claim));
            self.rules.push(side);
            let k = self.rules.len() - 1;
            let found = self.side_by(k, s, claim);
            self.sides[i].0 = self.rules.pop().unwrap();
            let Some(e) = found? else { continue };
            let Some((_, _, there, back)) = self.directions(e.ty, e.proof)? else { continue };
            self.steps += 1;
            if self.steps > STEPS { return Err(err("ground: the rules rewrite without end")) }
            return Ok(Some(if turned { (e.right, back, there) } else { (e.right, there, back) }))
        }
        Ok(None)
    }

    fn side_by(&mut self, k: usize, s: &State, claim: Local) -> Result<Option<Equation>> {
        let mut fit = HashMap::default();
        let right = self.rules[k].right;
        let Some(levels) = self.fits_rule(k, claim, &mut fit)? else { return Ok(None) };
        self.instantiated(k, s, &mut fit, &levels, right)
    }

    /// Whether `a` is what a rule assumes, in `a → b`. What `b` mentions is a value
    /// to find, also if its type is a variable and so could be a claim.
    fn is_condition(&mut self, a: Local, b: Local) -> Result<bool> { Ok(self.el.a.is_closed(b) && self.claims(a)?) }

    /// Whether a variable stands for a proof in bars.
    fn is_barred(&mut self, x: Local) -> Result<bool> {
        let N::Meta(m) = self.el.a.get(x) else { return Ok(false) };
        let ty = self.value(self.el.a.meta_type(m))?;
        Ok(matches!(self.el.a.get(ty), N::Squash(_)))
    }

    fn offer_from(&mut self, f: Fact, loose: Vec<u16>) -> Result<Option<Rule>> {
        let (mut vars, mut conditions, mut memo) = (vec![], vec![], HashMap::default());
        let (mut prop, mut proof) = (self.unfilled(f.prop, &mut vars, &mut memo)?, self.unfilled(f.proof, &mut vars, &mut memo)?);
        while let N::Pi(a, b) = self.el.a.get(prop) {
            let x = self.variable(a)?;
            if self.is_condition(a, b)? { conditions.push((x, self.value(a)?)) } else { vars.push(x) }
            prop = self.el.a.sub(b, x)?;
            proof = self.el.a.put(N::App(proof, x))?;
        }
        if vars.is_empty() || !self.claims(prop)? { return Ok(None) }
        let left = self.value(prop)?;
        if matches!(self.el.a.head_of(left), N::Meta(_)) { return Ok(None) }
        for &x in &vars { if !self.mentions(left, x)? { return Ok(None) } }
        Ok(Some(Rule { vars, conditions, ty: left, left, right: left, proof, loose, finds: false }))
    }

    /// A given claim that says what the goal does, for some values.
    pub(super) fn offered(&mut self, s: &State, goal: Local) -> Result<Option<Local>> {
        for i in 0..self.offers.len() {
            // Rules are looked up by place, so it takes a turn as the last one.
            let offer = std::mem::replace(&mut self.offers[i], Rule::none(goal));
            self.rules.push(offer);
            let k = self.rules.len() - 1;
            let found = self.offered_by(k, s, goal);
            self.offers[i] = self.rules.pop().unwrap();
            if let Some(proof) = found? { return Ok(Some(proof)) }
        }
        Ok(None)
    }

    fn offered_by(&mut self, k: usize, s: &State, goal: Local) -> Result<Option<Local>> {
        let mut fit = HashMap::default();
        let left = self.rules[k].left;
        let Some(levels) = self.fits_rule(k, goal, &mut fit)? else { return Ok(None) };
        Ok(self.instantiated(k, s, &mut fit, &levels, left)?.map(|e| e.proof))
    }

    fn rule_from(&mut self, f: Fact, back: bool) -> Result<Option<Rule>> {
        let loose = self.loose_in(f.prop)?;
        self.loose = !loose.is_empty();
        let rule = self.equation_from(f, back, loose);
        self.loose = false;
        rule
    }

    /// The universes in `x` that nothing settled.
    fn loose_in(&mut self, x: Local) -> Result<Vec<u16>> {
        let mut out = vec![];
        if self.loose_levels.is_empty() { return Ok(out) }
        let (mut todo, mut seen) = (vec![x], self.walks.start());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            let node = self.el.a.get(x);
            let ls = match node {
                N::Global(_, ls) | N::Rec(_, ls) => self.el.a.levels.args(ls).to_vec(),
                N::Sort(l) | N::Unit(l) | N::Triv(l) | N::Empty(l) => vec![l],
                _ => vec![],
            };
            for l in ls { for p in self.el.a.levels.open_in(l)? { if !out.contains(&p) { out.push(p) } } }
            todo.extend(node.children());
        }
        Ok(out)
    }

    fn equation_from(&mut self, f: Fact, back: bool, loose: Vec<u16>) -> Result<Option<Rule>> {
        let (mut vars, mut conditions) = (vec![], vec![]);
        let mut memo = HashMap::default();
        let (mut prop, mut proof) = (self.unfilled(f.prop, &mut vars, &mut memo)?, self.unfilled(f.proof, &mut vars, &mut memo)?);
        loop {
            match self.el.a.get(prop) {
                N::Pi(a, b) => {
                    let x = self.variable(a)?;
                    if self.is_condition(a, b)? { conditions.push((x, self.value(a)?)) } else { vars.push(x) }
                    prop = self.el.a.sub(b, x)?;
                    proof = self.el.a.put(N::App(proof, x))?;
                }
                N::Id(ty, left, right) => {
                    let (ty, left) = (self.value(ty)?, self.value(if back { right } else { left })?);
                    let right = if back {
                        let start = self.el.a.get(prop);
                        let N::Id(_, start, _) = start else { unreachable!() };
                        proof = self.turned(ty, start, proof)?;
                        start
                    } else { right };
                    let right = self.value(right)?;
                    // What the left side doesn't say has to be found, and that goes for a proof in bars, as
                    // the one in `xs.get(i) = Some(at(xs, i, h))`: any will do.
                    let mut finds = false;
                    for &x in &vars {
                        if self.mentions(left, x)? { continue }
                        let barred = self.is_barred(x)?;
                        if !barred && self.mentions(right, x)? { return Ok(None) }
                        finds |= barred;
                    }
                    return Ok(Some(Rule { vars, conditions, ty, left, right, proof, loose, finds }));
                }
                _ => {
                    let shape = self.exposed(prop)?;
                    if shape == prop { return Ok(None) }
                    prop = shape;
                }
            }
        }
    }

    /// Leave the functions that rules look for as they are.
    pub(super) fn keep_rules(&mut self) -> Result<()> {
        // refresh_rules may change an operand, but preserves the head.
        for (i, r) in self.rules.iter().take(64).enumerate() {
            let head = self.el.a.head_of(r.left);
            let Some(key) = rigid(head) else { continue };
            if matches!(head, N::Meta(_)) && r.vars.iter().any(|&v| self.el.a.get(v) == head) { continue }
            *self.by_head.heads.entry(key).or_default() |= 1 << i;
            self.by_head.indexed |= 1 << i;
        }
        // Of a claim, only what it is about stays.
        for i in 0..self.sides.len() {
            let left = self.sides[i].0.left;
            let call = if let N::Id(_, x, _) = self.el.a.get(left) { x } else { left };
            if let N::Global(id, _) = self.el.a.head_of(call) && self.el.module.built_by(id).is_none() && !self.known.contains_key(&id) { self.kept.insert(id); }
        }
        let mut todo: Vec<Local> = self.rules.iter().map(|r| r.left).collect();
        let mut seen = self.walks.start();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            todo.extend(self.el.a.get(x).children());
            if let (N::Global(id, _), args) = self.el.a.head_args(x) && !args.is_empty()
                && self.el.module.built_by(id).is_none() && !self.known.contains_key(&id)
            { self.kept.insert(id); }
        }
        // What was worked out before can have looked inside.
        self.values.clear();
        self.blocked.clear();
        self.forget_masks();
        Ok(())
    }

    /// `x` with a variable for each hole, which can depend on the context.
    fn unfilled(&mut self, x: Local, vars: &mut Vec<Local>, memo: &mut HashMap<Local, Local>) -> Result<Local> {
        if !self.is_open(x)? { return Ok(x) }
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.el.a.tick(0)?;
        let (h, args) = self.el.a.head_args(x);
        let y = match h {
            // What a hole gives for more arguments isn't another hole.
            N::Meta(m) if args.len() > self.el.a.hole_scope(m) && let N::App(f, a) = self.el.a.get(x) => {
                let f = self.unfilled(f, vars, memo)?;
                let a = self.unfilled(a, vars, memo)?;
                self.el.a.put(N::App(f, a))?
            }
            h @ N::Meta(_) if { let h = self.el.a.put(h)?; !self.context.contains(&h) && !self.variables.contains(&h) } => {
                let h = self.el.a.put(h)?;
                if !self.holes.contains(&h) { self.holes.push(h) }
                let ty = self.type_of(x)?.ok_or_else(|| err("ground: a hole of unknown type"))?;
                let ty = self.unfilled(ty, vars, memo)?;
                let y = self.variable(ty)?;
                vars.push(y);
                y
            }
            _ => { let node = self.el.a.get(x).map(|y, _| self.unfilled(y, vars, memo))?; self.el.a.put(node)? }
        };
        memo.insert(x, y);
        Ok(y)
    }

    /// The equation that some rule gives for `x`, a term in normal form.
    pub(super) fn rule_at(&mut self, s: &State, x: Local) -> Result<Option<Equation>> {
        for i in self.by_head.candidates(self.el.a.head_of(x), self.rules.len()) {
            let mut fit = HashMap::default();
            let right = self.rules[i].right;
            let Some(levels) = self.fits_rule(i, x, &mut fit)? else { continue };
            // A condition can come back to this rule.
            if self.trying.contains(&(i, x)) { continue }
            self.trying.push((i, x));
            let e = self.instantiated(i, s, &mut fit, &levels, right);
            self.trying.pop();
            let Some(e) = e? else { continue };
            if e.right == x { continue }
            self.steps += 1;
            if self.steps > STEPS { return Err(err("ground: the rules rewrite without end")) }
            self.unused.retain(|&k| k != i);
            return Ok(Some(Equation { left: x, ..e }));
        }
        Ok(None)
    }

    fn instantiated(&mut self, i: usize, s: &State, fit: &mut HashMap<Local, Local>, levels: &HashMap<u16, u32>, right: Local) -> Result<Option<Equation>> {
        for k in 0..self.rules[i].conditions.len() {
            let (x, claim) = self.rules[i].conditions[k];
            let mut claim = self.filled(claim, fit)?;
            if !levels.is_empty() { claim = self.with_levels(claim, levels, &mut HashMap::default())?; }
            let Some(proof) = self.evident(s, claim)? else { return Ok(None) };
            fit.insert(x, proof);
        }
        // What only a proof in bars mentions, such as another proof.
        for k in 0..self.rules[i].vars.len() {
            let x = self.rules[i].vars[k];
            if fit.contains_key(&x) { continue }
            let N::Meta(m) = self.el.a.get(x) else { continue };
            let mut claim = self.filled(self.el.a.meta_type(m), fit)?;
            if !levels.is_empty() { claim = self.with_levels(claim, levels, &mut HashMap::default())?; }
            let is_claim = self.claims(claim)?;
            let claim = self.value(claim)?;
            // `f.kept(i)` can be a claim or a type of data. Something of this type in scope will do.
            let barred = if let N::Squash(inner) = self.el.a.get(claim) { Some(inner) } else { None };
            let mut found = if is_claim { self.evident(s, claim)? } else { self.in_context(claim)? };
            if found.is_none() && let Some(inner) = barred && let Some(proof) = self.evident(s, inner)? {
                found = Some(self.el.a.put(N::MkSquash(inner, proof))?);
            }
            match found {
                Some(proof) => { fit.insert(x, proof); }
                None if is_claim || barred.is_some() || self.mentions(self.rules[i].proof, x)? => return Ok(None),
                None => {}
            }
        }
        let right = self.filled(right, fit)?;
        let (ty, proof) = (self.filled(self.rules[i].ty, fit)?, self.filled(self.rules[i].proof, fit)?);
        let (right, ty, proof) = if !levels.is_empty() {
            let mut memo = HashMap::default();
            (self.with_levels(right, levels, &mut memo)?, self.with_levels(ty, levels, &mut memo)?, self.with_levels(proof, levels, &mut memo)?)
        } else { (right, ty, proof) };
        let right = self.value(right)?;
        Ok(Some(Equation { ty: self.value(ty)?, left: right, right, proof }))
    }

    fn in_context(&mut self, ty: Local) -> Result<Option<Local>> {
        for x in self.context.clone().into_iter().rev() {
            let N::Meta(m) = self.el.a.get(x) else { continue };
            if self.value(self.el.a.meta_type(m))? == ty { return Ok(Some(x)) }
        }
        Ok(None)
    }

    /// Whether the left side of a rule is `x` for some values of its
    /// variables, and then what its open universes are.
    fn fits_rule(&mut self, i: usize, x: Local, fit: &mut HashMap<Local, Local>) -> Result<Option<HashMap<u16, u32>>> {
        self.unequal.clear();
        let left = self.rules[i].left;
        if x != left && !self.fits_left(i, x, fit)? { return Ok(None) }
        let mut levels = HashMap::default();
        if self.rules[i].loose.is_empty() { return Ok(if self.unequal.is_empty() { Some(levels) } else { None }) }
        for p in self.rules[i].loose.clone() {
            let l = self.el.a.levels.fresh(None)?;
            self.loose_levels.push(l);
            levels.insert(p, l);
        }
        for (pattern, l) in std::mem::take(&mut self.unequal) {
            let pattern = self.el.a.levels.replaced(pattern, &levels)?;
            if self.el.a.levels.unify(pattern, l).is_err() { return Ok(None) }
        }
        Ok(Some(levels))
    }

    /// Rewrite the rules with what is known, as the terms that they are for are.
    pub(super) fn refresh_rules(&mut self, s: &State) -> Result<bool> {
        if s.equations.is_empty() { return Ok(false) }
        let mut changed = false;
        // Rules don't rewrite each other.
        let mut rules = std::mem::take(&mut self.rules);
        for r in &mut rules {
            if self.redex(s, r.left)?.is_none() && self.unlocked(s, r.left, &HashSet::default())?.is_none() { continue }
            let head = self.el.a.head_of(r.left);
            let same = self.equal(r.ty, r.left, r.right)?;
            let (prop, proof) = self.settled(s, same, r.proof)?;
            let N::Id(ty, left, right) = self.el.a.get(prop) else { continue };
            // It has to keep its variables and what it is about.
            if self.el.a.head_of(left) != head { continue }
            let mut keeps = true;
            for &x in &r.vars { keeps &= !self.mentions(r.left, x)? || self.mentions(left, x)?; }
            if keeps && left != r.left { (r.ty, r.left, r.right, r.proof) = (ty, left, right, proof); changed = true; }
        }
        self.rules = rules;
        Ok(changed)
    }

    /// Whether a rule fits `x` once its conditions are known.
    pub(super) fn may_fit(&mut self, x: Local) -> Result<bool> {
        for i in self.by_head.candidates(self.el.a.head_of(x), self.rules.len()) {
            let fits = self.rules[i].is_conditional() && self.fits_left(i, x, &mut HashMap::default())?;
            self.unequal.clear();
            if fits { return Ok(true) }
        }
        Ok(false)
    }

    /// `x` with a rule's open universes replaced.
    fn with_levels(&mut self, x: Local, levels: &HashMap<u16, u32>, memo: &mut HashMap<Local, Local>) -> Result<Local> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.el.a.tick(0)?;
        let one = |g: &mut Self, l| { let l = g.el.a.levels.replaced(l, levels)?; g.one_level(l) };
        let node = match self.el.a.get(x) {
            node @ (N::Global(_, ls) | N::Rec(_, ls)) if ls != 0 => {
                let ls = self.el.a.levels.args(ls).to_vec();
                let ls = ls.into_iter().map(|l| one(self, l)).collect::<Result<Vec<_>>>()?;
                let ls = self.el.a.levels.list(ls)?;
                let ls = self.levels(ls)?;
                match node { N::Global(id, _) => N::Global(id, ls), N::Rec(id, _) => N::Rec(id, ls), _ => unreachable!() }
            }
            N::Sort(l) => N::Sort(one(self, l)?),
            N::Unit(l) => N::Unit(one(self, l)?),
            N::Triv(l) => N::Triv(one(self, l)?),
            N::Empty(l) => N::Empty(one(self, l)?),
            node => node.map(|y, _| self.with_levels(y, levels, memo))?,
        };
        let y = self.el.a.put(node)?;
        memo.insert(x, y);
        Ok(y)
    }

    fn fits_left(&mut self, i: usize, x: Local, fit: &mut HashMap<Local, Local>) -> Result<bool> {
        let vars = std::mem::take(&mut self.rules[i].vars);
        let fits = self.fits(&vars, self.rules[i].left, x, fit);
        self.rules[i].vars = vars;
        fits
    }

    /// Whether `pattern` is `x` for some values of these variables.
    pub(super) fn fits(&mut self, vars: &[Local], pattern: Local, x: Local, fit: &mut HashMap<Local, Local>) -> Result<bool> {
        self.el.a.tick(0)?;
        if vars.contains(&pattern) {
            if !self.el.a.is_closed(x) { return Ok(false) }
            return Ok(*fit.entry(pattern).or_insert(x) == x);
        }
        if pattern == x { return Ok(true) }
        let (p, t) = (self.el.a.get(pattern), self.el.a.get(x));
        // `Succ(n)` is also how a numeral starts.
        if let (N::Succ(p), N::Lit(k)) = (p, t) && k > 0 {
            let less = self.el.a.put(N::Lit(k - 1))?;
            return self.fits(vars, p, less, fit);
        }
        match (p, t) {
            (N::Global(i, a), N::Global(j, b)) | (N::Rec(i, a), N::Rec(j, b)) if i == j => {
                let (a, b) = (self.el.a.levels.args(a).to_vec(), self.el.a.levels.args(b).to_vec());
                for (a, b) in a.into_iter().zip(b) { if a != b { self.unequal.push((a, b)) } }
                return Ok(true);
            }
            (N::Sort(a), N::Sort(b)) | (N::Unit(a), N::Unit(b)) | (N::Triv(a), N::Triv(b)) | (N::Empty(a), N::Empty(b)) => { self.unequal.push((a, b)); return Ok(true) }
            _ => {}
        }
        if std::mem::discriminant(&p) != std::mem::discriminant(&t) { return Ok(false) }
        if p.children().len() == 0 { return Ok(false) }
        // Any proof fits. If it is a variable, the rule can use this one.
        if let (N::App(f, proof), N::App(g, arg)) = (p, t) && self.el.a.call_takes_bars(self.el.module, f) {
            if vars.contains(&proof) && self.el.a.is_closed(arg) { fit.entry(proof).or_insert(arg); }
            return self.fits(vars, f, g, fit)
        }
        for (a, b) in p.children().zip(t.children()) { if !self.fits(vars, a, b, fit)? { return Ok(false) } }
        Ok(true)
    }

    pub(super) fn filled(&mut self, x: Local, fit: &HashMap<Local, Local>) -> Result<Local> {
        let mut memo = fit.clone();
        self.fill(x, &mut memo)
    }

    fn fill(&mut self, x: Local, memo: &mut HashMap<Local, Local>) -> Result<Local> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        if !self.is_open(x)? { return Ok(x) }
        self.el.a.tick(0)?;
        let old = self.el.a.get(x);
        let node = old.map(|y, _| self.fill(y, memo))?;
        let y = if node == old { x } else { self.el.a.put(node)? };
        memo.insert(x, y);
        Ok(y)
    }

    /// Rewrite the goal with the facts, from left to right, and let `body`
    /// prove what comes out. The rest of the goal keeps its form.
    pub(super) fn run_then(&mut self, goal: Local, facts: &[(Local, Local, bool)], body: Index) -> Result<Local> {
        let (goal, steps) = self.rewrite(goal, facts, true)?;
        let vars = self.context.clone();
        let rest = self.abstracted(goal, &vars)?;
        let mut proof = self.el.check(body, rest, self.d)?;
        for (motive, path) in steps.into_iter().rev() {
            let (motive, path) = (self.abstracted(motive, &vars)?, self.abstracted(path, &vars)?);
            proof = self.el.a.put(N::J(motive, proof, path))?;
        }
        Ok(proof)
    }

    /// What a claim says after rewriting it, with a proof.
    pub(super) fn run_at(&mut self, proof: Local, claim: Local, facts: &[(Local, Local, bool)]) -> Result<(Local, Local)> {
        let (claim, steps) = self.rewrite(claim, facts, false)?;
        let mut proof = self.enter(proof)?;
        for (motive, path) in steps {
            proof = self.el.a.put(N::J(motive, proof, path))?;
        }
        let vars = self.context.clone();
        Ok((self.abstracted(proof, &vars)?, self.abstracted(claim, &vars)?))
    }

    /// Rewrite with the given equations as long as one fits. Each step comes
    /// with the `J` motive and equality path for that step (backwards for `then`,
    /// forwards for `at`), respecting fixed subterms and proofs in bars.
    fn rewrite(&mut self, claim: Local, facts: &[(Local, Local, bool)], back: bool) -> Result<(Local, Vec<(Local, Local)>)> {
        let known: Vec<Fact> = self.enter_context()?.into();
        let known = State { facts: known, equations: vec![], index: HashMap::default(), queue: VecDeque::new(), goal: claim, depth: 0, said: vec![] };
        for &(proof, prop, rev) in facts {
            let f = self.enter_fact(prop, proof)?;
            let Some(rule) = self.rule_from(f, rev)? else {
                let shown = self.shown(f.prop)?;
                return Err(err(format!("ground: `{shown}` is not an equation to rewrite with")));
            };
            self.rules.push(rule);
        }
        self.keep_rules()?;
        let mut goal = self.enter(claim)?;
        let mut steps: Vec<(Local, Local)> = vec![];
        let mut held: Vec<(Local, Local)> = vec![];
        let mut evaluated = false;
        self.unused = (0..self.rules.len()).collect();
        loop {
            let Some((x, mut e)) = self.next_place(&known, goal)? else {
                // A rule can fit what the claim computes to.
                if evaluated || self.unused.is_empty() { break }
                evaluated = true;
                goal = self.value(goal)?;
                continue;
            };
            let left_val = e.left;
            e.left = x;
            // The right side can mention the left one, if only in the type
            // arguments of a projection. Placeholders keep it out of reach until
            // all steps are built.
            if self.occurs(e.right, x)? || self.occurs(e.right, left_val)? {
                let z = self.variable(e.ty)?;
                let eq_ty = self.equal(e.ty, x, z)?;
                let zp = self.variable(eq_ty)?;
                held.push((z, e.right));
                held.push((zp, e.proof));
                e.right = z;
                e.proof = zp;
            }
            let next = self.swapped_along(goal, e.left, e.right, e.ty, e.proof)?;
            if next == goal { break }
            let step = if back {
                (self.motive_back(&e, goal)?, self.turned(e.ty, e.left, e.proof)?)
            } else {
                (self.motive(e.ty, e.left, e.left, goal)?, e.proof)
            };
            steps.push(step);
            goal = next;
        }
        if steps.is_empty() {
            let shown = self.shown(goal)?;
            return Err(err(format!("ground: no rule fits a part of `{shown}`")));
        }
        for (z, right) in held.into_iter().rev() {
            let memo = HashMap::from_iter([(z, right)]);
            goal = self.filled(goal, &memo)?;
            for (motive, path) in &mut steps {
                *motive = self.filled(*motive, &memo)?;
                *path = self.filled(*path, &memo)?;
            }
        }
        Ok((goal, steps))
    }

    /// The outermost un-fixed part that a rule fits.
    fn next_place(&mut self, s: &State, goal: Local) -> Result<Option<(Local, Equation)>> {
        let (mut todo, mut seen, mut order) = (VecDeque::from([goal]), self.walks.start(), vec![]);
        while let Some(x) = todo.pop_front() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            todo.extend(self.telling(x)?);
            if self.el.a.is_closed(x) && !matches!(self.el.a.get(x), N::Lam(..) | N::Pi(..) | N::Sort(_) | N::Rec(..)) { order.push(x) }
        }
        for &x in &order {
            if !self.mentions(goal, x)? { continue }
            let v = self.value(x)?;
            let Some(e) = self.rule_at(s, v)? else { continue };
            return Ok(Some((x, e)));
        }
        Ok(None)
    }
}
