//! What `x` is in a goal `∃ x, P(x)`.
//!
//! The goal is opened with an unknown for `x` and for what other `∃` in it speak of. An equation
//! says what an unknown is, and the other parts of the goal are compared with the facts. What comes
//! out is only tried: a wrong guess gives no proof.
use super::*;

/// How many ways to fill in the unknowns are looked at, and how many of them are tried.
const WAYS: usize = 64;
const TRIED: usize = 8;
/// How many `∃` and `∧` are opened inside of each other.
const DEEP: usize = 24;

/// `∃ x: A, P(x)`, with its constructor and that one's parameters.
pub(super) struct Existence { ctor: u32, params: Vec<Local>, pub(super) value: Local }

/// A part of a goal. It is `sure` if it has to hold, and not only one side of an `∨`.
#[derive(Clone, Copy)]
struct Part { claim: Local, sure: bool }

/// Parts of a goal with the unknowns that are left in them, and what is known of the others.
#[derive(Clone)]
struct Opened {
    /// The unknown for each `∃` that has to hold, and how many there are up to the end of what it says.
    order: Vec<(Local, usize)>,
    parts: Vec<Part>,
    unknown: Vec<Local>,
    fit: HashMap<Local, Local>,
}

/// What one `∃` speaks of, if it is known, and the place after all that are inside of it.
#[derive(PartialEq)]
pub(super) struct Witness { ty: Local, value: Option<Local>, end: usize }
pub(super) type Witnesses = Vec<Witness>;

/// The ways to fill in the unknowns, each with how many parts of the goal no fact speaks for.
struct Ways {
    known: Vec<Local>,
    /// Parts that fit nothing which is known.
    without: Vec<Local>,
    left: usize,
    found: Vec<(usize, Witnesses)>,
}

impl Ground<'_, '_, '_> {
    /// A type with one constructor for a value and a claim about it.
    pub(super) fn existence(&mut self, ty: Local) -> Result<Option<Existence>> {
        let Some(shape) = self.inductive(ty) else { return Ok(None) };
        if shape.family == u32::MAX || shape.constructors != 1 { return Ok(None) }
        let f = &self.el.module.families[&shape.family];
        let (ctor, (count, children), class) = (f.nth(0), f.contents(0), f.class);
        if class || count != 2 || !children.is_empty() { return Ok(None) }
        let t = self.constructor_type(ctor, ty, &shape.params)?;
        let N::Pi(value, rest) = self.el.a.get(t) else { return Ok(None) };
        let N::Pi(claim, _) = self.el.a.get(rest) else { return Ok(None) };
        // `P ∧ Q` is two claims, and the second one doesn't speak of the first.
        if self.el.a.is_closed(claim) || self.claims(value)? && !self.may_be_data(value) { return Ok(None) }
        let x = self.place(value)?;
        let claim = self.claim_of(ty, &Existence { ctor, params: shape.params.clone(), value }, x)?;
        Ok(if self.claims(claim)? { Some(Existence { ctor, params: shape.params, value }) } else { None })
    }

    /// `P(x)`.
    pub(super) fn claim_of(&mut self, ty: Local, e: &Existence, x: Local) -> Result<Local> {
        let t = self.constructor_type(e.ctor, ty, &e.params)?;
        let N::Pi(_, rest) = self.el.a.get(t) else { return Err(err("ground: field type")) };
        let rest = self.el.a.sub(rest, x)?;
        let N::Pi(claim, _) = self.el.a.get(rest) else { return Err(err("ground: field type")) };
        Ok(claim)
    }

    pub(super) fn exists_by(&mut self, ty: Local, e: &Existence, x: Local, proof: Local) -> Result<Local> {
        let c = self.constructor(e.ctor, ty)?;
        let c = self.el.a.apply(c, &e.params)?;
        self.el.a.apply(c, &[x, proof])
    }

    /// `P(h.witness)`, for a proof `h` of `∃ x, P(x)`.
    pub(super) fn about_witness(&mut self, ty: Local, e: &Existence, proof: Local) -> Result<Option<Fact>> {
        let family = self.el.module.built_by(e.ctor).unwrap();
        if !self.el.module.families[&family].eta { return Ok(None) }
        let N::Global(_, levels) = self.el.a.head_of(ty) else { return Ok(None) };
        let mut fields = vec![];
        for i in 0..2 {
            let g = self.el.a.put(N::Global(family + 2 + i, levels))?;
            let g = self.el.a.apply(g, &e.params)?;
            fields.push(self.el.a.put(N::App(g, proof))?);
        }
        Ok(Some(Fact { prop: self.claim_of(ty, e, fields[0])?, proof: fields[1] }))
    }

    /// The witnesses that an `∃` may have, and those of each other `∃` in it. The most likely come first.
    pub(super) fn witnesses(&mut self, s: &State, goal: Local) -> Result<Vec<Witnesses>> {
        let mut o = Opened { order: vec![], parts: vec![], unknown: vec![], fit: HashMap::default() };
        self.open_goal(s, goal, &mut o, true, 0)?;
        for part in std::mem::take(&mut o.parts) { self.as_facts(s, part, &mut o.parts)?; }
        let mut known: Vec<Local> = s.facts.iter().rev().map(|f| f.prop).collect();
        for e in s.equations.iter().rev() { known.push(self.equal(e.ty, e.left, e.right)?); }
        let mut w = Ways { known, without: vec![], left: WAYS, found: vec![] };
        self.fill_in(s, o, &mut w)?;
        w.found.sort_by_key(|&(open, _)| open);
        Ok(w.found.into_iter().take(TRIED).map(|(_, all)| all).collect())
    }

    /// A proof of a goal with these witnesses, in the order that `open_goal` comes to them.
    pub(super) fn by_witnesses(&mut self, s: &State, goal: Local, all: &Witnesses, at: &mut usize, way: Way) -> Result<Option<Local>> {
        let goal = self.value(goal)?;
        if !self.sides.is_empty() && let Some((other, _, back)) = self.side_of(s, goal)? {
            let Some(proof) = self.by_witnesses(s, other, all, at, way)? else { return Ok(None) };
            return self.el.a.put(N::App(back, proof)).map(Some)
        }
        let goal = self.exposed(goal)?;
        let goal = self.value(goal)?;
        if let Some(e) = self.existence(goal)? {
            let Some(w) = all.get(*at) else { return self.leaf(s, goal, way) };
            // With a witness put in, a goal can compute to something else than before.
            let Some(x) = w.value.filter(|_| w.ty == e.value) else { *at = w.end; return self.leaf(s, goal, way) };
            *at += 1;
            let claim = self.claim_of(goal, &e, x)?;
            let Some(proof) = self.by_witnesses(s, claim, all, at, way)? else { return Ok(None) };
            return self.exists_by(goal, &e, x, proof).map(Some)
        }
        if let N::Sigma(a, b) = self.el.a.get(goal) {
            let Some(x) = self.by_witnesses(s, a, all, at, way)? else { return Ok(None) };
            let b = self.el.a.sub(b, x)?;
            let Some(y) = self.by_witnesses(s, b, all, at, way)? else { return Ok(None) };
            return self.el.a.put(N::Pair(goal, x, y)).map(Some)
        }
        let Some((ctor, params, fields)) = self.structure(goal)? else { return self.leaf(s, goal, way) };
        let mut made = vec![];
        let mut ty = self.constructor_type(ctor, goal, &params)?;
        for _ in 0..fields {
            let N::Pi(field, rest) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
            let Some(x) = self.by_witnesses(s, field, all, at, way)? else { return Ok(None) };
            made.push(x);
            ty = self.el.a.sub(rest, x)?;
        }
        let c = self.constructor(ctor, goal)?;
        let c = self.el.a.apply(c, &params)?;
        self.el.a.apply(c, &made).map(Some)
    }

    fn leaf(&mut self, s: &State, goal: Local, way: Way) -> Result<Option<Local>> {
        if let Some(proof) = self.part_proof(s, goal, way)? { return Ok(Some(proof)) }
        let N::Id(ty, x, y) = self.el.a.get(goal) else { return Ok(None) };
        if let Some(proof) = self.alike(s, ty, x, y)? { return Ok(Some(proof)) }
        // An implication among the facts can ask for the same `∃` again.
        if self.whole { return Ok(None) }
        // The two sides can be the same value, opened to different depths.
        self.whole = true;
        let before = self.stuck.take();
        let proof = self.solve(State { goal, ..s.clone() });
        (self.whole, self.stuck) = (false, before);
        proof
    }

    /// Take a goal apart into claims, with an unknown for each value.
    fn open_goal(&mut self, s: &State, claim: Local, o: &mut Opened, sure: bool, depth: usize) -> Result<()> {
        let claim = self.value(claim)?;
        if !self.sides.is_empty() && let Some((other, ..)) = self.side_of(s, claim)? { return self.open_goal(s, other, o, sure, depth + 1) }
        let claim = self.exposed(claim)?;
        let claim = self.value(claim)?;
        if depth < DEEP {
            if let Some(e) = self.existence(claim)? {
                let x = self.variable(e.value)?;
                o.unknown.push(x);
                let at = o.order.len();
                if sure { o.order.push((x, 0)); }
                let inner = self.claim_of(claim, &e, x)?;
                self.open_goal(s, inner, o, sure, depth + 1)?;
                if sure { o.order[at].1 = o.order.len(); }
                return Ok(())
            }
            if let N::Sigma(a, b) = self.el.a.get(claim) {
                self.open_goal(s, a, o, sure, depth + 1)?;
                let x = self.variable(a)?;
                let b = self.el.a.sub(b, x)?;
                return self.open_goal(s, b, o, sure, depth + 1)
            }
            if let Some((ctor, params, fields)) = self.structure(claim)? {
                let mut ty = self.constructor_type(ctor, claim, &params)?;
                for _ in 0..fields {
                    let N::Pi(field, rest) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
                    self.open_goal(s, field, o, sure, depth + 1)?;
                    let x = self.variable(field)?;
                    ty = self.el.a.sub(rest, x)?;
                }
                return Ok(())
            }
            let sides = self.alternatives(claim)?;
            if !sides.is_empty() {
                // The whole can be known without a side.
                o.parts.push(Part { claim, sure });
                for (_, _, side) in sides { self.open_goal(s, side, o, false, depth + 1)?; }
                return Ok(())
            }
        }
        o.parts.push(Part { claim, sure });
        Ok(())
    }

    /// A part in the form that a fact with this claim has. An equation between values of one
    /// constructor is one for each field.
    fn as_facts(&mut self, s: &State, part: Part, parts: &mut Vec<Part>) -> Result<()> {
        let proof = self.variable(part.claim)?;
        let claim = self.settled(s, part.claim, proof)?.0;
        if let N::Id(ty, x, y) = self.el.a.get(claim) && let learn::Compared::Parts(fields) = self.compare(ty, x, y)?
            && let Some(types) = fields.types.iter().copied().collect::<Option<Vec<_>>>()
        {
            for ((ty, x), y) in types.into_iter().zip(fields.left).zip(fields.right) {
                if x != y { let claim = self.equal(ty, x, y)?; self.as_facts(s, Part { claim, ..part }, parts)?; }
            }
            return Ok(())
        }
        // `u ++ v = u ++ ?w` if `v = ?w`.
        if let N::Id(_, x, y) = self.el.a.get(claim) {
            let ((f, left), (g, right)) = (self.el.a.head_args(x), self.el.a.head_args(y));
            let mut other = left.iter().zip(&right).filter(|(a, b)| a != b);
            if f == g && left.len() == right.len() && let Some((&a, &b)) = other.next() && other.next().is_none()
                && let Some(ty) = self.type_of(a)?
            {
                let claim = self.equal(ty, a, b)?;
                return self.as_facts(s, Part { claim, ..part }, parts)
            }
        }
        parts.push(Part { claim, ..part });
        Ok(())
    }

    fn is_about_numbers(&mut self, claim: Local) -> bool { self.is_order(claim) || self.is_number_claim(claim) }

    fn unknown_in(&mut self, x: Local, o: &Opened) -> Result<usize> {
        let mut n = 0;
        for &v in &o.unknown { n += usize::from(self.mentions(x, v)?); }
        Ok(n)
    }

    /// Say what an unknown is, in all parts. `is` can have others in it.
    fn tell(&mut self, s: &State, o: &mut Opened, v: Local, is: Local) -> Result<()> {
        o.unknown.retain(|&u| u != v);
        let one = HashMap::from_iter([(v, is)]);
        for x in o.fit.values_mut() { *x = self.filled(*x, &one)?; }
        o.fit.insert(v, is);
        for part in std::mem::take(&mut o.parts) {
            if !self.mentions(part.claim, v)? { o.parts.push(part); continue }
            let claim = self.filled(part.claim, &one)?;
            self.as_facts(s, Part { claim, ..part }, &mut o.parts)?;
        }
        Ok(())
    }

    /// Fill in the unknowns of a goal, in all ways that something known speaks for.
    fn fill_in(&mut self, s: &State, mut o: Opened, w: &mut Ways) -> Result<()> {
        self.el.a.tick(self.d)?;
        // An equation leaves no choice.
        'told: loop {
            for i in 0..o.parts.len() {
                let Part { claim, sure: true } = o.parts[i] else { continue };
                let N::Id(_, x, y) = self.el.a.get(claim) else { continue };
                for (v, is) in [(x, y), (y, x)] {
                    if o.unknown.contains(&v) && !self.mentions(is, v)? {
                        self.tell(s, &mut o, v, is)?;
                        continue 'told
                    }
                }
            }
            break
        }
        let mut next: Option<((bool, bool, usize), usize)> = None;
        for i in 0..o.parts.len() {
            if w.without.contains(&o.parts[i].claim) { continue }
            let n = self.unknown_in(o.parts[i].claim, &o)?;
            let rank = (!o.parts[i].sure, self.is_about_numbers(o.parts[i].claim), n);
            if n > 0 && next.is_none_or(|(least, _)| rank < least) { next = Some((rank, i)); }
        }
        let Some((_, i)) = next else {
            w.left = w.left.saturating_sub(1);
            let mut all = vec![];
            for &(v, end) in &o.order {
                let N::Meta(m) = self.el.a.get(v) else { unreachable!() };
                let ty = self.filled(self.el.a.meta_type(m), &o.fit)?;
                let value = match o.fit.get(&v) {
                    Some(&x) => if self.unknown_in(x, &o)? > 0 { None } else { Some(x) },
                    // Nothing says what it is, so any value may do.
                    None => s.facts.iter().find(|f| f.prop == ty).map(|f| f.proof),
                };
                all.push(Witness { ty, value, end });
            }
            if all.first().is_none_or(|w| w.value.is_none()) { return Ok(()) }
            let mut open = 0;
            for part in &o.parts { open += usize::from(!w.known.contains(&part.claim)); }
            match w.found.iter_mut().find(|f| f.1 == all) {
                Some(f) => f.0 = f.0.min(open),
                None => w.found.push((open, all)),
            }
            return Ok(())
        };
        let Part { claim, sure } = o.parts[i];
        let mut among: Vec<(Local, Local)> = vec![];
        // `u ++ v = t` for a known `t` says more than any fact.
        if let N::Id(_, x, y) = self.el.a.get(claim) { among.extend([(x, y), (y, x)]); }
        among.extend(w.known.iter().map(|&known| (claim, known)));
        // An equation that is known can stand the other way round.
        if let N::Id(..) = self.el.a.get(claim) {
            for &known in &w.known { if let N::Id(ty, a, b) = self.el.a.get(known) { let turned = self.equal(ty, b, a)?; among.push((claim, turned)); } }
        }
        let mut any = false;
        for (pattern, x) in among {
            if self.unknown_in(x, &o)? > 0 { continue }
            let mut fit = HashMap::default();
            self.unequal.clear();
            let fits = self.fits(&o.unknown, pattern, x, &mut fit)? && self.unequal.is_empty();
            self.unequal.clear();
            if !fits || fit.is_empty() { continue }
            any = true;
            let mut o = o.clone();
            for (v, is) in fit { self.tell(s, &mut o, v, is)?; }
            self.fill_in(s, o, w)?;
            if w.left == 0 { return Ok(()) }
        }
        // `3 <= x` can hold without a fact that says it.
        if any && sure && !self.is_about_numbers(claim) { return Ok(()) }
        if !any {
            for (v, value, fields) in self.values_for(claim, &o)? {
                let mut o = o.clone();
                o.unknown.extend(fields);
                self.tell(s, &mut o, v, value)?;
                self.fill_in(s, o, w)?;
                if w.left == 0 { return Ok(()) }
            }
        }
        w.without.push(claim);
        self.fill_in(s, o, w)?;
        w.without.pop();
        Ok(())
    }

    /// An unknown that a side of this equation waits for, with the values that it can have: `[]`, and
    /// `[?a, ..?u]` if the other side is of this form, such as in `?x ++ y = [c, ..t]`.
    fn values_for(&mut self, claim: Local, o: &Opened) -> Result<Vec<(Local, Local, Vec<Local>)>> {
        let N::Id(_, x, y) = self.el.a.get(claim) else { return Ok(vec![]) };
        for (side, other) in [(x, y), (y, x)] {
            let Some(&v) = self.blocked.get(&side).filter(|v| o.unknown.contains(v)) else { continue };
            let N::Meta(m) = self.el.a.get(v) else { continue };
            let ty = self.value(self.el.a.meta_type(m))?;
            let Some(shape) = self.inductive(ty) else { continue };
            if shape.family == u32::MAX { continue }
            let built = matches!(self.el.a.head_of(other), N::Global(id, _) if self.el.module.built_by(id).is_some());
            let mut values = vec![];
            for i in 0..shape.constructors {
                let nothing = self.el.a.put(N::Unit(0))?;
                let (value, mut fields, count) = self.fields(&shape, i, None, |_, _| Ok(nothing))?;
                fields.truncate(count);
                if count == 0 || built { values.push((v, value, fields.into_iter().map(|f| f.0).collect::<Vec<_>>())); }
            }
            values.sort_by_key(|v| v.2.len());
            return Ok(values)
        }
        Ok(vec![])
    }
}
