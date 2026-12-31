//! `linarith` for a type with an `OrderedRing` instance: `<`, `<=` or `≈`
//! follows from a sum of what is known. So does several of them joined by `∧`,
//! or a name for that such as `Bound(x, e)`.
//!
//! A known `l <= r` is read as the polynomial `r - l`, and a product such as
//! `x * y` counts as one unknown, so nothing here multiplies two facts. Whole
//! multiples of these polynomials and of the goal's opposite then add up to
//! something impossible. The proof adds up the facts themselves with theorems
//! of the library, and `ring` proves that the sum says what the goal says.
//!
//! A type with only an `Order` has no `+`. Then the facts are put one after the
//! other instead: `x < y` and `y <= z` give `x < z`.
use super::*;
use super::relation::Reader;
use crate::solve::Node as S;
use s::Mode;
use heather_k1::hash::HashMap;
use heather_k1_tactics::{Poly, contradiction};

const RING: &str = "std::algebra::ordered_ring";
const ORDER: &str = "std::order::core";
const FIELD: &str = "std::algebra::field";
const LAWS: &[(&str, &str)] = &[
    (ORDER, "Order::le_of_lt"), (ORDER, "Order::lt_of_lt_of_le"), (ORDER, "Order::lt_of_le_of_lt"),
    (ORDER, "Order::lt_of_lt_of_same"), (ORDER, "Order::lt_of_same_of_lt"),
    (ORDER, "Order::le_of_le_of_same"), (ORDER, "Order::le_of_same_of_le"),
    (RING, "OrderedRing::add_le"), (RING, "OrderedRing::add_lt_le"),
    (RING, "OrderedRing::le_of_sum"), (RING, "OrderedRing::lt_of_sum"),
    (RING, "OrderedRing::le_of_sums"), (RING, "OrderedRing::lt_of_sums"), (RING, "OrderedRing::false_of_sum"),
    (RING, "OrderedRing::le_times"), (RING, "OrderedRing::lt_times"),
    (FIELD, "OrderedField::apart_of_pos"), (FIELD, "OrderedField::apart_of_neg"),
    (FIELD, "OrderedField::apart_of_or"), (FIELD, "OrderedField::lt_of_apart_zero"),
];

/// A type with its order.
pub(super) struct Order {
    pub carrier: Local,
    /// The instances with their classes: an ordered ring, or a `Setoid` and an
    /// `Order` for a type without `+`.
    classes: Vec<(Local, Local)>,
    pub lt: Local, pub le: Local, pub same: Local,
    /// Which of these a relation is, for those seen so far.
    pub seen: HashMap<Local, Option<Relation>>,
}

impl Order {
    pub fn has_sums(&self) -> bool { self.classes.len() == 1 }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Relation { Lt, Le, Same }

/// `left < right` or `left <= right`.
#[derive(Clone)]
pub(super) struct Fact { pub left: Local, pub right: Local, pub strict: bool, pub proof: Local }

/// `x < y`, `x <= y`, or a contradiction.
#[derive(Clone, Copy)]
pub(super) enum Goal { Lt(Local, Local), Le(Local, Local), Never }

impl crate::Module {
    pub(crate) fn has_orders(&self) -> bool { self.library(ORDER, "Order::le_of_lt").is_some() }

    /// What `linarith` takes from the library, for a driver that loads on demand.
    pub fn order_names() -> impl Iterator<Item = String> { LAWS.iter().map(|(home, name)| format!("{home}::{name}")) }
}

impl Elab<'_, '_> {
    /// `None` when the goal is not about such a type.
    pub(super) fn ordered_linarith(&mut self, expected: Local, args: &[Node<Arg>], d: usize) -> Result<Option<E>> {
        if !self.module.has_orders() { return Ok(None) }
        let expected = self.a.beta(expected)?;
        // `linarith((8, h))` is about `Nat`, and has the weights written out.
        if self.a.unsolved(expected)? > 0 || args.iter().any(|a| matches!(self.ast[a.kind.value].kind, X::Tuple(_))) { return Ok(None) }
        let mut given = vec![];
        let known = self.known_facts()?;
        let mut order = self.goal_order(expected, 0)?;
        if order.is_none() && !self.is_never(expected)? { return Ok(None) }
        for arg in args {
            let (h, ty) = self.infer(arg.kind.value, d)?;
            self.resolve()?;
            let ty = self.a.zonk(ty)?;
            given.push((self.a.zonk(h)?, self.a.beta(ty)?, arg.span));
        }
        // For a contradiction, what is known says which type this is about.
        for ty in given.iter().map(|g| g.1).chain(known.iter().map(|k| k.1)) {
            if order.is_some() { break }
            if let Some((relation, ..)) = self.sides(ty)? { order = self.order_of(relation)?; }
        }
        let Some(mut o) = order else { return Ok(None) };
        let mut facts = vec![];
        for (h, ty, span) in given {
            let before = facts.len();
            self.facts_in(&mut o, h, ty, 0, &mut facts)?;
            if facts.len() == before {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(err(format!("linarith takes proofs of `<`, `<=` and `≈`, and this proves `{ty}`")).at(span))
            }
        }
        for (h, ty) in known { self.facts_in(&mut o, h, ty, 0, &mut facts)?; }
        let mut r = if o.has_sums() { self.reader(o.same)? } else { None };
        if r.is_none() && o.has_sums() { return Err(err("linarith needs a ring, and this order has none")) }
        let Some(proof) = self.prove_ordered(&mut o, &mut r, expected, &facts, d, 0)? else { return Ok(None) };
        self.kernel_term(proof).map(Some)
    }

    /// The order that a goal is about.
    pub(super) fn goal_order(&mut self, goal: Local, depth: usize) -> Result<Option<Order>> {
        self.a.tick(depth)?;
        let goal = self.a.beta(goal)?;
        if matches!(self.a.get(goal), S::Id(..)) { return Ok(None) }
        if let Some((relation, ..)) = self.sides(goal)?
            && let Some(o) = self.order_of(relation)? { return Ok(Some(o)) }
        if let Some((_, parts)) = self.both(goal) {
            for part in parts { if let Some(o) = self.goal_order(part, depth + 1)? { return Ok(Some(o)) } }
            return Ok(None)
        }
        if depth == 8 || !matches!(self.a.head_args(goal).0, S::Global(..)) { return Ok(None) }
        let inside = self.a.unfold(self.module, goal)?;
        if inside == goal { Ok(None) } else { self.goal_order(inside, depth + 1) }
    }

    /// The two parts of `A ∧ B`, and the function that joins their proofs.
    pub(super) fn both(&self, t: Local) -> Option<(S, [Local; 2])> {
        let (S::Global(id, levels), args) = self.a.head_args(t) else { return None };
        if self.module.library("std::core::logic", "And") != Some(id) { return None }
        let make = self.module.families.get(&id)?.constructor().ok()?;
        Some((S::Global(make, levels), args.try_into().ok()?))
    }

    fn prove_ordered(&mut self, o: &mut Order, r: &mut Option<Reader>, goal: Local, facts: &[Fact], d: usize, depth: usize) -> Result<Option<Local>> {
        self.a.tick(depth)?;
        let goal = self.a.beta(goal)?;
        if self.is_never(goal)? { return self.shown_by(o, r, Goal::Never, facts, d).map(Some) }
        if !matches!(self.a.get(goal), S::Id(..)) && let Some((relation, x, y)) = self.sides(goal)?
            && let Some(relation) = self.relation(o, relation)? {
            return Ok(Some(match relation {
                Relation::Lt => self.shown_by(o, r, Goal::Lt(x, y), facts, d)?,
                Relation::Le => self.shown_by(o, r, Goal::Le(x, y), facts, d)?,
                Relation::Same => {
                    let low = self.shown_by(o, r, Goal::Le(x, y), facts, d)?;
                    let high = self.shown_by(o, r, Goal::Le(y, x), facts, d)?;
                    let both = self.order_field(o, "le_antisymm")?.0;
                    self.a.apply(both, &[x, y, low, high])?
                }
            }))
        }
        if let Some((make, [left, right])) = self.both(goal) {
            let Some(first) = self.prove_ordered(o, r, left, facts, d, depth + 1)? else { return Ok(None) };
            let Some(second) = self.prove_ordered(o, r, right, facts, d, depth + 1)? else { return Ok(None) };
            let make = self.a.put(make)?;
            return self.a.apply(make, &[left, right, first, second]).map(Some)
        }
        if depth == 8 || !matches!(self.a.head_args(goal).0, S::Global(..)) { return Ok(None) }
        let inside = self.a.unfold(self.module, goal)?;
        if inside == goal { Ok(None) } else { self.prove_ordered(o, r, inside, facts, d, depth + 1) }
    }

    /// `Empty`, or a name for it such as `Void`.
    fn is_never(&mut self, t: Local) -> Result<bool> {
        let t = if matches!(self.a.get(t), S::Global(..)) { self.a.whnf(self.module, t, 0)? } else { t };
        Ok(matches!(self.a.get(t), S::Empty(_)))
    }

    /// Everything in scope, with its type.
    fn known_facts(&mut self) -> Result<Vec<(Local, Local)>> {
        Ok(self.aged_facts()?.into_iter().map(|(x, ty, _)| (x, ty)).collect())
    }

    /// The same, with a number that is greater for what came later.
    pub(super) fn aged_facts(&mut self) -> Result<Vec<(Local, Local, u64)>> {
        let mut found = vec![];
        for id in 0..self.lets.len() {
            let (_, depth, x, ty) = self.lets[id];
            if self.shown(id) { found.push((x, ty, self.ctx.len() - depth, ((depth as u64) << 32) + id as u64 + 1)); }
        }
        for i in 0..self.ctx.len() {
            // Its type speaks about what comes before it.
            let x = self.a.put(S::Var((self.ctx.len() - i - 1) as u32))?;
            let ty = self.a.shift(self.ctx[i].1, (self.ctx.len() - i) as u32)?;
            found.push((x, ty, 0, (i as u64 + 1) << 32));
        }
        let mut out = vec![];
        for (x, ty, by, age) in found {
            if self.a.unsolved(x)? + self.a.unsolved(ty)? > 0 { continue }
            let ty = self.a.zonk(ty)?;
            let (x, ty) = (self.a.zonk(x)?, self.a.beta(ty)?);
            out.push((self.a.shift(x, by as u32)?, self.a.shift(ty, by as u32)?, age));
        }
        Ok(out)
    }

    /// The ordered ring of a carrier, if one is in scope or has an instance.
    pub(super) fn ordered_ring_of(&mut self, carrier: Local) -> Result<Option<Order>> {
        let law = (RING, "OrderedRing::le_of_sum");
        if self.module.library(law.0, law.1).is_none() { return Ok(None) }
        let mark = self.a.mark();
        let (_, ty) = self.law_at(law, carrier)?;
        let S::Pi(class, _) = self.a.get(ty) else { return Err(err("order arity")) };
        let found = match self.algebra_instance(class) {
            Ok(found) => found,
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => { self.a.rollback(mark); return Ok(None) }
        };
        let classes = vec![(found, self.a.zonk(class)?)];
        let mut o = Order { carrier, classes, lt: carrier, le: carrier, same: carrier, seen: HashMap::default() };
        (o.lt, o.le, o.same) = (self.order_field(&o, "lt")?.0, self.order_field(&o, "le")?.0, self.order_field(&o, "same")?.0);
        Ok(Some(o))
    }

    /// The type that has this relation as its order.
    pub(super) fn order_of(&mut self, relation: Local) -> Result<Option<Order>> {
        let (S::Global(own, ls), args) = self.a.head_args(relation) else { return Ok(None) };
        if self.unpublished(own) { return Ok(None) }
        let ty = self.a.fields(self.module, own, ls, &args)?;
        let ty = self.a.whnf(self.module, ty, 0)?;
        let S::Pi(carrier, _) = self.a.get(ty) else { return Ok(None) };
        // A ring first, since its facts can also be added up.
        for (law, count) in [((RING, "OrderedRing::le_of_sum"), 1), ((ORDER, "Order::le_of_lt"), 2)] {
            if self.module.library(law.0, law.1).is_none() { continue }
            let mark = self.a.mark();
            let (_, mut ty) = self.law_at(law, carrier)?;
            let mut classes = vec![];
            while classes.len() < count {
                let S::Pi(class, rest) = self.a.get(ty) else { return Err(err("order arity")) };
                let found = match self.algebra_instance(class) {
                    Ok(found) => found,
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => break,
                };
                classes.push((found, self.a.zonk(class)?));
                let rest = self.a.sub(rest, found)?;
                ty = self.a.whnf(self.module, rest, 0)?;
            }
            if classes.len() == count {
                let mut o = Order { carrier, classes, lt: carrier, le: carrier, same: carrier, seen: HashMap::default() };
                (o.lt, o.le, o.same) = (self.order_field(&o, "lt")?.0, self.order_field(&o, "le")?.0, self.order_field(&o, "same")?.0);
                if self.relation(&mut o, relation)?.is_some() { return Ok(Some(o)) }
            }
            self.a.rollback(mark);
        }
        Ok(None)
    }

    pub(super) fn relation(&mut self, o: &mut Order, x: Local) -> Result<Option<Relation>> {
        if let Some(&found) = o.seen.get(&x) { return Ok(found) }
        let mut found = None;
        for (own, relation) in [(o.lt, Relation::Lt), (o.le, Relation::Le), (o.same, Relation::Same)] {
            if self.same(x, own)? { found = Some(relation); break }
        }
        o.seen.insert(x, found);
        Ok(found)
    }

    /// Add what a proof says about the order: an inequality or an equation,
    /// `¬(x < y)`, several of them joined by `∧`, or a name for these.
    pub(super) fn facts_in(&mut self, o: &mut Order, proof: Local, ty: Local, depth: usize, out: &mut Vec<Fact>) -> Result<()> {
        self.a.tick(depth)?;
        let ty = self.a.beta(ty)?;
        if let S::Pi(less, never) = self.a.get(ty) {
            if !self.is_never(never)? { return Ok(()) }
            let less = self.a.beta(less)?;
            if let Some((relation, x, y)) = self.sides(less)? && self.relation(o, relation)? == Some(Relation::Lt) {
                let law = self.order_field(o, "le_of_not_lt")?.0;
                out.push(Fact { left: y, right: x, strict: false, proof: self.a.apply(law, &[y, x, proof])? });
            }
            return Ok(())
        }
        if !matches!(self.a.get(ty), S::Id(..)) && let Some((relation, left, right)) = self.sides(ty)?
            && let Some(relation) = self.relation(o, relation)? {
            if relation != Relation::Same {
                out.push(Fact { left, right, strict: relation == Relation::Lt, proof });
                return Ok(())
            }
            let turn = self.order_field(o, "symm")?.0;
            let back = self.a.apply(turn, &[left, right, proof])?;
            for (left, right, h) in [(left, right, proof), (right, left, back)] {
                let proof = self.field_law(o, "le_of_same", &[left, right, h])?;
                out.push(Fact { left, right, strict: false, proof });
            }
            return Ok(())
        }
        let S::Global(id, _) = self.a.head_args(ty).0 else { return Ok(()) };
        if self.module.library("std::core::logic", "And") == Some(id) {
            for side in ["left", "right"] {
                let (x, ty) = self.project(proof, ty, side)?;
                self.facts_in(o, x, ty, depth + 1, out)?;
            }
        } else if depth < 8 {
            let inside = self.a.unfold(self.module, ty)?;
            if inside != ty { self.facts_in(o, proof, inside, depth + 1, out)?; }
        }
        Ok(())
    }

    /// Prove the goal by a sum of facts, or by a chain of them.
    fn shown_by(&mut self, o: &Order, r: &mut Option<Reader>, goal: Goal, facts: &[Fact], d: usize) -> Result<Local> {
        match r {
            Some(r) => self.summed(o, r, goal, facts, d),
            None => self.chained(o, goal, facts),
        }
    }

    /// A chain of facts from one end of the goal to the other, the shortest one
    /// there is. One that ends where it started, with a `<` in it, is impossible.
    fn chained(&mut self, o: &Order, goal: Goal, facts: &[Fact]) -> Result<Local> {
        // Each term once.
        let mut ends: Vec<Local> = vec![];
        let mut at = |el: &mut Self, x: Local| -> Result<usize> {
            for (i, &y) in ends.iter().enumerate() { if el.same(x, y)? { return Ok(i) } }
            ends.push(x);
            Ok(ends.len() - 1)
        };
        let mut edges = vec![];
        for f in facts { edges.push((at(self, f.left)?, at(self, f.right)?)); }
        // The ends of the goal, and whether the chain needs a `<`.
        let wanted = match goal {
            Goal::Lt(x, y) => Some((at(self, x)?, at(self, y)?, true)),
            Goal::Le(x, y) => Some((at(self, x)?, at(self, y)?, false)),
            Goal::Never => None,
        };
        // The facts of a chain, by their places in `facts`.
        let chain = |from: usize, to: usize, strict: bool| -> Option<Vec<usize>> {
            let mut seen = vec![(from, false)];
            let mut paths = vec![vec![]];
            let mut next = 0;
            while next < seen.len() {
                let (x, below) = seen[next];
                if x == to && (below || !strict) { return Some(paths.swap_remove(next)) }
                for (i, &(a, b)) in edges.iter().enumerate() {
                    let then = (b, below || facts[i].strict);
                    if a != x || seen.contains(&then) { continue }
                    seen.push(then);
                    paths.push([&paths[next][..], &[i]].concat());
                }
                next += 1;
            }
            None
        };
        if let Some((from, to, strict)) = wanted && let Some(path) = chain(from, to, strict) {
            let (Goal::Lt(x, _) | Goal::Le(x, _)) = goal else { unreachable!() };
            let Some(f) = self.linked(o, facts, &path)? else { return self.field_law(o, "le_refl", &[x]) };
            return Ok(if strict { f.proof } else { self.weaken(o, f)?.proof })
        }
        for (i, &(a, b)) in edges.iter().enumerate().filter(|e| facts[e.0].strict) {
            let Some(mut path) = chain(b, a, false) else { continue };
            path.insert(0, i);
            let f = self.linked(o, facts, &path)?.unwrap();
            let never = self.order_field(o, "lt_irrefl")?.0;
            let never = self.a.apply(never, &[f.left, f.proof])?;
            let (relation, x, y) = match goal {
                Goal::Never => return Ok(never),
                Goal::Lt(x, y) => (o.lt, x, y),
                Goal::Le(x, y) => (o.le, x, y),
            };
            let goal = self.a.apply(relation, &[x, y])?;
            let (empty, goal) = (self.a.put(S::Empty(0))?, self.a.shift(goal, 1)?);
            let motive = self.a.put(S::Lam(empty, goal))?;
            return self.a.put(S::ElimEmpty(motive, never))
        }
        Err(self.not_shown(goal, facts, "chain"))
    }

    /// The facts on a path, as one.
    fn linked(&mut self, o: &Order, facts: &[Fact], path: &[usize]) -> Result<Option<Fact>> {
        let mut all: Option<Fact> = None;
        for &i in path {
            let g = facts[i].clone();
            let Some(f) = all else { all = Some(g); continue };
            let args = [f.left, f.right, g.right, f.proof, g.proof];
            let proof = match (f.strict, g.strict) {
                (true, true) => { let law = self.order_field(o, "lt_trans")?.0; self.a.apply(law, &args)? }
                (true, false) => self.order_law(o, "lt_of_lt_of_le", &args)?.0,
                (false, true) => self.order_law(o, "lt_of_le_of_lt", &args)?.0,
                (false, false) => self.field_law(o, "le_trans", &args)?,
            };
            all = Some(Fact { left: f.left, right: g.right, strict: f.strict || g.strict, proof });
        }
        Ok(all)
    }

    /// Prove the goal by a sum of facts.
    fn summed(&mut self, o: &Order, r: &mut Reader, goal: Goal, facts: &[Fact], d: usize) -> Result<Local> {
        r.start_over(false);
        if let Some(proof) = self.sum(o, r, goal, facts, d)? { return Ok(proof) }
        if let Some(Some(proof)) = self.unfolding(r, |el, r| el.sum(o, r, goal, facts, d)) { return Ok(proof) }
        Err(self.not_shown(goal, facts, "sum"))
    }

    fn not_shown(&mut self, goal: Goal, facts: &[Fact], how: &str) -> Box<Error> {
        let mut text = match goal {
            Goal::Never => "linarith failed: these don't contradict each other".to_owned(),
            Goal::Lt(x, y) | Goal::Le(x, y) => {
                let [x, y] = [x, y].map(|x| self.format_number(x));
                format!("linarith failed: no {how} of these gives {x} {} {y}", if matches!(goal, Goal::Lt(..)) { "<" } else { "<=" })
            }
        };
        for f in facts.iter().take(12) {
            let [left, right] = [f.left, f.right].map(|x| self.format_number(x));
            text += &format!("\n  {left} {} {right}", if f.strict { "<" } else { "<=" });
        }
        if facts.len() > 12 { text += &format!("\n  and {} more", facts.len() - 12); }
        if facts.is_empty() { text = "linarith failed: nothing here says anything about this order".into(); }
        err(text)
    }

    /// Whether `t` is syntactically an application of a class `⁻¹` operator field.
    fn is_inverse_head(&self, t: Local) -> bool {
        let (S::Global(id, _), _) = self.a.head_args(t) else { return false };
        let Some(&(class, _)) = self.module.observations.get(&id) else { return false };
        let Some(f) = self.module.families.get(&class).filter(|f| f.class) else { return false };
        f.operators.iter().any(|o| o.0 == crate::declared::INVERSE && o.1 == (id - class - 2) as usize)
    }

    pub(super) fn fact_poly(&mut self, r: &mut Reader, f: &Fact, d: usize) -> Result<(Poly, bool)> {
        Ok((self.difference(r, f.left, f.right, d)?, f.strict))
    }

    /// Cheap proof-free feasibility check for `sum` using a persistent `Reader` and pre-read `fact_rows`.
    pub(super) fn can_sum(&mut self, r: &mut Reader, goal: Goal, fact_rows: &[(Poly, bool)], d: usize) -> Result<bool> {
        let goal_row = match goal {
            Goal::Lt(x, y) => (self.difference(r, y, x, d)?, false),
            Goal::Le(x, y) => (self.difference(r, y, x, d)?, true),
            Goal::Never => (Poly::default(), false),
        };
        // With no facts, a single non-constant monomial containing a non-inverse atom
        // cannot be canceled by `inverse_aliases`, `numeral_inverses`, or `0 < 1`.
        if fact_rows.is_empty() {
            let mut terms = goal_row.0.terms();
            if let (Some((_, powers)), None) = (terms.next(), terms.next())
                && powers.iter().enumerate().any(|(u, &k)| k > 0 && !self.is_inverse_head(r.unknown(u)))
            {
                return Ok(false);
            }
        }
        let mut rows = Vec::with_capacity(fact_rows.len() + 2);
        rows.extend(fact_rows.iter().cloned());
        rows.push(goal_row);
        rows.push((Poly::constant(1), true));
        let aliases = self.inverse_aliases(r, d)?;
        if aliases.iter().enumerate().any(|(i, &j)| i != j) {
            for (row, _) in &mut rows {
                let Some(remapped) = relation::remap_atoms(row, &aliases) else { return Ok(false) };
                *row = remapped;
            }
        }
        let numerals = self.numeral_inverses(r, d)?;
        if !numerals.is_empty() {
            for (row, _) in &mut rows {
                let Some((s, _)) = scaled(row, &numerals) else { return Ok(false) };
                *row = s;
            }
        }
        Ok(contradiction(&columns(&rows)).is_some())
    }

    pub(super) fn sum(&mut self, o: &Order, r: &mut Reader, goal: Goal, facts: &[Fact], d: usize) -> Result<Option<Local>> {
        let mut rows = vec![];
        for f in facts { rows.push((self.difference(r, f.left, f.right, d)?, f.strict)); }
        // The goal's opposite, and `0 < 1`.
        rows.push(match goal {
            Goal::Lt(x, y) => (self.difference(r, y, x, d)?, false),
            Goal::Le(x, y) => (self.difference(r, y, x, d)?, true),
            Goal::Never => (Poly::default(), false),
        });
        rows.push((Poly::constant(1), true));
        // Treat `x⁻¹` with different non-zero proofs as the same unknown; `ring_term` proves them equal.
        let aliases = self.inverse_aliases(r, d)?;
        if aliases.iter().enumerate().any(|(i, &j)| i != j) {
            for (row, _) in &mut rows {
                *row = relation::remap_atoms(row, &aliases).ok_or_else(|| err("linarith failed: a coefficient is too large"))?;
            }
        }
        // `x / 2` is half of `x`: count in halves, so that all is whole again.
        let mut scales = vec![1; rows.len()];
        let numerals = self.numeral_inverses(r, d)?;
        if !numerals.is_empty() {
            for ((row, _), scale) in rows.iter_mut().zip(&mut scales) {
                (*row, *scale) = scaled(row, &numerals).ok_or_else(|| err("linarith failed: a coefficient is too large"))?;
            }
        }
        let Some(mut times) = contradiction(&columns(&rows)) else { return Ok(None) };
        if !numerals.is_empty() {
            for (n, scale) in times.iter_mut().zip(scales) {
                *n = n.checked_mul(scale).ok_or_else(|| err("linarith failed: a multiple is too large"))?;
            }
            let gcd = times.iter().fold(0, |mut a, &b| { let mut b = b; while b != 0 { (a, b) = (b, a % b); } a });
            if gcd > 1 { for n in &mut times { *n /= gcd; } }
        }
        let (own, one) = (times[facts.len()], times[facts.len() + 1]);
        let mut used: Vec<_> = facts.iter().cloned().zip(times).filter(|u| u.1 > 0).collect();
        if one > 0 {
            let (proof, ty) = self.order_field(o, "zero_lt_one")?;
            let Some((_, left, right)) = self.sides(ty)? else { return Err(err("`0 < 1` in an ordered ring")) };
            used.push((Fact { left, right, strict: true, proof }, one));
        }
        // With a strict fact in front, the others need not be strict.
        used.sort_by_key(|u| !u.0.strict);
        let mut sum: Option<Fact> = None;
        let scales = self.module.library(RING, "OrderedRing::lt_times").is_some();
        for (mut f, mut times) in used {
            if times > 1 && scales { (f, times) = (self.times(o, f, times)?, 1); }
            // `f` is added up to twice as many each time.
            loop {
                if times & 1 == 1 { sum = Some(match sum { None => f.clone(), Some(sum) => self.add(o, sum, f.clone())? }); }
                times >>= 1;
                if times == 0 { break }
                f = self.add(o, f.clone(), f)?;
            }
        }
        // The facts may contradict each other, and then the goal isn't needed.
        let (goal, instead) = match goal {
            Goal::Lt(x, y) if own == 0 => (Goal::Never, Some((o.lt, x, y))),
            Goal::Le(x, y) if own == 0 => (Goal::Never, Some((o.le, x, y))),
            goal => (goal, None),
        };
        let mut sum = match (sum, goal) {
            (Some(sum), _) => sum,
            (None, Goal::Lt(x, _) | Goal::Le(x, _)) =>
                Fact { left: x, right: x, strict: false, proof: self.field_law(o, "le_refl", &[x])? },
            (None, Goal::Never) => return Ok(None),
        };
        let (law, mut args) = match goal {
            Goal::Lt(x, y) => ("lt_of_sum", vec![x, y]),
            Goal::Le(x, y) => { sum = self.weaken(o, sum)?; ("le_of_sum", vec![x, y]) }
            Goal::Never => ("false_of_sum", vec![]),
        };
        args.extend([sum.left, sum.right, sum.proof]);
        let several = own > 1 && !matches!(goal, Goal::Never);
        let law = if several {
            let more = u64::try_from(own - 1).map_err(|_| err("linarith failed: a multiple is too large"))?;
            args.insert(0, self.a.put(S::Lit(more))?);
            format!("{law}s")
        } else { law.into() };
        let (f, rest) = self.order_law(o, &law, &args)?;
        let rest = self.a.whnf(self.module, rest, 0)?;
        let S::Pi(same, _) = self.a.get(rest) else { return Err(err("sum of facts arity")) };
        let same = self.a.beta(same)?;
        let Some((_, left, right)) = self.sides(same)? else { return Err(err("sum of facts")) };
        r.start_over(r.unfolds());
        let Ok(same) = self.ring_term(r, left, right, &[], d)? else { return Ok(None) };
        let proof = self.a.put(S::App(f, same))?;
        let Some((relation, x, y)) = instead else { return Ok(Some(proof)) };
        let goal = self.a.apply(relation, &[x, y])?;
        let (empty, goal) = (self.a.put(S::Empty(0))?, self.a.shift(goal, 1)?);
        let motive = self.a.put(S::Lam(empty, goal))?;
        self.a.put(S::ElimEmpty(motive, proof)).map(Some)
    }

    fn difference(&mut self, r: &mut Reader, left: Local, right: Local, d: usize) -> Result<Poly> {
        let (low, high) = (self.read_ring(r, left, d)?.poly, self.read_ring(r, right, d)?.poly);
        high.sub(&low).ok_or_else(|| err("linarith failed: a coefficient is too large"))
    }

    /// A fact taken many times.
    fn times(&mut self, o: &Order, f: Fact, times: i128) -> Result<Fact> {
        let n = u64::try_from(times).map_err(|_| err("linarith failed: a multiple is too large"))?;
        let n = self.a.put(S::Lit(if f.strict { n - 1 } else { n }))?;
        let (proof, ty) = self.order_law(o, if f.strict { "lt_times" } else { "le_times" }, &[n, f.left, f.right, f.proof])?;
        let ty = self.a.beta(ty)?;
        let Some((_, left, right)) = self.sides(ty)? else { return Err(err("a fact taken many times")) };
        Ok(Fact { left, right, strict: f.strict, proof })
    }

    fn weaken(&mut self, o: &Order, f: Fact) -> Result<Fact> {
        if !f.strict { return Ok(f) }
        let proof = self.order_law(o, "le_of_lt", &[f.left, f.right, f.proof])?.0;
        Ok(Fact { strict: false, proof, ..f })
    }

    /// Add two facts. If one is strict, so is the first.
    fn add(&mut self, o: &Order, f: Fact, g: Fact) -> Result<Fact> {
        let g = self.weaken(o, g)?;
        let law = if f.strict { "add_lt_le" } else { "add_le" };
        let (f, ty) = (f.strict, self.order_law(o, law, &[f.left, f.right, g.left, g.right, f.proof, g.proof])?);
        let (proof, ty) = (ty.0, self.a.beta(ty.1)?);
        let Some((_, left, right)) = self.sides(ty)? else { return Err(err("sum of two facts")) };
        Ok(Fact { left, right, strict: f, proof })
    }

    pub(super) fn order_field(&mut self, o: &Order, name: &str) -> Result<(Local, Local)> {
        let (&last, others) = o.classes.split_last().unwrap();
        for &class in others { if let Ok(found) = self.class_field(class, name) { return Ok(found) } }
        self.class_field(last, name)
    }

    /// A law that the class of the order has as a field, used at these values.
    fn field_law(&mut self, o: &Order, name: &str, args: &[Local]) -> Result<Local> {
        let law = self.order_field(o, name)?.0;
        self.a.apply(law, args)
    }

    /// A theorem about any order or ordered ring, used at this one.
    pub(super) fn order_law(&mut self, o: &Order, name: &str, args: &[Local]) -> Result<(Local, Local)> {
        let law = LAWS.iter().find(|(_, own)| own.rsplit("::").next() == Some(name)).unwrap();
        let (mut f, mut ty) = self.law_at(*law, o.carrier)?;
        let id = self.module.library(law.0, law.1).unwrap();
        // `Order` needs a `Setoid`, so its theorems take both.
        let instances = self.module.modes.get(&id).map_or(0, |m| m.iter().filter(|p| p.mode == Mode::Inst).count());
        for i in 0..instances + args.len() {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err(err(format!("`{name}` arity"))) };
            let x = match i.checked_sub(instances) {
                Some(i) => args[i],
                None if (law.0 == RING && o.has_sums()) || (law.0 == ORDER && !o.has_sums()) => o.classes[i].0,
                None => self.algebra_instance(dom)?,
            };
            f = self.a.put(S::App(f, x))?;
            ty = self.a.sub(rest, x)?;
        }
        Ok((f, ty))
    }

    /// A theorem about all types of a class, at this type. The instance is next.
    pub(crate) fn law_at(&mut self, (home, name): (&str, &str), carrier: Local) -> Result<(Local, Local)> {
        let id = self.module.library(home, name).ok_or_else(|| err(format!("this needs `{name}` from `{home}`")))?;
        let (f, ty) = self.global(id, None)?;
        let S::Pi(sort, rest) = self.a.get(ty) else { return Err(err(format!("`{name}` arity"))) };
        let level = self.carrier_level(carrier, 0)?;
        let own = self.a.put(S::Sort(level))?;
        self.a.attempt(self.module, sort, own, false)?;
        let rest = self.a.sub(rest, carrier)?;
        Ok((self.a.put(S::App(f, carrier))?, self.a.whnf(self.module, rest, 0)?))
    }
}

/// A polynomial times the least number that leaves none of these inverses in it.
fn scaled(p: &Poly, inverses: &[(usize, i128)]) -> Option<(Poly, i128)> {
    let power = |powers: &[u32], i: usize| powers.get(i).copied().unwrap_or(0);
    let most: Vec<_> = inverses.iter().map(|&(i, _)| p.terms().map(|(_, powers)| power(powers, i)).max().unwrap_or(0)).collect();
    let scale = inverses.iter().zip(&most).try_fold(1i128, |s, (&(_, n), &k)| s.checked_mul(n.checked_pow(k)?))?;
    let mut sum = Poly::default();
    for (mut c, powers) in p.terms() {
        for (&(i, n), &k) in inverses.iter().zip(&most) { c = c.checked_mul(n.checked_pow(k - power(powers, i))?)?; }
        let mut term = Poly::constant(c);
        for (i, &k) in powers.iter().enumerate().filter(|(i, _)| !inverses.iter().any(|x| x.0 == *i)) {
            for _ in 0..k { term = term.mul(&Poly::atom(i))?; }
        }
        sum = sum.add(&term)?;
    }
    Some((sum, scale))
}

/// The coefficients, with a column for each product of unknowns.
fn columns(rows: &[(Poly, bool)]) -> Vec<(Vec<i128>, bool)> {
    let mut found: HashMap<Vec<u32>, usize> = HashMap::default();
    rows.iter().map(|(poly, strict)| {
        let mut row = vec![];
        for (c, powers) in poly.terms() {
            let mut powers = powers.to_vec();
            while powers.last() == Some(&0) { powers.pop(); }
            let next = found.len();
            let i = *found.entry(powers).or_insert(next);
            if row.len() <= i { row.resize(i + 1, 0); }
            row[i] += c;
        }
        (row, *strict)
    }).collect()
}
