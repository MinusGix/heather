//! `ring` for a type with a `CommRing` instance, such as a field with its own
//! `≈`, and `ring(h1, h2)`, which may use equations that you have.
//!
//! The library proves that a normalizer of ring expressions is right in any
//! commutative ring (`std::tactic::arith::ring`). This reads the two sides as
//! such expressions and finds how the given equations combine. The kernel runs
//! the normalizer on both.
//!
//! ℕ has no `-`. An equation there is read as one about the same numbers in
//! `Int`, and the library proves that this is enough.
use super::*;
use crate::solve::Node as S;
use heather_k1::hash::HashMap;
use heather_k1_tactics::{Poly, combination};

const HOME: &str = "std::tactic::arith::ring";
const NAT: &str = "std::num::nat";
/// Where the names that `ring` uses are declared. A proof doesn't have to
/// import them, or to have them mean the same thing.
const HOMES: [&str; 4] = [HOME, "std::data::list::core", "std::num::int", NAT];
/// The class of the rings that `ring` works for.
const CLASS: (&str, &str) = ("std::algebra::ring::classes", "CommRing");
const NAMES: &[&str] = &["RingExpr", "RingPoly", "RingExpr::norm", "RingExpr::same_of_norm", "RingExpr::same_with",
    "RingExpr::zero_of_same", "RingExpr::zero_add_zero",
    "NatExpr", "NatExpr::to_ring", "NatExpr::all_to_int", "NatExpr::integers", "NatExpr::same_of_int", "NatExpr::int_of_same",
    "NatExpr::value", "NatExpr::add_is", "NatExpr::mul_is", "NatExpr::same_of_values", "NatExpr::values_of_same"];
const OF_INT: (&str, &str) = ("std::algebra::ring::integers", "Ring::of_int");

/// A term and its type.
type Typed = (Local, Local);

/// A ring, and what is known about the terms seen so far.
pub(super) struct Reader {
    carrier: Local, ring: Typed, relation: Local,
    /// Whether the terms are natural numbers, and `carrier` is `Int`.
    natural: bool,
    /// `+`, `*`, `-` of one argument, and the functions from `Int` and `Nat`.
    operations: [Local; 5],
    zero: Local, one: Local,
    /// The powers of this ring, as a function.
    pow: Local,
    pub atoms: Vec<Local>,
    /// Whether to look inside definitions for operations.
    pub unfold: bool,
    /// Whether to count `K.of_nat(n + 1)` as `K.of_nat(n) + 1`, when only the
    /// polynomial matters. Otherwise it is an atom, and the equation is in `known`.
    pub expand: bool,
    /// Which of the operations a function is, for those seen so far.
    pub seen: HashMap<Local, Option<usize>>,
    /// What is known about atoms such as `K.of_nat(n + 1)` and `x⁻¹`: a proof and its type.
    pub known: Vec<Typed>,
    /// The sums and products of natural numbers, each with its expression.
    parts: HashMap<Local, Part>,
    /// Whether there is a number that the kernel shouldn't count up to.
    large: bool,
}

/// A sum or product in ℕ: its expression, the law for it, and the two sides, each with its expression.
#[derive(Clone, Copy)]
struct Part { read: Local, law: &'static str, sides: [(Local, Local); 2] }

/// Up to here the kernel can take `n * k` apart into `k + … + k`.
const COUNTED: u64 = 64;

/// An expression as the library sees it, and the polynomial that it is.
type Read = (Local, Poly);

impl crate::Module {
    /// What `ring` takes from the library, for a driver that loads on demand.
    pub fn ring_names() -> impl Iterator<Item = String> {
        NAMES.iter().map(|name| format!("{HOME}::{name}"))
            .chain([CLASS, OF_INT, (OF_INT.0, "Semiring::of_nat_add"), (OF_INT.0, "Semiring::of_nat_mul"), (OF_INT.0, "Semiring::of_nat_one"),
                (OF_INT.0, "Semiring::pow_zero"), (OF_INT.0, "Semiring::pow_succ"), (OF_INT.0, "Semiring::pow_add"), (OF_INT.0, "Semiring::pow_mul")]
                .map(|(home, name)| format!("{home}::{name}")))
            .chain(["std::data::list::core::List", "std::num::int::Int", "std::num::nat::pow_add"].map(str::to_owned))
    }
}

impl Elab<'_, '_> {
    /// Whether an import declares what `ring` rests on.
    pub(super) fn has_ring(&self) -> bool { self.module.library(HOME, "RingExpr::same_of_norm").is_some() }

    /// `None` when no ring has this relation.
    pub(super) fn relation_ring(&mut self, expected: Local, args: &[Node<Arg>], d: usize) -> Result<Option<E>> {
        if !self.has_ring() { return Ok(None) }
        // In the arm of a match, the goal is still to be read at the pattern.
        let expected = self.a.beta(expected)?;
        let Some((relation, left, right)) = self.sides(expected)? else { return Ok(None) };
        // Another argument or the goal may still fill in the rest.
        if self.a.unsolved(expected)? > 0 { return Err(err("tactic needs a fully resolved goal and rules")) }
        let Some(mut r) = self.reader(relation)? else { return Ok(None) };
        let failed = match self.ring_proof(&mut r, left, right, args, d)? {
            Ok(proof) => return Ok(Some(proof)),
            Err(e) => e,
        };
        match self.unfolding(&mut r, |el, r| el.ring_proof(r, left, right, args, d)) {
            Some(Ok(proof)) => Ok(Some(proof)),
            _ => Err(failed),
        }
    }

    /// A named value is a name first. What it stands for comes second, and
    /// that may be anything, so it gets only part of the steps.
    pub(super) fn unfolding<T>(&mut self, r: &mut Reader, f: impl FnOnce(&mut Self, &mut Reader) -> Result<T>) -> Option<T> {
        r.unfold = true;
        r.atoms.clear();
        r.known.clear();
        let limit = (self.a.levels.fuel / 8).min(1 << 20);
        let kept = self.a.levels.fuel - limit;
        self.a.levels.fuel = limit;
        let second = self.tried(|el| f(el, r));
        self.a.levels.fuel += kept;
        second.ok()?.ok()
    }

    /// The inner error is for sides that differ, as far as this reading shows.
    fn ring_proof(&mut self, r: &mut Reader, left: Local, right: Local, args: &[Node<Arg>], d: usize)
        -> Result<std::result::Result<E, Box<Error>>> {
        Ok(match self.ring_term(r, left, right, args, d)? { Ok(term) => Ok(self.kernel_term(term)?), Err(e) => Err(e) })
    }

    pub(super) fn ring_term(&mut self, r: &mut Reader, left: Local, right: Local, args: &[Node<Arg>], d: usize)
        -> Result<std::result::Result<Local, Box<Error>>> {
        let (mut a, p) = self.read_ring(r, left, d)?;
        let (mut b, q) = self.read_ring(r, right, d)?;
        let large = || err("ring failed: a coefficient is too large");
        let goal = p.sub(&q).ok_or_else(large)?;
        // A given equation, as two expressions, a proof and a polynomial.
        let mut given = vec![];
        for arg in args {
            let i = arg.kind.value;
            let (h, ty) = self.infer(i, d)?;
            self.resolve()?;
            let (h, ty) = (self.a.zonk(h)?, self.a.beta(ty)?);
            let same = match self.sides(ty)? {
                Some((found, x, y)) if self.same(found, r.relation)? => Some((x, y)),
                _ => None,
            };
            let Some((x, y)) = same else {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(err(format!("ring takes proofs of equations like the goal, and this proves `{ty}`")).at(arg.span))
            };
            let ((x, p), (y, q)) = (self.read_ring(r, x, d)?, self.read_ring(r, y, d)?);
            given.push((x, y, (h, ty), p.sub(&q).ok_or_else(large)?));
        }
        // Reading one can find more of them.
        let mut next = 0;
        while !goal.is_zero() && let Some(&(h, ty)) = r.known.get(next) {
            next += 1;
            let Some((_, x, y)) = self.sides(ty)? else { return Err(err("ring laws arity")) };
            let ((x, p), (y, q)) = (self.read_ring(r, x, d)?, self.read_ring(r, y, d)?);
            given.push((x, y, (h, ty), p.sub(&q).ok_or_else(large)?));
        }
        let atoms = self.ring_atoms(r)?;
        let (naturals, mut xs) = ([a, b], atoms);
        if r.large {
            for (x, y, h, _) in &mut given {
                let Some((_, s, t)) = self.sides(h.1)? else { return Err(err("ring laws arity")) };
                h.0 = self.by_values("NatExpr::values_of_same", r, atoms, [(s, *x), (t, *y)], h.0)?;
            }
        }
        if r.natural {
            xs = self.ring_node("NatExpr::all_to_int", &[atoms])?;
            for (x, y, h, _) in &mut given {
                h.0 = self.ring_node("NatExpr::int_of_same", &[atoms, *x, *y, h.0])?;
                for side in [x, y] { *side = self.ring_node("NatExpr::to_ring", &[*side])?; }
            }
            for side in [&mut a, &mut b] { *side = self.ring_node("NatExpr::to_ring", &[*side])?; }
        }
        let mut proof = None;
        if !goal.is_zero() {
            let polys: Vec<_> = given.iter().map(|g| g.3.clone()).collect();
            let Some(factors) = combination(&goal, &polys) else { return Ok(Err(self.ring_stuck(r, &goal))) };
            for ((x, y, h, _), c) in given.into_iter().zip(factors) {
                if c.is_zero() { continue }
                let c = self.ring_poly(&c)?;
                let zero = self.ring_law(r, "RingExpr::zero_of_same", &[xs, c, x, y, h.0])?;
                let difference = self.ring_node("RSub", &[x, y])?;
                let term = self.ring_node("RMul", &[c, difference])?;
                proof = Some(match proof {
                    None => (term, zero),
                    Some((before, sum)) => (self.ring_node("RAdd", &[before, term])?,
                        self.ring_law(r, "RingExpr::zero_add_zero", &[xs, before, term, sum, zero])?),
                });
            }
        }
        let left_side = left;
        let left = if proof.is_some() { self.ring_node("RSub", &[a, b])? } else { a };
        let normal = self.ring_node("RingExpr::norm", &[left])?;
        let ty = self.ring_node("RingPoly", &[])?;
        let refl = self.a.put(S::Refl(ty, normal))?;
        let proof = match proof {
            None => self.ring_law(r, "RingExpr::same_of_norm", &[xs, a, b, refl]),
            Some((d, h)) => self.ring_law(r, "RingExpr::same_with", &[xs, a, b, d, h, refl]),
        }?;
        if !r.natural { return Ok(Ok(proof)) }
        let proof = self.ring_node("NatExpr::same_of_int", &[atoms, naturals[0], naturals[1], proof])?;
        if !r.large { return Ok(Ok(proof)) }
        self.by_values("NatExpr::same_of_values", r, atoms, [(left_side, naturals[0]), (right, naturals[1])], proof).map(Ok)
    }

    /// Go from an equation of two terms to that of their values, or back.
    fn by_values(&mut self, law: &str, r: &Reader, atoms: Local, sides: [(Local, Local); 2], h: Local) -> Result<Local> {
        let mut args = sides.map(|s| s.0).to_vec();
        for (_, e) in sides { args.push(self.ring_node("NatExpr::value", &[e, atoms])?); }
        for (x, e) in sides { args.push(self.is_value(r, atoms, x, e, 0)?); }
        args.push(h);
        self.ring_node(law, &args)
    }

    /// A proof that `x` is the value of `e`, the expression it was read as.
    fn is_value(&mut self, r: &Reader, atoms: Local, x: Local, e: Local, d: usize) -> Result<Local> {
        self.a.tick(d)?;
        let x = self.a.zonk(x)?;
        let Some(part) = r.parts.get(&x).filter(|p| p.read == e) else {
            let nat = self.a.put(S::Nat)?;
            return self.a.put(S::Refl(nat, x))
        };
        let [(x, a), (y, b)] = part.sides;
        let (p, q) = (self.is_value(r, atoms, x, a, d + 1)?, self.is_value(r, atoms, y, b, d + 1)?);
        self.ring_node(part.law, &[atoms, a, b, x, y, p, q])
    }

    /// The relation and the two sides of `x ≈ y` or `x = y`.
    pub(super) fn sides(&mut self, goal: Local) -> Result<Option<(Local, Local, Local)>> {
        Ok(match self.a.get(goal) {
            S::Id(ty, x, y) => {
                let (once, twice) = (self.a.shift(ty, 1)?, self.a.shift(ty, 2)?);
                let (a, b) = (self.a.put(S::Var(1))?, self.a.put(S::Var(0))?);
                let body = self.a.put(S::Id(twice, a, b))?;
                let body = self.a.put(S::Lam(once, body))?;
                Some((self.a.put(S::Lam(ty, body))?, x, y))
            }
            S::App(f, y) => match self.a.get(f) {
                S::App(relation, x) => Some((relation, x, y)),
                _ => None,
            },
            _ => None,
        })
    }

    pub(super) fn same(&mut self, x: Local, y: Local) -> Result<bool> {
        match self.a.attempt(self.module, x, y, false) {
            Ok(()) => Ok(true),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(false),
        }
    }

    /// Whether this is generated arithmetic that the module only gets along with
    /// the proof, like `<` on `Nat` at its first use. No class has it.
    pub(super) fn unpublished(&self, id: u32) -> bool { id as usize >= self.module.len() }

    /// The type whose values this relates.
    pub(super) fn related_type(&mut self, relation: Local) -> Result<Option<Local>> {
        let (S::Global(own, ls), args) = self.a.head_args(relation) else {
            return Ok(if let S::Lam(carrier, _) = self.a.get(relation) { Some(carrier) } else { None })
        };
        if self.unpublished(own) { return Ok(None) }
        let ty = self.a.fields(self.module, own, ls, &args)?;
        let ty = self.a.whnf(self.module, ty, 0)?;
        Ok(if let S::Pi(carrier, _) = self.a.get(ty) { Some(carrier) } else { None })
    }

    /// The ring whose `≈` this relation is.
    fn ring_of(&mut self, relation: Local) -> Result<Option<(Local, Typed)>> {
        let Some(carrier) = self.related_type(relation)? else { return Ok(None) };
        if let Some(found) = self.ring_on(carrier, relation)? { return Ok(Some(found)) }
        // The `≈` of a named ring `R` is `R.same`, or that of a part of `R`.
        let mut from = if matches!(self.a.get(relation), S::Lam(..)) { None } else { self.a.head_args(relation).1.last().copied() };
        while let Some(x) = from {
            let ty = self.neutral_type(x, 0)?;
            let ty = self.a.whnf(self.module, ty, 0)?;
            let Some(class) = self.module.library(CLASS.0, CLASS.1) else { break };
            let ring = if matches!(self.a.head_args(ty).0, S::Global(id, _) if id == class) { Some((x, ty)) }
                else { self.a.inherited(self.module, x, ty, |id, _| id == class)? };
            if ring.is_some() { return Ok(ring.map(|ring| (carrier, ring))) }
            from = self.a.head_args(x).1.last().copied();
        }
        Ok(None)
    }

    /// The ring that a type has, if its `≈` is this relation. On a type like
    /// `Rat`, `x ≈ y` is the function that its instance names, and that doesn't
    /// lead back to the instance.
    fn ring_on(&mut self, carrier: Local, relation: Local) -> Result<Option<(Local, Typed)>> {
        let mark = self.a.mark();
        let (_, ty) = self.law_at((HOME, "RingExpr::same_of_norm"), carrier)?;
        let S::Pi(class, _) = self.a.get(ty) else { return Err(err("ring laws arity")) };
        match self.algebra_instance(class) {
            Ok(ring) => {
                let ring = (ring, self.a.zonk(class)?);
                let own = self.class_field(ring, "same")?.0;
                if self.same(own, relation)? { return Ok(Some((carrier, ring))) }
            }
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => {}
        }
        self.a.rollback(mark);
        Ok(None)
    }

    /// A field of a class or of one of its parents, with its type.
    pub(super) fn class_field(&mut self, (mut x, mut ty): Typed, name: &str) -> Result<Typed> {
        let S::Global(own, _) = self.a.head_args(ty).0 else { return Err(err("expected a class")) };
        let has = |f: &crate::nominal::Family| f.projections.iter().any(|p| p == name);
        if !self.module.families.get(&own).is_some_and(has) {
            (x, ty) = self.a.inherited(self.module, x, ty, |_, f| has(f))?
                .ok_or_else(|| err(format!("there is no `{name}` in the class `{}`", self.module.declared_name(own).unwrap_or("?"))))?;
        }
        self.project(x, ty, name)
    }

    pub(super) fn reader(&mut self, relation: Local) -> Result<Option<Reader>> {
        let natural = matches!(self.a.get(relation), S::Lam(ty, _) if matches!(self.a.get(ty), S::Nat));
        let (carrier, ring) = if natural {
            if self.module.library(HOME, "NatExpr::same_of_int").is_none() { return Ok(None) }
            let id = self.ring_id("NatExpr::integers")?;
            let ring = self.global(id, None)?;
            (self.ring_node("Int", &[])?, ring)
        } else if let Some(found) = self.ring_of(relation)? { found } else { return Ok(None) };
        let mut field = |name| -> Result<Local> {
            let x = self.class_field(ring, name)?.0;
            self.a.whnf(self.module, x, 0)
        };
        let [add, mul, neg, zero, one] = [field("add")?, field("mul")?, field("neg")?, field("zero")?, field("one")?];
        // This one takes a `Ring`, and `ring` is a `CommRing`.
        let (f, ty) = self.law_at(OF_INT, carrier)?;
        let S::Pi(class, _) = self.a.get(ty) else { return Err(err("ring laws arity")) };
        let S::Global(wanted, _) = self.a.head_args(class).0 else { return Err(err("ring laws arity")) };
        let part = self.a.inherited(self.module, ring.0, ring.1, |id, _| id == wanted)?.ok_or_else(|| err("expected a ring"))?.0;
        let of_int = self.a.put(S::App(f, part))?;
        let (pow, ty) = self.law_at((CLASS.0, "Semiring::pow"), carrier)?;
        let S::Pi(class, _) = self.a.get(ty) else { return Err(err("ring laws arity")) };
        let S::Global(wanted, _) = self.a.head_args(class).0 else { return Err(err("ring laws arity")) };
        let part = self.a.inherited(self.module, ring.0, ring.1, |id, _| id == wanted)?.ok_or_else(|| err("expected a ring"))?.0;
        let pow = self.a.put(S::App(pow, part))?;
        let of_nat = self.class_field(ring, "of_nat")?.0;
        let of_nat = self.a.whnf(self.module, of_nat, 0)?;
        Ok(Some(Reader { carrier, ring, relation, natural, operations: [add, mul, neg, of_int, of_nat], zero, one, pow, atoms: vec![], unfold: false, expand: false,
            seen: HashMap::default(), known: vec![], parts: HashMap::default(), large: false }))
    }

    /// Read a term as a ring expression.
    pub(super) fn read_ring(&mut self, r: &mut Reader, x: Local, d: usize) -> Result<Read> {
        self.a.tick(d)?;
        if r.natural { return self.read_natural(r, x, d) }
        let mut t = self.a.zonk(x)?;
        loop {
            t = self.a.beta(t)?;
            let large = || err("ring failed: a coefficient is too large");
            if let S::App(f, y) = self.a.get(t) {
                if let S::App(op, x) = self.a.get(f) && let Some(i @ (0 | 1)) = self.ring_field(r, op)? {
                    let (a, p) = self.read_ring(r, x, d + 1)?;
                    let (b, q) = self.read_ring(r, y, d + 1)?;
                    let (name, poly) = if i == 0 { ("RAdd", p.add(&q)) } else { ("RMul", p.mul(&q)) };
                    return Ok((self.ring_node(name, &[a, b])?, poly.ok_or_else(large)?))
                }
                // A number as the exponent is a product, once definitions are read.
                if let Some(x) = self.power_of(r, f)? && let Some(law) = self.power_law(r, x, y)? {
                    return self.lawful(r, t, law, d)
                }
                match self.ring_field(r, f)? {
                    Some(2) => {
                        let (a, p) = self.read_ring(r, y, d + 1)?;
                        return Ok((self.ring_node("RNeg", &[a])?, Poly::default().sub(&p).ok_or_else(large)?))
                    }
                    Some(3) if let Some(n) = self.integer(y)? => return Ok((self.ring_number(n)?, Poly::constant(n))),
                    Some(4) => {
                        let mut n = self.a.zonk(y)?;
                        // `choose(0, 0)` is a number once it is computed.
                        if r.unfold {
                            let known = self.a.whnf(self.module, n, 0)?;
                            if matches!(self.a.get(known), S::Lit(_) | S::Zero | S::Succ(_)) { n = known }
                        }
                        if let S::Lit(n) = self.a.get(n) && n > 1 { return Ok((self.ring_number(n.into())?, Poly::constant(n.into()))) }
                        // `OfNat(1)` is the `1` of `Int` itself.
                        for (n, number) in [(0, r.zero), (1, r.one)] {
                            if self.same(t, number)? { return Ok((self.ring_number(n)?, Poly::constant(n))) }
                        }
                        return match self.number_law(r, n)? {
                            Some(law) => self.lawful(r, t, law, d),
                            None => self.ring_leaf(r, t),
                        }
                    }
                    _ => {}
                }
            }
            if !r.unfold { break }
            let mut next = self.a.unfold(self.module, t)?;
            if next == t { next = self.recursion_step(t)? }
            if next == t { next = self.field_step(t)? }
            if next == t { break }
            t = next;
        }
        for (n, number) in [(0, r.zero), (1, r.one)] {
            if self.same(t, number)? { return Ok((self.ring_number(n)?, Poly::constant(n))) }
        }
        self.ring_leaf(r, x)
    }

    /// Read a natural number. What isn't a sum, a product or a number is an atom.
    fn read_natural(&mut self, r: &mut Reader, x: Local, d: usize) -> Result<Read> {
        let large = || err("ring failed: a coefficient is too large");
        let mut t = self.a.zonk(x)?;
        loop {
            t = self.a.beta(t)?;
            let number = match self.a.get(t) { S::Lit(n) => Some(n), S::Zero => Some(0), _ => None };
            if let Some(n) = number { r.large |= n > COUNTED; return Ok((self.natural(n)?, Poly::constant(n.into()))) }
            if let S::Succ(m) = self.a.get(t) {
                let (one, (m, p)) = (self.natural(1)?, self.read_ring(r, m, d + 1)?);
                return Ok((self.ring_node("NAdd", &[one, m])?, Poly::constant(1).add(&p).ok_or_else(large)?))
            }
            if let (S::Global(id, _), args) = self.a.head_args(t) && let [x, y] = args[..] {
                let own = |name| self.module.library(NAT, name) == Some(id);
                let name = match self.module.arith_op(id) {
                    Some("+") => Some("NAdd"),
                    Some("*") => Some("NMul"),
                    _ if own("add") => Some("NAdd"),
                    _ if own("mul") => Some("NMul"),
                    _ => None,
                };
                if let Some(name) = name {
                    let ((a, p), (b, q)) = (self.read_ring(r, x, d + 1)?, self.read_ring(r, y, d + 1)?);
                    let poly = if name == "NAdd" { p.add(&q) } else { p.mul(&q) };
                    let read = self.ring_node(name, &[a, b])?;
                    let law = if name == "NAdd" { "NatExpr::add_is" } else { "NatExpr::mul_is" };
                    r.parts.insert(t, Part { read, law, sides: [(x, a), (y, b)] });
                    return Ok((read, poly.ok_or_else(large)?))
                }
                // A power of a number, or a large power, is soon a large number.
                if own("pow") { r.large |= matches!(self.a.get(x), S::Lit(_)) || matches!(self.a.get(y), S::Lit(n) if n > COUNTED); }
                if own("pow") && let Some(power) = self.natural_power(r, x, y, d)? { return Ok(power) }
            }
            if !r.unfold { return self.ring_leaf(r, x) }
            let mut next = self.a.unfold(self.module, t)?;
            if next == t { next = self.recursion_step(t)? }
            if next == t {
                let module = self.module;
                let operation = |id| module.arith_op(id).is_some() || ["add", "mul", "pow"].iter().any(|name| module.library(NAT, name) == Some(id));
                next = self.a.expose(module, t, &operation, d)?;
            }
            if next == t { return self.ring_leaf(r, x) }
            t = next;
        }
    }

    /// `x ^ n`, unless nothing is known about `n`. For a number it is `mul(x ^ (n - 1), x)`.
    fn natural_power(&mut self, r: &mut Reader, x: Local, n: Local, d: usize) -> Result<Option<Read>> {
        let (mut rest, mut times) = (self.a.zonk(n)?, 0);
        while let S::Succ(m) = self.a.get(rest) { (rest, times) = (self.a.zonk(m)?, times + 1); }
        let number = match self.a.get(rest) { S::Lit(n) => Some(n), S::Zero => Some(0), _ => None };
        times = number.unwrap_or(0).saturating_add(times);
        if times == 0 && number.is_none() {
            let Some((0, args)) = self.nat_sum(rest) else { return Ok(None) };
            let Some(id) = self.module.library(NAT, "pow_add") else { return Ok(None) };
            let (mut law, mut ty) = self.global(id, None)?;
            for y in [x, args[0], args[1]] {
                let S::Pi(_, rest) = self.a.get(ty) else { return Err(err("ring laws arity")) };
                (law, ty) = (self.a.put(S::App(law, y))?, self.a.sub(rest, y)?);
            }
            let t = self.ring_node("pow", &[x, rest])?;
            return self.lawful(r, t, (law, ty), d).map(Some)
        }
        // A larger power is one unknown.
        if times > 64 { return Ok(None) }
        let (mut e, mut p) = if number.is_some() { (self.natural(1)?, Poly::constant(1)) } else {
            let power = self.ring_node("pow", &[x, rest])?;
            self.read_ring(r, power, d + 1)?
        };
        let (base, q) = self.read_ring(r, x, d + 1)?;
        for _ in 0..times {
            let Some(next) = p.mul(&q) else { return Ok(None) };
            (e, p) = (self.ring_node("NMul", &[e, base])?, next);
        }
        Ok(Some((e, p)))
    }

    fn natural(&mut self, n: u64) -> Result<Local> {
        let n = self.a.put(S::Lit(n))?;
        self.ring_node("NConst", &[n])
    }

    /// A term that a law of the ring says more about.
    fn lawful(&mut self, r: &mut Reader, t: Local, law: Typed, d: usize) -> Result<Read> {
        if r.expand {
            let Some((_, _, y)) = self.sides(law.1)? else { return Err(err("ring laws arity")) };
            return self.read_ring(r, y, d + 1)
        }
        let atoms = r.atoms.len();
        let leaf = self.ring_leaf(r, t)?;
        if r.atoms.len() > atoms { r.known.push(law); }
        Ok(leaf)
    }

    /// The `x` of a function that takes `n` to `x ^ n` in this ring.
    fn power_of(&mut self, r: &Reader, f: Local) -> Result<Option<Local>> {
        let S::App(f, x) = self.a.get(f) else { return Ok(None) };
        let (S::Global(id, _), S::Global(pow, _)) = (self.a.head_args(f).0, self.a.head_args(r.pow).0) else { return Ok(None) };
        Ok((id == pow && self.same(f, r.pow)?).then_some(x))
    }

    /// What `x ^ n` is, by the shape of `n`, unless `n` is a number.
    fn power_law(&mut self, r: &Reader, x: Local, n: Local) -> Result<Option<Typed>> {
        let n = self.a.zonk(n)?;
        let (law, mut args) = match self.a.get(n) {
            S::Succ(m) => ("pow_succ", vec![m]),
            S::Zero | S::Lit(0) => ("pow_zero", vec![]),
            _ => match self.nat_sum(n) { Some((0, args)) => ("pow_add", args), Some((_, args)) => ("pow_mul", args), None => return Ok(None) },
        };
        args.insert(0, x);
        self.semiring_law(r, law, &args).map(Some)
    }

    /// `m + n` (0) or `m * n` (1) in `Nat`.
    fn nat_sum(&mut self, n: Local) -> Option<(usize, Vec<Local>)> {
        let (S::Global(id, _), args) = self.a.head_args(n) else { return None };
        let i = match self.module.arith_op(id)? { "+" => 0, "*" => 1, _ => return None };
        Some((i, args.to_vec()))
    }

    /// What `K.of_nat(n)` is, by the shape of `n`.
    fn number_law(&mut self, r: &Reader, n: Local) -> Result<Option<Typed>> {
        let (law, args) = match self.a.get(n) {
            S::Succ(m) => ("of_nat_succ", vec![m]),
            S::Zero | S::Lit(0) => ("of_nat_zero", vec![]),
            S::Lit(1) => ("of_nat_one", vec![]),
            _ => match self.nat_sum(n) { Some((0, args)) => ("of_nat_add", args), Some((_, args)) => ("of_nat_mul", args), None => return Ok(None) },
        };
        self.semiring_law(r, law, &args).map(Some)
    }

    fn semiring_law(&mut self, r: &Reader, name: &str, args: &[Local]) -> Result<Typed> {
        let (mut f, mut ty) = if matches!(name, "of_nat_succ" | "of_nat_zero") { self.class_field(r.ring, name)? } else {
            let (f, ty) = self.law_at((OF_INT.0, &format!("Semiring::{name}")), r.carrier)?;
            let S::Pi(class, rest) = self.a.get(ty) else { return Err(err("ring laws arity")) };
            let S::Global(wanted, _) = self.a.head_args(class).0 else { return Err(err("ring laws arity")) };
            let part = self.a.inherited(self.module, r.ring.0, r.ring.1, |id, _| id == wanted)?.ok_or_else(|| err("expected a ring"))?.0;
            (self.a.put(S::App(f, part))?, self.a.sub(rest, part)?)
        };
        for &x in args {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(_, rest) = self.a.get(ty) else { return Err(err("ring laws arity")) };
            f = self.a.put(S::App(f, x))?;
            ty = self.a.sub(rest, x)?;
        }
        Ok((f, self.a.beta(ty)?))
    }

    /// A recursion on a number, such as `x^(n + 1)`, taken one step further.
    fn recursion_step(&mut self, t: Local) -> Result<Local> {
        let (S::ElimNat(motive, base, step, n), args) = self.a.head_args(t) else { return Ok(t) };
        let n = self.a.whnf(self.module, n, 0)?;
        let before = match self.a.get(n) {
            S::Zero | S::Lit(0) => {
                let base = self.a.apply(base, &args)?;
                return self.a.beta(base)
            }
            S::Succ(k) => k,
            S::Lit(n) => self.a.put(S::Lit(n - 1))?,
            _ => return Ok(t),
        };
        let rest = self.a.put(S::ElimNat(motive, base, step, before))?;
        let next = self.a.apply(step, &[before, rest])?;
        let next = self.a.apply(next, &args)?;
        self.a.beta(next)
    }

    /// A field of a record that a function makes, such as `mul(f, g).coeff(n)`.
    fn field_step(&mut self, t: Local) -> Result<Local> {
        let (S::Global(id, _), args) = self.a.head_args(t) else { return Ok(t) };
        let Some(&(family, _)) = self.module.observations.get(&id) else { return Ok(t) };
        let Some(f) = self.module.families.get(&family) else { return Ok(t) };
        let params = f.params.len();
        let Some(&record) = args.get(params) else { return Ok(t) };
        if f.co { return Ok(t) }
        let made = self.a.whnf(self.module, record, 0)?;
        let (S::Global(ctor, _), parts) = self.a.head_args(made) else { return Ok(t) };
        if f.constructor().ok() != Some(ctor) { return Ok(t) }
        let field = *parts.get(params + (id - family - 2) as usize).ok_or_else(|| err("ring: missing field"))?;
        let next = self.a.apply(field, &args[params + 1..])?;
        self.a.beta(next)
    }

    /// Which operation of the ring a function is.
    fn ring_field(&mut self, r: &mut Reader, f: Local) -> Result<Option<usize>> {
        if let Some(&found) = r.seen.get(&f) { return Ok(found) }
        let mut found = None;
        for (i, own) in r.operations.into_iter().enumerate() {
            if self.same(f, own)? { found = Some(i); break }
        }
        r.seen.insert(f, found);
        Ok(found)
    }

    /// For `x⁻¹`, the law of its class that `x * x⁻¹ ≈ 1`.
    pub(super) fn inverse_law(&mut self, t: Local) -> Result<Option<Typed>> {
        let t = self.a.zonk(t)?;
        let t = self.a.beta(t)?;
        let (S::Global(id, _), args) = self.a.head_args(t) else { return Ok(None) };
        let Some(&(class, _)) = self.module.observations.get(&id) else { return Ok(None) };
        let Some(f) = self.module.families.get(&class).filter(|f| f.class) else { return Ok(None) };
        let field = f.operators.iter().find(|o| o.0 == crate::declared::INVERSE).map(|o| o.1);
        if field != Some((id - class - 2) as usize) || args.len() != f.params.len() + 3 { return Ok(None) }
        let mut ty = self.neutral_type(args[f.params.len()], 0)?;
        ty = self.a.whnf(self.module, ty, 0)?;
        let (law, ty) = self.project(args[f.params.len()], ty, "mul_inv")?;
        let mut ty = ty;
        for &x in &args[f.params.len() + 1..] {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(_, rest) = self.a.get(ty) else { return Ok(None) };
            ty = self.a.sub(rest, x)?;
        }
        let law = self.a.apply(law, &args[f.params.len() + 1..])?;
        Ok(Some((law, self.a.beta(ty)?)))
    }

    /// The unknowns that are `n⁻¹` for a number `n` above zero.
    pub(super) fn numeral_inverses(&mut self, r: &mut Reader, d: usize) -> Result<Vec<(usize, i128)>> {
        let mut found = vec![];
        for i in 0..r.atoms.len() {
            let Some((_, ty)) = self.inverse_law(r.atoms[i])? else { continue };
            // `n * n⁻¹` is `n` times one unknown.
            let Some((_, x, _)) = self.sides(ty)? else { continue };
            let p = self.read_ring(r, x, d)?.1;
            let mut terms = p.terms();
            if let (Some((n, powers)), None) = (terms.next(), terms.next()) && n > 0
                && powers.iter().enumerate().all(|(j, &k)| k == u32::from(i == j)) { found.push((i, n)); }
        }
        Ok(found)
    }

    fn ring_leaf(&mut self, r: &mut Reader, x: Local) -> Result<Read> {
        let mut found = None;
        for (i, &y) in r.atoms.clone().iter().enumerate() {
            if self.same(x, y)? { found = Some(i); break }
        }
        let i = if let Some(i) = found { i } else {
            r.atoms.push(x);
            if !r.expand && let Some(law) = self.inverse_law(x)? { r.known.push(law); }
            r.atoms.len() - 1
        };
        let atom = if r.natural { let i = self.a.put(S::Lit(i as u64))?; self.ring_node("NAtom", &[i])? } else { self.ring_atom(i)? };
        Ok((atom, Poly::atom(i)))
    }

    /// The number that a constructor of `Int` was given.
    fn integer(&mut self, x: Local) -> Result<Option<i128>> {
        let x = self.a.whnf(self.module, x, 0)?;
        let (S::Global(id, _), args) = self.a.head_args(x) else { return Ok(None) };
        let [n] = args[..] else { return Ok(None) };
        let n = self.a.whnf(self.module, n, 0)?;
        let n = match self.a.get(n) { S::Lit(n) => i128::from(n), S::Zero => 0, _ => return Ok(None) };
        Ok(if Some(id) == self.ring_id("OfNat").ok() { Some(n) }
            else if Some(id) == self.ring_id("NegSucc").ok() { Some(-n - 1) } else { None })
    }

    fn ring_node(&mut self, name: &str, args: &[Local]) -> Result<Local> {
        let id = self.ring_id(name)?;
        let (f, _) = self.global(id, None)?;
        self.a.apply(f, args)
    }

    fn ring_atom(&mut self, i: usize) -> Result<Local> {
        let i = self.a.put(S::Lit(i as u64))?;
        self.ring_node("RAtom", &[i])
    }

    fn ring_number(&mut self, n: i128) -> Result<Local> {
        let (name, size) = if n < 0 { ("NegSucc", -(n + 1)) } else { ("OfNat", n) };
        let size = u64::try_from(size).map_err(|_| err("ring failed: a coefficient is too large"))?;
        let size = self.a.put(S::Lit(size))?;
        let n = self.ring_node(name, &[size])?;
        self.ring_node("RConst", &[n])
    }

    fn ring_poly(&mut self, p: &Poly) -> Result<Local> {
        let terms: Vec<_> = p.terms().map(|(c, powers)| (c, powers.to_vec())).collect();
        let mut sum = None;
        for (c, powers) in terms {
            let mut term = if c == 1 && powers.iter().any(|&n| n > 0) { None } else { Some(self.ring_number(c)?) };
            for (i, n) in powers.into_iter().enumerate() {
                for _ in 0..n {
                    let atom = self.ring_atom(i)?;
                    term = Some(match term { None => atom, Some(t) => self.ring_node("RMul", &[t, atom])? });
                }
            }
            let term = term.unwrap();
            sum = Some(match sum { None => term, Some(s) => self.ring_node("RAdd", &[s, term])? });
        }
        sum.map_or_else(|| self.ring_number(0), Ok)
    }

    fn ring_atoms(&mut self, r: &Reader) -> Result<Local> {
        let carrier = if r.natural { self.a.put(S::Nat)? } else { r.carrier };
        let level = self.carrier_level(carrier, 0)?;
        let sort = self.a.put(S::Sort(level))?;
        let mut list = self.ring_call("Nil", &[(carrier, Some(sort))])?;
        for &x in r.atoms.iter().rev() {
            list = self.ring_call("Cons", &[(carrier, Some(sort)), (x, None), (list, None)])?;
        }
        Ok(list)
    }

    /// A theorem about any commutative ring, used at this one.
    fn ring_law(&mut self, r: &Reader, name: &str, rest: &[Local]) -> Result<Local> {
        let mut args = vec![(r.carrier, None), (r.ring.0, Some(r.ring.1))];
        args.extend(rest.iter().map(|&x| (x, None)));
        self.ring_call(name, &args)
    }

    /// Call a library function. The types given for arguments fix its universes.
    fn ring_call(&mut self, name: &str, args: &[(Local, Option<Local>)]) -> Result<Local> {
        let id = self.ring_id(name)?;
        let (mut f, mut ty) = self.global(id, None)?;
        for &(x, given) in args {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err(err(format!("ring: `{name}` takes other arguments"))) };
            if let Some(given) = given { self.a.attempt(self.module, dom, given, false)?; }
            f = self.a.put(S::App(f, x))?;
            ty = self.a.sub(rest, x)?;
        }
        Ok(f)
    }

    fn ring_id(&self, name: &str) -> Result<u32> {
        HOMES.iter().find_map(|home| self.module.library(home, name)).or_else(|| self.module.known(name))
            .ok_or_else(|| err(format!("ring needs `{name}` from the library")))
    }

    fn ring_stuck(&mut self, r: &Reader, left: &Poly) -> Box<Error> {
        let mut text = String::new();
        for (c, powers) in left.terms() {
            text += match (text.is_empty(), c < 0) { (true, true) => "-", (true, false) => "", (_, true) => " - ", (_, false) => " + " };
            let mut factors = vec![];
            if c.abs() != 1 || powers.iter().all(|&n| n == 0) { factors.push(c.abs().to_string()) }
            for (i, &n) in powers.iter().enumerate() {
                for _ in 0..n {
                    let atom = self.format_local(r.atoms[i], self.ctx.len());
                    factors.push(if atom.contains(' ') { format!("({atom})") } else { atom });
                }
            }
            text += &factors.join(" * ");
        }
        err(format!("ring failed: the two sides differ by {text}"))
    }
}
