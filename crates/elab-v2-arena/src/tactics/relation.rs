//! `ring` for a type with a `CommRing` instance, such as a field with its own
//! `≈`, and `ring(h1, h2)`, which may use equations that you have.
//!
//! The library proves that a normalizer of ring expressions is right in any
//! commutative ring (`std::tactic::arith::ring`). This reads the two sides as
//! such expressions and finds how the given equations combine. The kernel runs
//! the normalizer on both.
//!
//! How a term is read is said by the instances of `RingExpr::Reads`. ℕ has no `-`,
//! and has `NatExpr::Reads`. An equation there is read as one about the same numbers
//! in `Int`, and the library proves that this is enough.
use super::*;
use crate::solve::Node as S;
use heather_k1::hash::HashMap;
use super::reading::{Done, Reading};
use heather_k1_tactics::{Poly, combination};

const HOME: &str = "std::tactic::arith::ring";
const NAT: &str = "std::num::nat";
/// Where the names that `ring` uses are declared. A proof doesn't have to
/// import them, or to have them mean the same thing.
const HOMES: [&str; 4] = [HOME, "std::data::list::core", "std::num::int::core", NAT];
/// The class of the rings that `ring` works for.
const CLASS: (&str, &str) = ("std::algebra::ring::classes", "CommRing");
const NAMES: &[&str] = &["RingExpr", "RingPoly", "RingExpr::norm", "RingExpr::reads_unknown", "RingExpr::same_of_norm", "RingExpr::same_with",
    "RingExpr::zero_of_same", "RingExpr::zero_add_zero", "RingExpr::Reads", "RingExpr::read_same", "RingExpr::same_of_reads",
    "NatExpr", "NatExpr::to_ring", "NatExpr::all_to_int", "NatExpr::integers", "NatExpr::same_of_int", "NatExpr::int_of_same",
    "NatExpr::Reads", "NatExpr::read_same", "NatExpr::same_of_reads"];
const OF_INT: (&str, &str) = ("std::algebra::ring::integers", "Ring::of_int");

/// A term and its type.
type Typed = (Local, Local);

/// A ring, and what is known about the terms seen so far.
pub(super) struct Reader {
    carrier: Local, ring: Typed, relation: Local,
    /// The type of the carrier.
    sort: Local,
    /// Whether the terms are natural numbers, and `carrier` is `Int`.
    natural: bool,
    /// How a term is read as an expression.
    reading: Reading,
    /// The constructors of the expressions, in the order of [PARTS] or [NATURAL_PARTS].
    parts: Vec<u32>,
    polys: HashMap<Local, Poly>,
}

const PARTS: &[&str] = &["RAtom", "RConst", "RAdd", "RMul", "RSub", "RNeg"];
const NATURAL_PARTS: &[&str] = &["NAtom", "NConst", "NAdd", "NMul"];

impl Reader {
    pub(super) fn unfolds(&self) -> bool { self.reading.unfold }
    pub(super) fn unknown(&self, i: usize) -> Local { self.reading.unknowns[i] }
    pub(super) fn cache_len(&self) -> usize { self.reading.cache_len() }

    /// Forget all that was read, so that its terms can be taken back.
    pub(super) fn forget(&mut self) {
        self.reading.forget();
        self.polys.clear();
    }

    /// Read anew, and look inside of definitions or not.
    pub(super) fn start_over(&mut self, unfold: bool) {
        self.forget();
        self.reading.unfold = unfold;
    }
}

/// A term as an expression that the library knows, and the polynomial that it is.
#[derive(Clone)]
pub(super) struct Read { term: Local, done: Done, pub poly: Poly }

impl crate::Module {
    /// What `ring` takes from the library, for a driver that loads on demand.
    pub fn ring_names() -> impl Iterator<Item = String> {
        NAMES.iter().map(|name| format!("{HOME}::{name}"))
            .chain([CLASS, OF_INT].map(|(home, name)| format!("{home}::{name}")))
            .chain(["std::data::list::core::List", "std::num::int::core::Int"].map(str::to_owned))
    }
}

impl Elab<'_, '_> {
    /// Whether an import declares what `ring` rests on. Every reading needs this instance.
    pub(super) fn has_ring(&self) -> bool { self.module.library(HOME, "RingExpr::reads_unknown").is_some_and(|id| self.module.knows(id)) }

    /// `None` when no ring has this relation.
    pub(super) fn relation_ring(&mut self, expected: Local, args: &[Node<Arg>], d: usize) -> Result<Option<E>> {
        if !self.has_ring() { return Ok(None) }
        // In the arm of a match, the goal is still to be read at the pattern.
        let expected = self.a.beta(expected)?;
        // Another argument or the goal may still fill in the rest.
        if self.a.unsolved(expected)? > 0 { return Err(err(crate::solve::OPEN)) }
        let mut goal = expected;
        let (mut r, left, right) = loop {
            if let Some((relation, left, right)) = self.sides(goal)?
                && let Some(r) = self.reader(relation)?
            {
                break (r, left, right);
            }
            let next = self.a.whnf(self.module, goal, d)?;
            if next == goal { return Ok(None) }
            goal = next;
        };
        let failed = match self.ring_proof(&mut r, left, right, args, d)? {
            Ok(proof) => return Ok(Some(proof)),
            Err(e) => e,
        };
        match self.unfolding(&mut r, |el, r| el.ring_proof(r, left, right, args, d)?) {
            Some(proof) => Ok(Some(proof)),
            None => {
                // Explicit `Rat::mk(...)` literals are cross-multiplied by `rat_ring`.
                if args.is_empty() && self.explicit_rat(expected) {
                    return Ok(None);
                }
                Err(failed)
            }
        }
    }

    /// A named value is a name first. What it stands for comes second, and
    /// that may be anything, so it gets only part of the steps.
    pub(super) fn unfolding<T>(&mut self, r: &mut Reader, f: impl FnOnce(&mut Self, &mut Reader) -> Result<T>) -> Option<T> {
        let limit = (self.a.levels.fuel / 8).min(1 << 20);
        r.start_over(true);
        let second = self.tried_bounded(limit, |el| f(el, r));
        r.forget();
        second.ok()?.ok()
    }

    /// The inner error is for sides that differ, as far as this reading shows.
    fn ring_proof(&mut self, r: &mut Reader, left: Local, right: Local, args: &[Node<Arg>], d: usize)
        -> Result<std::result::Result<E, Box<Error>>> {
        Ok(match self.ring_term(r, left, right, args, d)? { Ok(term) => Ok(self.kernel_term(term)?), Err(e) => Err(e) })
    }

    pub(super) fn ring_term(&mut self, r: &mut Reader, left: Local, right: Local, args: &[Node<Arg>], d: usize)
        -> Result<std::result::Result<Local, Box<Error>>> {
        let (a, b) = (self.read_ring(r, left, d)?, self.read_ring(r, right, d)?);
        let large = || err("ring failed: a coefficient is too large");
        let goal = a.poly.sub(&b.poly).ok_or_else(large)?;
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
            let (x, y) = (self.read_ring(r, x, d)?, self.read_ring(r, y, d)?);
            let difference = x.poly.sub(&y.poly).ok_or_else(large)?;
            given.push((x, y, h, difference));
        }
        // `x * x⁻¹ ≈ 1` for each inverse. Reading one can find more of them.
        let mut next = 0;
        while !goal.is_zero() && let Some(&x) = r.reading.unknowns.get(next) {
            next += 1;
            let Some((h, ty)) = self.inverse_law(x)? else { continue };
            let Some((_, x, y)) = self.sides(ty)? else { return Err(err("ring laws arity")) };
            let (x, y) = (self.read_ring(r, x, d)?, self.read_ring(r, y, d)?);
            let difference = x.poly.sub(&y.poly).ok_or_else(large)?;
            given.push((x, y, h, difference));
        }
        let atoms = self.ring_atoms(r)?;
        let xs = if r.natural { self.ring_node("NatExpr::all_to_int", &[atoms])? } else { atoms };
        let mut proof = None;
        if !goal.is_zero() {
            let polys: Vec<_> = given.iter().map(|g| g.3.clone()).collect();
            let Some(factors) = combination(&goal, &polys) else { return Ok(Err(self.ring_stuck(r, &goal))) };
            for ((x, y, h, _), c) in given.into_iter().zip(factors) {
                if c.is_zero() { continue }
                let mut h = self.by_reading(r, "read_same", atoms, [&x, &y], h)?;
                if r.natural { h = self.ring_node("NatExpr::int_of_same", &[atoms, x.done.data, y.done.data, h])?; }
                let (x, y) = (self.in_ring(r, &x)?, self.in_ring(r, &y)?);
                let c = self.ring_poly(&c)?;
                let zero = self.ring_law(r, "RingExpr::zero_of_same", &[xs, c, x, y, h])?;
                let difference = self.ring_node("RSub", &[x, y])?;
                let term = self.ring_node("RMul", &[c, difference])?;
                proof = Some(match proof {
                    None => (term, zero),
                    Some((before, sum)) => (self.ring_node("RAdd", &[before, term])?,
                        self.ring_law(r, "RingExpr::zero_add_zero", &[xs, before, term, sum, zero])?),
                });
            }
        }
        let (x, y) = (self.in_ring(r, &a)?, self.in_ring(r, &b)?);
        let left = if proof.is_some() { self.ring_node("RSub", &[x, y])? } else { x };
        let normal = self.ring_node("RingExpr::norm", &[left])?;
        let ty = self.ring_node("RingPoly", &[])?;
        let refl = self.a.put(S::Refl(ty, normal))?;
        let mut same = match proof {
            None => self.ring_law(r, "RingExpr::same_of_norm", &[xs, x, y, refl])?,
            Some((d, h)) => self.ring_law(r, "RingExpr::same_with", &[xs, x, y, d, h, refl])?,
        };
        if r.natural { same = self.ring_node("NatExpr::same_of_int", &[atoms, a.done.data, b.done.data, same])?; }
        self.by_reading(r, "same_of_reads", atoms, [&a, &b], same).map(Ok)
    }

    /// What was read, as an expression in a ring.
    fn in_ring(&mut self, r: &Reader, x: &Read) -> Result<Local> {
        if r.natural { self.ring_node("NatExpr::to_ring", &[x.done.data]) } else { Ok(x.done.data) }
    }

    /// Go from an equation of two terms to that of what they were read as, or back.
    fn by_reading(&mut self, r: &Reader, law: &str, atoms: Local, sides: [&Read; 2], h: Local) -> Result<Local> {
        if sides.iter().all(|x| x.done.computes) { return Ok(h) }
        let mut args = vec![atoms];
        args.extend(sides.iter().map(|x| x.term));
        for x in sides { args.push(self.instance_of(&r.reading, x.done, atoms)?); }
        for x in sides { args.push(x.done.data); }
        let ty = self.ring_node(if r.natural { "NatExpr" } else { "RingExpr" }, &[])?;
        for x in sides { args.push(self.a.put(S::Refl(ty, x.done.data))?); }
        args.push(h);
        if r.natural { self.ring_node(&format!("NatExpr::{law}"), &args) } else { self.ring_law(r, &format!("RingExpr::{law}"), &args) }
    }

    /// The relation and the two sides of `x ≈ y` or `x = y`.
    pub(crate) fn sides(&mut self, goal: Local) -> Result<Option<(Local, Local, Local)>> {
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
    pub(crate) fn related_type(&mut self, relation: Local) -> Result<Option<Local>> {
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
        let level = self.carrier_level(carrier, 0)?;
        let sort = self.a.put(S::Sort(level))?;
        let class = if natural { self.ring_node("NatExpr::Reads", &[])? } else {
            self.ring_call("RingExpr::Reads", &[(carrier, Some(sort)), (ring.0, Some(ring.1))])?
        };
        let class = self.a.zonk(class)?;
        let reading = self.ways_to_read(class)?;
        let parts = if natural { NATURAL_PARTS } else { PARTS }.iter().map(|name| self.ring_id(name)).collect::<Result<_>>()?;
        Ok(Some(Reader { carrier, ring, relation, sort, natural, reading, parts, polys: HashMap::default() }))
    }

    /// Read a term as a ring expression.
    pub(super) fn read_ring(&mut self, r: &mut Reader, x: Local, d: usize) -> Result<Read> {
        let done = self.read_term(&mut r.reading, x, d)?;
        let poly = self.poly_of(r, done.data, d)?;
        Ok(Read { term: x, done, poly })
    }

    /// The polynomial that an expression is.
    fn poly_of(&mut self, r: &mut Reader, x: Local, d: usize) -> Result<Poly> {
        if let Some(p) = r.polys.get(&x) { return Ok(p.clone()) }
        self.a.tick(d)?;
        let strange = || err("ring: an instance has data that isn't written out");
        let (S::Global(id, _), args) = self.a.head_args(x) else { return Err(strange()) };
        let part = r.parts.iter().position(|&p| p == id).ok_or_else(strange)?;
        let p = match (part, &args[..]) {
            (0, &[i]) => match self.a.get(i) { S::Lit(i) => Poly::atom(i as usize), S::Zero => Poly::atom(0), _ => return Err(strange()) },
            (1, &[n]) => Poly::constant(if r.natural { self.count(n)? } else { self.integer(n)? }.ok_or_else(strange)?),
            (_, args) => {
                let mut sides = vec![];
                for &x in args { sides.push(self.poly_of(r, x, d + 1)?); }
                match (part, &sides[..]) {
                    (2, [p, q]) => p.add(q),
                    (3, [p, q]) => p.mul(q),
                    (4, [p, q]) => p.sub(q),
                    (5, [p]) => Poly::default().sub(p),
                    _ => return Err(strange()),
                }.ok_or_else(|| err("ring failed: a coefficient is too large"))?
            }
        };
        r.polys.insert(x, p.clone());
        Ok(p)
    }

    fn count(&mut self, n: Local) -> Result<Option<i128>> {
        let n = self.a.whnf(self.module, n, 0)?;
        Ok(match self.a.get(n) { S::Lit(n) => Some(n.into()), S::Zero => Some(0), S::Succ(n) => self.count(n)?.map(|n| n + 1), _ => None })
    }

    /// A recursion on a number, such as `x^(n + 1)`, taken one step further.
    pub(super) fn recursion_step(&mut self, t: Local) -> Result<Local> {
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
    pub(super) fn field_step(&mut self, t: Local) -> Result<Local> {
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

    /// For `x⁻¹`, the argument `x` and the law of its class that `x * x⁻¹ ≈ 1`.
    fn inverse_parts(&mut self, t: Local) -> Result<Option<(Local, Typed)>> {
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
        Ok(Some((args[f.params.len() + 1], (law, self.a.beta(ty)?))))
    }

    /// For `x⁻¹`, the law of its class that `x * x⁻¹ ≈ 1`.
    pub(super) fn inverse_law(&mut self, t: Local) -> Result<Option<Typed>> {
        Ok(self.inverse_parts(t)?.map(|(_, law)| law))
    }

    /// Map each unknown `x⁻¹` to the first unknown with a ring-equal argument,
    /// so `linarith` treats inverses with different non-zero proofs as one.
    pub(super) fn inverse_aliases(&mut self, r: &mut Reader, d: usize) -> Result<Vec<usize>> {
        let mut inverses = vec![];
        let mut i = 0;
        while i < r.reading.unknowns.len() {
            let term = r.reading.unknowns[i];
            if let Some((arg, (_, ty))) = self.inverse_parts(term)?
                && let Some((rel, _, _)) = self.sides(ty)?
                && self.same(rel, r.relation)?
            {
                inverses.push((i, self.read_ring(r, arg, d)?.poly));
            }
            i += 1;
        }
        let mut alias: Vec<usize> = (0..r.reading.unknowns.len()).collect();
        if inverses.len() < 2 { return Ok(alias) }
        loop {
            let mut changed = false;
            for &(i, ref p) in &inverses {
                let Some(key) = remap_atoms(p, &alias) else { continue };
                for &(j, ref q) in &inverses {
                    if j >= i { break }
                    if alias[j] == j && remap_atoms(q, &alias).as_ref() == Some(&key) && alias[i] != j {
                        alias[i] = j;
                        changed = true;
                        break;
                    }
                }
            }
            if !changed { break }
        }
        Ok(alias)
    }

    /// The unknowns that are `n⁻¹` for a number `n` above zero.
    pub(super) fn numeral_inverses(&mut self, r: &mut Reader, d: usize) -> Result<Vec<(usize, i128)>> {
        let mut found = vec![];
        for i in 0..r.reading.unknowns.len() {
            let Some((_, ty)) = self.inverse_law(r.reading.unknowns[i])? else { continue };
            // `n * n⁻¹` is `n` times one unknown.
            let Some((_, x, _)) = self.sides(ty)? else { continue };
            let p = self.read_ring(r, x, d)?.poly;
            let mut terms = p.terms();
            if let (Some((n, powers)), None) = (terms.next(), terms.next()) && n > 0
                && powers.iter().enumerate().all(|(j, &k)| k == u32::from(i == j)) { found.push((i, n)); }
        }
        Ok(found)
    }

    /// The number that a constructor of `Int` was given.
    fn integer(&mut self, x: Local) -> Result<Option<i128>> {
        let x = self.a.whnf(self.module, x, 0)?;
        let (S::Global(id, _), args) = self.a.head_args(x) else { return Ok(None) };
        let [n] = args[..] else { return Ok(None) };
        let Some(n) = self.count(n)? else { return Ok(None) };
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
        for &x in r.reading.unknowns.iter().rev() {
            list = self.ring_call("Cons", &[(carrier, Some(sort)), (x, None), (list, None)])?;
        }
        Ok(list)
    }

    /// A theorem about any commutative ring, used at this one.
    fn ring_law(&mut self, r: &Reader, name: &str, rest: &[Local]) -> Result<Local> {
        let mut args = vec![(r.carrier, Some(r.sort)), (r.ring.0, Some(r.ring.1))];
        args.extend(rest.iter().map(|&x| (x, None)));
        self.ring_call(name, &args)
    }

    /// Call a library function. The types given for the first arguments fix its universes.
    fn ring_call(&mut self, name: &str, args: &[(Local, Option<Local>)]) -> Result<Local> {
        let id = self.ring_id(name)?;
        let (f, mut ty) = self.global(id, None)?;
        for &(x, given) in args {
            let Some(given) = given else { break };
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err(err(format!("ring: `{name}` takes other arguments"))) };
            self.a.attempt(self.module, dom, given, false)?;
            ty = self.a.sub(rest, x)?;
        }
        let args: Vec<_> = args.iter().map(|x| x.0).collect();
        self.a.apply(f, &args)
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
                    let atom = self.format_local(r.reading.unknowns[i], self.ctx.len());
                    factors.push(super::say::beside(atom));
                }
            }
            text += &factors.join(" * ");
        }
        err(format!("ring failed: the two sides differ by {text}"))
    }
}

/// Replace each unknown `i` in `p` with `alias[i]`.
pub(super) fn remap_atoms(p: &Poly, alias: &[usize]) -> Option<Poly> {
    let mut sum = Poly::default();
    for (c, powers) in p.terms() {
        let mut term = Poly::constant(c);
        for (i, &k) in powers.iter().enumerate() {
            let target = alias.get(i).copied().unwrap_or(i);
            for _ in 0..k { term = term.mul(&Poly::atom(target))?; }
        }
        sum = sum.add(&term)?;
    }
    Some(sum)
}
