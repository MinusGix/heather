//! `ring` for a type with a [`RingLaws`] instance, such as a field with its
//! own `≈`, and `ring(h1, h2)`, which may use equations that you have.
//!
//! The library proves that a normalizer of ring expressions is right over any
//! relation with the ring laws (`std::tactic::arith::ring`). This reads the two
//! sides as such expressions and finds how the given equations combine. The
//! kernel runs the normalizer on both.
use super::*;
use crate::solve::Node as S;
use heather_k1::hash::HashMap;
use heather_k1_tactics::{Poly, combination};

const HOME: &str = "std::tactic::arith::ring";
const NAMES: &[&str] = &["RingLaws", "RingExpr", "RingPoly", "norm", "sound_rel", "sound_with_rel", "hyp_rel", "hyp_add_rel"];

/// A term and its type.
type Typed = (Local, Local);

/// The operations that the two sides are read with.
struct Reader {
    carrier: Local, ops: Local, relation: Local, laws: Typed,
    // `add`, `mul`, `inv` and `ofInt`.
    fields: [Local; 4], zero: Local, one: Local,
    atoms: Vec<Local>,
    /// Whether to look inside definitions for operations.
    unfold: bool,
    /// Which of `fields` a function is, for those seen so far.
    seen: HashMap<Local, Option<usize>>,
}

/// An expression as the library sees it, and the polynomial that it is.
type Read = (Local, Poly);

impl crate::Module {
    /// What `ring` takes from the library, for a driver that loads on demand.
    pub fn ring_names() -> impl Iterator<Item = String> {
        NAMES.iter().map(|name| format!("{HOME}::{name}"))
            .chain(["List", "Int"].map(str::to_owned))
    }
}

impl Elab<'_, '_> {
    /// `None` when there are no ring laws for this relation.
    pub(super) fn relation_ring(&mut self, expected: Local, args: &[Node<Arg>], d: usize) -> Result<Option<E>> {
        if self.module.library(HOME, "RingLaws").is_none() { return Ok(None) }
        let expected = self.a.zonk(expected)?;
        let Some((relation, left, right)) = self.sides(expected)? else { return Ok(None) };
        // Another argument or the goal may still fill in the rest.
        if self.a.unsolved(expected)? > 0 { return Err(err("tactic needs a fully resolved goal and rules")) }
        let Some(mut r) = self.reader(relation)? else { return Ok(None) };
        let failed = match self.ring_proof(&mut r, left, right, args, d)? {
            Ok(proof) => return Ok(Some(proof)),
            Err(e) => e,
        };
        // A named value is a name first. What it stands for comes second, and
        // that may be anything, so it gets only part of the steps.
        r.unfold = true;
        r.atoms.clear();
        let limit = (self.a.levels.fuel / 8).min(1 << 20);
        let kept = self.a.levels.fuel - limit;
        self.a.levels.fuel = limit;
        let second = self.tried(|el| el.ring_proof(&mut r, left, right, args, d));
        self.a.levels.fuel += kept;
        match second {
            Ok(Ok(Ok(proof))) => Ok(Some(proof)),
            _ => Err(failed),
        }
    }

    /// The inner error is for sides that differ, as far as this reading shows.
    fn ring_proof(&mut self, r: &mut Reader, left: Local, right: Local, args: &[Node<Arg>], d: usize)
        -> Result<std::result::Result<E, Box<Error>>> {
        let (a, p) = self.read_ring(r, left, d)?;
        let (b, q) = self.read_ring(r, right, d)?;
        let large = || err("ring failed: a coefficient is too large");
        let goal = p.sub(&q).ok_or_else(large)?;
        // A given equation, as two expressions, a proof and a polynomial.
        let mut given = vec![];
        for arg in args {
            let i = arg.kind.value;
            let (h, ty) = self.infer(i, d)?;
            self.resolve()?;
            let (h, ty) = (self.a.zonk(h)?, self.a.zonk(ty)?);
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
        // The numbers 0 and 1 are read as atoms, with what the laws say of them.
        for (n, value, law) in [(0, r.zero, "castZero"), (1, r.one, "castOne")] {
            let Some(i) = r.atoms.iter().position(|&x| x == value) else { continue };
            let proof = self.project(r.laws.0, r.laws.1, law)?;
            let (number, atom) = (self.ring_number(n)?, self.ring_atom(i)?);
            given.push((number, atom, proof, Poly::constant(n).sub(&Poly::atom(i)).unwrap()));
        }
        let xs = self.ring_atoms(r)?;
        let mut proof = None;
        if !goal.is_zero() {
            let polys: Vec<_> = given.iter().map(|g| g.3.clone()).collect();
            let Some(factors) = combination(&goal, &polys) else { return Ok(Err(self.ring_stuck(r, &goal))) };
            for ((x, y, h, _), c) in given.into_iter().zip(factors) {
                if c.is_zero() { continue }
                let c = self.ring_poly(&c)?;
                let zero = self.ring_law(r, "hyp_rel", &[xs, c, x, y, h.0])?;
                let difference = self.ring_node("RSub", &[x, y])?;
                let term = self.ring_node("RMul", &[c, difference])?;
                proof = Some(match proof {
                    None => (term, zero),
                    Some((before, sum)) => (self.ring_node("RAdd", &[before, term])?,
                        self.ring_law(r, "hyp_add_rel", &[xs, before, term, sum, zero])?),
                });
            }
        }
        let left = if proof.is_some() { self.ring_node("RSub", &[a, b])? } else { a };
        let normal = self.ring_node("norm", &[left])?;
        let ty = self.ring_node("RingPoly", &[])?;
        let refl = self.a.put(S::Refl(ty, normal))?;
        let term = match proof {
            None => self.ring_law(r, "sound_rel", &[xs, a, b, refl])?,
            Some((d, h)) => self.ring_law(r, "sound_with_rel", &[xs, a, b, d, h, refl])?,
        };
        self.kernel_term(term).map(Ok)
    }

    /// The relation and the two sides of `x ≈ y` or `x = y`.
    fn sides(&mut self, goal: Local) -> Result<Option<(Local, Local, Local)>> {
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

    fn same(&mut self, x: Local, y: Local) -> Result<bool> {
        match self.a.attempt(self.module, x, y, false) {
            Ok(()) => Ok(true),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(false),
        }
    }

    fn reader(&mut self, relation: Local) -> Result<Option<Reader>> {
        let id = self.module.library(HOME, "RingLaws").unwrap();
        let mark = self.a.mark();
        let (mut ty, mut kind) = self.global(id, None)?;
        let mut holes = vec![];
        for given in [None, None, Some(relation)] {
            kind = self.a.whnf(self.module, kind, 0)?;
            let S::Pi(dom, rest) = self.a.get(kind) else { return Err(err("ring laws arity")) };
            let arg = match given { Some(x) => x, None => self.a.fresh(self.ctx, dom)? };
            holes.push((arg, dom));
            ty = self.a.put(S::App(ty, arg))?;
            kind = self.a.sub(rest, arg)?;
        }
        let value = match self.algebra_instance(ty) {
            Ok(value) => value,
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => { self.a.rollback(mark); return Ok(None) }
        };
        let (carrier, ops, ops_ty) = (self.a.zonk(holes[0].0)?, self.a.zonk(holes[1].0)?, self.a.zonk(holes[1].1)?);
        let ty = self.a.zonk(ty)?;
        let mut field = |name| -> Result<Local> {
            let (x, _) = self.project(ops, ops_ty, name)?;
            self.a.whnf(self.module, x, 0)
        };
        let fields = [field("add")?, field("mul")?, field("inv")?, field("ofInt")?];
        let (zero, one) = (field("zero")?, field("one")?);
        Ok(Some(Reader { carrier, ops, relation, laws: (value, ty), fields, zero, one, atoms: vec![], unfold: false, seen: HashMap::default() }))
    }

    /// Read a term as a ring expression.
    fn read_ring(&mut self, r: &mut Reader, x: Local, d: usize) -> Result<Read> {
        self.a.tick(d)?;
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
                match self.ring_field(r, f)? {
                    Some(2) => {
                        let (a, p) = self.read_ring(r, y, d + 1)?;
                        return Ok((self.ring_node("RNeg", &[a])?, Poly::default().sub(&p).ok_or_else(large)?))
                    }
                    Some(3) if let Some(n) = self.integer(y)? => return Ok((self.ring_number(n)?, Poly::constant(n))),
                    _ => {}
                }
            }
            let own = matches!(self.a.head_args(t).0, S::Global(id, _)
                if self.module.declared_name(id).is_some_and(|name| matches!(name, "Ring::sub" | "Ring::neg")));
            if !r.unfold && !own { break }
            let next = self.a.unfold(self.module, t)?;
            if next == t { break }
            t = next;
        }
        for number in [r.zero, r.one] {
            if self.same(t, number)? { return self.ring_leaf(r, number) }
        }
        self.ring_leaf(r, x)
    }

    /// Which operation of the ring a function is.
    fn ring_field(&mut self, r: &mut Reader, f: Local) -> Result<Option<usize>> {
        if let Some(&found) = r.seen.get(&f) { return Ok(found) }
        let mut found = None;
        for (i, own) in r.fields.into_iter().enumerate() {
            if self.same(f, own)? { found = Some(i); break }
        }
        r.seen.insert(f, found);
        Ok(found)
    }

    fn ring_leaf(&mut self, r: &mut Reader, x: Local) -> Result<Read> {
        let mut found = None;
        for (i, &y) in r.atoms.clone().iter().enumerate() {
            if self.same(x, y)? { found = Some(i); break }
        }
        let i = found.unwrap_or_else(|| { r.atoms.push(x); r.atoms.len() - 1 });
        Ok((self.ring_atom(i)?, Poly::atom(i)))
    }

    /// The number that a constructor of `Int` was given.
    fn integer(&mut self, x: Local) -> Result<Option<i128>> {
        let x = self.a.whnf(self.module, x, 0)?;
        let (S::Global(id, _), args) = self.a.head_args(x) else { return Ok(None) };
        let [n] = args[..] else { return Ok(None) };
        let n = self.a.whnf(self.module, n, 0)?;
        let n = match self.a.get(n) { S::Lit(n) => i128::from(n), S::Zero => 0, _ => return Ok(None) };
        Ok(if Some(id) == self.module.known("OfNat") { Some(n) }
            else if Some(id) == self.module.known("NegSucc") { Some(-n - 1) } else { None })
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
        let level = self.carrier_level(r.carrier, 0)?;
        let sort = self.a.put(S::Sort(level))?;
        let mut list = self.ring_call("Nil", &[(r.carrier, Some(sort))])?;
        for &x in r.atoms.iter().rev() {
            list = self.ring_call("Cons", &[(r.carrier, Some(sort)), (x, None), (list, None)])?;
        }
        Ok(list)
    }

    /// A theorem about any relation with the ring laws, used at this one.
    fn ring_law(&mut self, r: &Reader, name: &str, rest: &[Local]) -> Result<Local> {
        let mut args = vec![(r.carrier, None), (r.ops, None), (r.relation, None), (r.laws.0, Some(r.laws.1))];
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
        self.module.library(HOME, name).or_else(|| self.module.known(name))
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
