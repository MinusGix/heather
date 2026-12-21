//! K1 declaration checking. The checked prefix belongs to its arena and is never
//! serialized by expression snapshots. Fuel includes open-node rewrites
//! and canonical level traversal.
use super::*;
use ExprId as E;
use k1::LevelExpr as L;
#[path = "nominal.rs"]
mod nominal;
pub use nominal::*;
#[path = "reduce.rs"]
mod reduce;
#[path = "scratch.rs"]
mod scratch;
#[path = "value.rs"]
mod value;
#[path = "judge.rs"]
mod judge;

#[derive(Clone, Copy, Debug)]
pub enum Decl {
    Axiom(E),
    Def(E, E),
    Theorem(E, E),
}
pub(super) struct Entry {
    params: u16,
    ty: E,
    body: Option<E>,
}

impl Arena {
    fn checker(&mut self, params: u16, fuel: Fuel) -> Checker<'_> {
        Checker {
            substitutions: Vec::new(),
            base: self.prefix.len(),
            nat_types: self.nat_types,
            ctx: std::mem::take(&mut self.context),
            db: self,
            params,
            f: Meter { fuel, spent: 0 },
            vm: value::Values::new(),
        }
    }
    /// Publish only after checking both type and body. Only Def unfolds.
    pub fn add(&mut self, params: u16, decl: Decl, fuel: u64) -> Result<u32> {
        self.add_metered(params, decl, &mut Fuel::new(fuel))
    }

    pub(super) fn add_metered(&mut self, params: u16, decl: Decl, fuel: &mut Fuel) -> Result<u32> {
        let id = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        id.checked_add(1).ok_or(Error::Overflow)?;
        let ty = match decl {
            Decl::Axiom(t) | Decl::Def(t, _) | Decl::Theorem(t, _) => t,
        };
        self.validate_ids(&[ty])?;
        if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
            self.validate_ids(&[b])?;
        }
        self.transaction_metered(params, fuel, |c| {
            c.sort_id(ty)?;
            let mut body = None;
            if let Decl::Def(_, b) | Decl::Theorem(_, b) = decl {
                c.check(b, ty)?;
                if matches!(decl, Decl::Def(..)) {
                    body = Some(b)
                }
            }
            c.db.prefix.push(Entry { params, ty, body });
            Ok(id)
        })
    }
    /// Checked weak-head reduction. Export before releasing scratch nodes.
    pub fn whnf(&mut self, params: u16, e: E, fuel: u64) -> Result<k1::Expr> {
        self.whnf_in(params, &[], e, fuel)
    }

    /// As in k1, check each local domain in its outermost-first prefix.
    pub fn whnf_in(&mut self, params: u16, ctx: &[E], e: E, fuel: u64) -> Result<k1::Expr> {
        self.validate_ids(&[e])?;
        self.transaction(params, fuel, |c| {
            for &dom in ctx {
                c.db.validate_ids(&[dom])?;
                c.sort_id(dom)?;
                c.ctx.push(dom);
            }
            if c.db.lazy {
                c.sync()?;
                c.infer_value(e)?;
                let e = c.delay(e, c.vm.env())?;
                let head = c.force(e)?;
                let head = c.quote(head)?;
                return c.db.export(head);
            }
            c.infer(e)?;
            let head = c.whnf(e)?;
            c.db.export(head)
        })
    }
    /// Temporary: the verdict on a definition, publishing nothing.
    pub(super) fn verdict(&mut self, params: u16, ty: E, body: E, fuel: u64) -> Option<Error> {
        self.transaction(params, fuel, |c| { c.sort_id(ty)?; c.check(body, ty) }).err()
    }

    /// Infer both terms before comparing at their common type.
    pub fn def_eq(&mut self, params: u16, a: E, b: E, fuel: u64) -> Result<bool> {
        self.validate_ids(&[a, b])?;
        self.transaction(params, fuel, |c| {
            if c.db.lazy {
                let ty = c.infer_value(a)?;
                c.check_value(b, ty)?;
                let (a, b) = (c.delay(a, c.vm.env())?, c.delay(b, c.vm.env())?);
                return c.same_term(a, b, ty);
            }
            let ty = c.infer(a)?;
            c.check(b, ty)?;
            c.equal(a, b, ty)
        })
    }
}

// Fuel intentionally has no public balance accessor. Count successful
// charges so cache hits can pay exactly what a miss paid.
struct Meter {
    fuel: Fuel,
    spent: u64,
}
impl Charge for Meter {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.fuel.charge(n)?;
        self.spent += n as u64;
        Ok(())
    }
}
impl Meter {
    fn enter(&mut self) -> Result<()> { self.fuel.enter() }
    fn leave(&mut self) { self.fuel.leave() }
}

struct Checker<'a> {
    // Direct-mapped and transaction-local. Both inputs are exact syntax IDs,
    // independent of telescope and prefix. No entry outlives scratch rollback.
    substitutions: Vec<Option<(E, E, E, usize)>>,
    base: usize,
    nat_types: Option<(E, E)>,
    db: &'a mut Arena,
    params: u16,
    f: Meter,
    ctx: Vec<E>,
    vm: value::Values,
}
impl Checker<'_> {
    fn under<T>(&mut self, dom: E, k: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.ctx.push(dom);
        let r = k(self);
        self.ctx.pop();
        r
    }
    fn head(&mut self, e: E) -> Result<E> {
        let t = self.infer(e)?;
        self.whnf(t)
    }
    fn expect(&self, e: E, tag: Tag) -> Result<[E; 4]> {
        let n = self.db.node(e);
        if n.tag != tag {
            return Err(Error::Mismatch);
        }
        Ok(n.operands.map(E))
    }
    fn sort_id(&mut self, e: E) -> Result<LevelId> {
        if self.db.lazy { return self.sort_value(e); }
        let t = self.head(e)?;
        let [E(l), ..] = self.expect(t, Sort)?;
        Ok(LevelId(l))
    }
    fn sort(&mut self, e: E) -> Result<L> {
        let id = self.sort_id(e)?;
        self.db.level_ref(id.0, &mut self.f).cloned()
    }
    fn check(&mut self, e: E, t: E) -> Result<()> {
        if self.db.lazy { return self.check_term(e, t); }
        let got = self.infer(e)?;
        if self.rigid(got, t)? {
            Ok(())
        } else {
            Err(Error::Mismatch)
        }
    }
    fn fresh_app(&mut self, m: E) -> Result<E> {
        let f = self.lift(m, 1)?;
        let x = self.db.var(0)?;
        self.db.make(App, &[f, x])
    }
    fn family(&mut self, m: E, t: E) -> Result<()> {
        let app = self.fresh_app(m)?;
        self.under(t, |c| c.sort_id(app))?;
        Ok(())
    }
    fn infer(&mut self, e: E) -> Result<E> {
        self.f.tick()?;
        // Only closed judgments are independent of the local telescope.
        let n = self.db.node(e);
        let cache = n.loose_bvars == 0 && n.tag.arity() > 0;
        if cache && let Some(&ty) = self.db.inferred.get(&e) {
            return Ok(ty);
        }
        self.f.enter()?;
        let ty = self.infer_inner(n)?;
        self.f.leave();
        if cache {
            self.db.inferred.insert(e, ty);
        }
        Ok(ty)
    }
    fn infer_inner(&mut self, n: Node) -> Result<E> {
        let [a, b, c, d] = n.operands.map(E);
        Ok(match n.tag {
            Var => {
                let i = a.0;
                let t = *self
                    .ctx
                    .iter()
                    .rev()
                    .nth(i as usize)
                    .ok_or(Error::Unbound(i))?;
                self.lift(t, i + 1)?
            }
            Const => self.constant(n, false)?.ok_or(Error::Unknown(a.0))?,
            Sort | Unit | Empty | SEmpty | Triv => {
                let l = Self::level(self.db, self.params, a.0, &mut self.f)?;
                match n.tag {
                    Sort => self.universe(l.succ()?)?,
                    Triv => self.db.push(Unit, n.operands, &[])?,
                    _ => self.db.at_level(Sort, LevelId(a.0))?,
                }
            }
            Pi | Sigma => {
                let l = self.sort(a)?;
                let r = self.under(a, |k| k.sort(b))?;
                self.universe(l.max(&r))?
            }
            Lam => {
                self.sort_id(a)?;
                let t = self.under(a, |k| k.infer(b))?;
                self.db.make(Pi, &[a, t])?
            }
            App => {
                let t = self.head(a)?;
                let [dom, cod, ..] = self.expect(t, Pi)?;
                self.check(b, dom)?;
                self.sub(cod, b)?
            }
            Pair => {
                self.sort_id(a)?;
                let t = self.whnf(a)?;
                let [dom, cod, ..] = self.expect(t, Sigma)?;
                self.check(b, dom)?;
                let u = self.sub(cod, b)?;
                self.check(c, u)?;
                a
            }
            Fst | Snd => {
                let t = self.head(a)?;
                let [dom, cod, ..] = self.expect(t, Sigma)?;
                if n.tag == Fst {
                    dom
                } else {
                    let x = self.db.make(Fst, &[a])?;
                    self.sub(cod, x)?
                }
            }
            ElimEmpty | ElimSEmpty => {
                let t = self.head(b)?;
                self.expect(t, if n.tag == ElimEmpty { Empty } else { SEmpty })?;
                self.family(a, t)?;
                self.db.make(App, &[a, b])?
            }
            Id | SEq => {
                let l = self.sort(a)?;
                self.check(b, a)?;
                self.check(c, a)?;
                self.universe(l)?
            }
            Refl | SRefl => {
                self.sort_id(a)?;
                self.check(b, a)?;
                self.db
                    .make(if n.tag == Refl { Id } else { SEq }, &[a, b, b])?
            }
            J => {
                let ty = self.head(c)?;
                let [t, x, y, _] = self.expect(ty, Id)?;
                // Both endpoint and path must vary, even for a loop.
                self.under(t, |k| {
                    let u = k.lift(t, 1)?;
                    let z = k.lift(x, 1)?;
                    let v = k.db.var(0)?;
                    let path = k.db.make(Id, &[u, z, v])?;
                    let m = k.fresh_app(a)?;
                    k.family(m, path)
                })?;
                let r = self.db.make(Refl, &[t, x])?;
                let base = self.apps(a, x, r)?;
                self.check(b, base)?;
                self.apps(a, y, c)?
            }
            Squash => {
                let l = self.sort(a)?;
                self.universe(l)?
            }
            MkSquash => {
                self.sort_id(a)?;
                self.check(b, a)?;
                self.db.make(Squash, &[a])?
            }
            ElimSquash => {
                let ty = self.head(c)?;
                let [t, ..] = self.expect(ty, Squash)?;
                self.family(a, ty)?;
                let u = self.lift(t, 1)?;
                let x = self.db.var(0)?;
                let packed = self.db.make(MkSquash, &[u, x])?;
                let m = self.lift(a, 1)?;
                let cod = self.squashed_app(m, packed)?;
                let branch = self.db.make(Pi, &[t, cod])?;
                self.check(b, branch)?;
                self.squashed_app(a, c)?
            }
            UnsquashEmpty => {
                let ty = self.head(a)?;
                let [t, ..] = self.expect(ty, Squash)?;
                let u = self.whnf(t)?;
                self.expect(u, Empty)?;
                u
            }
            Nat => self.nat_types()?.1,
            Zero | NatLit => self.nat_types()?.0,
            Succ => {
                let t = self.nat_types()?.0;
                self.check(a, t)?;
                t
            }
            ElimNat => {
                let t = self.nat_types()?.0;
                self.family(a, t)?;
                let zero = self.db.make(Zero, &[])?;
                let base = self.db.make(App, &[a, zero])?;
                self.check(b, base)?;
                let ih = self.fresh_app(a)?;
                let m = self.lift(a, 2)?;
                let v = self.db.var(1)?;
                let next = self.db.make(Succ, &[v])?;
                let cod = self.db.make(App, &[m, next])?;
                let step = self.db.make(Pi, &[ih, cod])?;
                let ty = self.db.make(Pi, &[t, step])?;
                self.check(c, ty)?;
                self.check(d, t)?;
                self.db.make(App, &[a, d])?
            }
        })
    }
    fn apps(&mut self, f: E, x: E, y: E) -> Result<E> {
        let fx = self.db.make(App, &[f, x])?;
        self.db.make(App, &[fx, y])
    }
    fn squashed_app(&mut self, f: E, x: E) -> Result<E> {
        let fx = self.db.make(App, &[f, x])?;
        self.db.make(Squash, &[fx])
    }
    fn equal(&mut self, x: E, y: E, ty: E) -> Result<bool> {
        self.f.enter()?;
        self.f.tick()?;
        let r = if self.same_atom(x, y) {
            true
        } else {
            let t = self.whnf(ty)?;
            let n = self.db.node(t);
            let [dom, cod, ..] = n.operands.map(E);
            match n.tag {
                Unit | Empty | SEq | SEmpty | Squash => true,
                Pi => {
                    let l = self.fresh_app(x)?;
                    let r = self.fresh_app(y)?;
                    self.under(dom, |k| k.equal(l, r, cod))?
                }
                Sigma => {
                    let a = self.db.make(Fst, &[x])?;
                    let b = self.db.make(Fst, &[y])?;
                    if !self.equal(a, b, dom)? {
                        false
                    } else {
                        let t = self.sub(cod, a)?;
                        let l = self.db.make(Snd, &[x])?;
                        let r = self.db.make(Snd, &[y])?;
                        self.equal(l, r, t)?
                    }
                }
                Const | App => self.equal_nominal(x, y, t)?,
                _ => self.rigid_inner(x, y)?,
            }
        };
        self.f.leave();
        Ok(r)
    }
    fn equal_nominal(&mut self, x: E, y: E, mut ty: E) -> Result<bool> {
        let mut args = vec![];
        while let Ok([f, arg, ..]) = self.expect(ty, App) {
            self.f.tick()?;
            args.push(arg);
            ty = f;
        }
        let h = self.db.node(ty);
        let id = h.operands[0];
        if h.tag != Const { return self.rigid_inner(x, y); }
        let Some(&Kind::Struct { params, fields }) = self.db.kinds.get(&id) else {
            return self.rigid_inner(x, y);
        };
        if fields == 0 { return Ok(true); }
        debug_assert_eq!(params, args.len());
        args.reverse();
        self.f.charge(self.db.arguments(h).len())?;
        let ls = self.db.arguments(h).to_vec();
        let ctor = self.db.push(Const, [id + 1, 0, 0, 0], &ls)?;
        let mut tail = self.constant(self.db.node(ctor), false)?.ok_or(Error::InvalidBlock)?;

        for _ in 0..params {
            tail = self.expect(tail, Pi)?[1];
        }
        for j in 0..fields {
            self.f.charge(params + ls.len())?;
            let [domain, rest, ..] = self.expect(tail, Pi)?;
            let dom = self.db.rewrite(domain, 0, None, &args, &mut self.f)?;
            let mut proj = self.db.push(Const, [id + 2 + j as u32, 0, 0, 0], &ls)?;
            for &arg in &args[..params] { proj = self.db.make(App, &[proj, arg])?; }
            let left = self.db.make(App, &[proj, x])?;
            let right = self.db.make(App, &[proj, y])?;
            if !self.equal(left, right, dom)? { return Ok(false); }
            args.push(left);
            tail = rest;
        }
        Ok(true)
    }
    fn same_argument(&mut self, a: E, b: E) -> Result<bool> {
        let mut todo = vec![(a, b)];
        for _ in 0..32 {
            let Some((x, y)) = todo.pop() else {
                return Ok(true);
            };
            self.f.tick()?;
            if self.same_atom(x, y) {
                continue;
            }
            let (p, q) = (self.db.node(x), self.db.node(y));
            match (p.tag, q.tag) {
                (App, App) | (Lam, Lam) | (Pi, Pi) => {
                    todo.extend([
                        (E(p.operands[0]), E(q.operands[0])),
                        (E(p.operands[1]), E(q.operands[1])),
                    ]);
                }
                _ => return Ok(false),
            }
        }
        Ok(todo.is_empty())
    }
    fn term(&mut self, x: E, y: E) -> Result<bool> {
        if self.same_atom(x, y)
            || ((self.db.skip_hashes || self.db.hashes[x.0 as usize] == self.db.hashes[y.0 as usize])
                && self.same_argument(x, y)?)
        {
            return Ok(true);
        }
        let t = self.infer(x)?;
        self.equal(x, y, t)
    }
    fn same_family(&mut self, x: E, y: E) -> Result<bool> {
        let t = self.infer(x)?;
        let u = self.infer(y)?;
        Ok(self.rigid(t, u)? && self.equal(x, y, t)?)
    }
    fn rigid(&mut self, x: E, y: E) -> Result<bool> {
        self.f.enter()?;
        let r = self.rigid_inner(x, y)?;
        self.f.leave();
        Ok(r)
    }
    fn same_atom(&self, x: E, y: E) -> bool {
        if x == y {
            return true;
        }
        let (p, q) = (self.db.node(x), self.db.node(y));
        if p.tag != q.tag || p.tag.arity() != 0 {
            return false;
        }
        if p.tag == Const {
            p.operands[0] == q.operands[0] && self.db.arguments(p) == self.db.arguments(q)
        } else {
            p == q
        }
    }
    fn rigid_inner(&mut self, x: E, y: E) -> Result<bool> {
        // Meter computed successors individually without nesting Rust calls.
        let (mut left, mut right) = (x, y);
        let (l, r, p, q) = loop {
            self.f.tick()?;
            if self.same_atom(left, right) || self.db.converted.contains(&(left, right)) {
                return Ok(true);
            }
            let l = self.whnf(left)?;
            let r = self.whnf(right)?;
            let (p, q) = (self.db.node(l), self.db.node(r));
            let [a, b, ..] = p.operands;
            let [u, v, ..] = q.operands;
            (left, right) = match (p.tag, q.tag) {
                (Succ, Succ) => (E(a), E(u)),
                (Succ, NatLit) if wide(u, v) > 0 => (E(a), self.db.literal(wide(u, v) - 1)?),
                (NatLit, Succ) if wide(a, b) > 0 => (E(u), self.db.literal(wide(a, b) - 1)?),
                _ => break (l, r, p, q),
            };
        };
        let [a, b, c, d] = p.operands.map(E);
        let [u, v, w, z] = q.operands.map(E);
        let ok = match (p.tag, q.tag) {
            (Const, Const) => a == u && self.db.arguments(p) == self.db.arguments(q),
            (Pi, Pi) | (Sigma, Sigma) => self.rigid(a, u)? && self.under(a, |k| k.rigid(b, v))?,
            // Establish a common neutral head before using argument irrelevance.
            (App, App) => {
                let (mut f, mut g) = (l, r);
                let mut args = vec![];
                while let (Ok([h, i, ..]), Ok([j, k, ..])) =
                    (self.expect(f, App), self.expect(g, App))
                {
                    self.f.tick()?;
                    args.push((i, k));
                    (f, g) = (h, j);
                }
                if !self.rigid(f, g)? {
                    return Ok(false);
                }
                // As for Fst/Snd, compare a stuck target without eta.
                let head = self.db.node(f);
                let target = match self.db.kinds.get(&head.operands[0]) {
                    Some(&Kind::StructProj { params, .. }) if head.tag == Const => Some(params),
                    _ => None,
                };
                for (pos, (i, j)) in args.into_iter().rev().enumerate() {
                    if !(if target == Some(pos) { self.rigid(i, j)? } else { self.term(i, j)? }) {
                        return Ok(false);
                    }
                }
                true
            }
            (Fst, Fst) | (Snd, Snd) | (Squash, Squash) => self.rigid(a, u)?,
            (Id, Id) | (SEq, SEq) => {
                self.rigid(a, u)? && self.equal(b, v, a)? && self.equal(c, w, a)?
            }
            (Refl, Refl) => self.rigid(a, u)? && self.equal(b, v, a)?,
            (ElimEmpty, ElimEmpty) | (ElimSEmpty, ElimSEmpty) => {
                self.same_family(a, u)?
            }
            (UnsquashEmpty, UnsquashEmpty) => true,
            (J, J) => self.same_family(a, u)? && self.term(c, w)? && self.term(b, v)?,
            (Zero, NatLit) => wide(u.0, v.0) == 0,
            (NatLit, Zero) => wide(a.0, b.0) == 0,
            (ElimNat, ElimNat) => {
                self.same_family(a, u)?
                    && self.term(b, v)?
                    && self.term(c, w)?
                    && self.rigid(d, z)?
            }
            _ => p.tag.arity() == 0 && p == q,
        };
        if ok
            && self.db.node(x).loose_bvars == 0
            && self.db.node(y).loose_bvars == 0
            && p.tag.arity() > 0
        {
            self.db.converted.insert((x, y));
        }
        Ok(ok)
    }
}

#[cfg(test)]
#[path = "nominal_tests.rs"]
mod nominal_tests;
