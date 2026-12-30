//! Typing and conversion on values. Terms come in as arena nodes and types
//! are delayed values, so nothing is copied to substitute an argument.
use super::*;
use value::{N, T, V, Val, ZERO};

impl Checker<'_> {
    fn level_id(&mut self, l: &L) -> Result<T> {
        let l = self.db.intern_level(l)?;
        self.vm.done(Val::Atom(Sort, l))
    }
    pub(super) fn nat(&mut self) -> Result<T> {
        let nat = self.db.make(Nat, &[])?;
        self.delay(nat, self.vm.root(0))
    }
    pub(super) fn sort_of(&mut self, e: E) -> Result<LevelId> {
        let t = self.infer_value(e)?;
        self.expect_sort(t)
    }
    fn expect_sort(&mut self, t: T) -> Result<LevelId> {
        let v = self.force(t)?;
        let Val::Atom(Sort, l) = self.vm.val(v) else { return Err(Error::Mismatch) };
        Ok(l)
    }
    fn expect_bind(&mut self, t: T, want: Tag) -> Result<(T, E, N)> {
        let v = self.force(t)?;
        match self.vm.val(v) {
            Val::Bind { tag, dom, body, env } if tag == want => Ok((dom, body, env)),
            _ => Err(Error::Mismatch),
        }
    }
    fn expect_node(&mut self, t: T, want: Tag) -> Result<[T; 4]> {
        let v = self.force(t)?;
        match self.vm.val(v) {
            Val::Node(tag, xs) if tag == want => Ok(xs),
            _ => Err(Error::Mismatch),
        }
    }
    fn local<R>(&mut self, term: E, k: impl FnOnce(&mut Self, T) -> Result<R>) -> Result<R> {
        let x = self.enter_local(term)?;
        let r = k(self, x);
        self.vm.ctx.pop();
        r
    }
    fn apply2(&mut self, f: T, x: T, y: T) -> Result<T> {
        let f = self.vm.apply(f, x)?;
        self.vm.apply(f, y)
    }
    fn value_node(&mut self, tag: Tag, xs: &[T]) -> Result<T> { self.vm.node(tag, xs) }

    pub(super) fn check(&mut self, e: E, t: E) -> Result<()> {
        self.sync()?;
        let t = self.delay(t, self.vm.env())?;
        self.check_value(e, t)
    }

    pub(super) fn check_value(&mut self, e: E, t: T) -> Result<()> {
        let n = self.db.node(e);
        if n.tag != Lam {
            let got = self.infer_value(e)?;
            return if self.same_type(got, t)? { Ok(()) } else { Err(Error::Mismatch) };
        }
        // Check a function against the type it needs, not its own spelling.
        // Remember the pair only: the type may mention local variables.
        let closed = n.loose_bvars == 0;
        let key = (e, if closed { self.spell(t)? } else { 0 });
        if closed && self.vm.checked.contains(&key) { return Ok(()); }
        self.f.enter()?;
        self.f.tick()?;
        let [a, b, ..] = n.operands.map(E);
        let (dom, body, env) = self.expect_bind(t, Pi)?;
        self.sort_of(a)?;
        let own = self.delay(a, self.vm.env())?;
        if !self.same_type(own, dom)? { return Err(Error::Mismatch); }
        self.local(a, |c, x| {
            let cod = c.close(body, env, x)?;
            c.check_value(b, cod)
        })?;
        self.f.leave();
        if closed { self.vm.checked.insert(key); }
        Ok(())
    }

    pub(super) fn infer_value(&mut self, e: E) -> Result<T> {
        self.f.tick()?;
        let n = self.db.node(e);
        let cache = n.tag.arity() > 0;
        let env = self.vm.env();
        let key = (e, if n.loose_bvars == 0 { self.vm.root(0) } else { self.vm.env_from(n.innermost())? });
        if cache && let Some(&t) = self.vm.inferred.get(&key) {
            if self.db.doubts.is_some() && self.vm.first_inferred.get(&key).copied() != Some(env) {
                self.recheck(e, t);
            }
            return Ok(t);
        }
        self.f.enter()?;
        let t = self.infer_node(n)?;
        self.f.leave();
        if cache {
            self.vm.inferred.insert(key, t);
            if self.db.doubts.is_some() { self.vm.first_inferred.insert(key, env); }
        }
        Ok(t)
    }

    pub(super) fn infer_node(&mut self, n: Node) -> Result<T> {
        let [a, b, c, d] = n.operands.map(E);
        let env = self.vm.env();
        Ok(match n.tag {
            Var => {
                let i = (self.vm.ctx.len()).checked_sub(1 + a.0 as usize).ok_or(Error::Unbound(a.0))?;
                self.vm.var_ty(self.vm.ctx[i].var)
            }
            Const => {
                let entry = self.db.prefix.get(a.0 as usize).ok_or(Error::Unknown(a.0))?;
                let params = usize::from(entry.params);
                let ls = self.db.arguments(n).to_vec();
                if ls.len() != params { return Err(Error::Level); }
                for &l in &ls { Self::level(self.db, self.params, l, &mut self.f)?; }
                let ls = self.list_in(ls, 0)?;
                self.const_ty(a.0, ls)?
            }
            Sort | Unit | Empty | SEmpty | Triv => {
                let l = Self::level(self.db, self.params, a.0, &mut self.f)?;
                match n.tag {
                    Sort => { let l = l.succ()?; self.level_id(&l)? }
                    Triv => self.vm.done(Val::Atom(Unit, LevelId(a.0)))?,
                    _ => self.vm.done(Val::Atom(Sort, LevelId(a.0)))?,
                }
            }
            Pi | Sigma => {
                let l = self.sort_of(a)?;
                let r = self.local(a, |k, _| k.sort_of(b))?;
                let l = self.db.level_ref(l.0, &mut self.f)?.max(self.db.level_ref(r.0, &mut self.f)?);
                self.level_id(&l)?
            }
            Lam => {
                self.sort_of(a)?;
                let body = self.local(a, |k, _| {
                    let t = k.infer_value(b)?;
                    k.quote_delayed(t)
                })?;
                let dom = self.delay(a, env)?;
                self.vm.done(Val::Bind { tag: Pi, dom, body, env })?
            }
            App => {
                let f = self.infer_value(a)?;
                let (dom, cod, cenv) = self.expect_bind(f, Pi)?;
                self.check_value(b, dom)?;
                let x = self.delay(b, env)?;
                self.close(cod, cenv, x)?
            }
            Pair => {
                self.sort_of(a)?;
                let t = self.delay(a, env)?;
                let (dom, cod, cenv) = self.expect_bind(t, Sigma)?;
                self.check_value(b, dom)?;
                let x = self.delay(b, env)?;
                let u = self.close(cod, cenv, x)?;
                self.check_value(c, u)?;
                t
            }
            Fst | Snd => {
                let t = self.infer_value(a)?;
                let (dom, cod, cenv) = self.expect_bind(t, Sigma)?;
                if n.tag == Fst { return Ok(dom); }
                let p = self.delay(a, env)?;
                let x = self.value_node(Fst, &[p])?;
                self.close(cod, cenv, x)?
            }
            ElimEmpty | ElimSEmpty => {
                let t = self.infer_value(b)?;
                let v = self.force(t)?;
                let want = if n.tag == ElimEmpty { Empty } else { SEmpty };
                if !matches!(self.vm.val(v), Val::Atom(tag, _) if tag == want) { return Err(Error::Mismatch); }
                self.motive(a, t)?;
                let (m, x) = (self.delay(a, env)?, self.delay(b, env)?);
                self.vm.apply(m, x)?
            }
            Id | SEq => {
                let l = self.sort_of(a)?;
                let t = self.delay(a, env)?;
                self.check_value(b, t)?;
                self.check_value(c, t)?;
                self.vm.done(Val::Atom(Sort, l))?
            }
            Refl | SRefl => {
                self.sort_of(a)?;
                let t = self.delay(a, env)?;
                self.check_value(b, t)?;
                let x = self.delay(b, env)?;
                self.value_node(if n.tag == Refl { Id } else { SEq }, &[t, x, x])?
            }
            J => {
                let ty = self.infer_value(c)?;
                let [t, x, y, _] = self.expect_node(ty, Id)?;
                self.path_motive(a, t, x)?;
                let (m, p) = (self.delay(a, env)?, self.delay(c, env)?);
                let r = self.value_node(Refl, &[t, x])?;
                let base = self.apply2(m, x, r)?;
                self.check_value(b, base)?;
                self.apply2(m, y, p)?
            }
            Squash => {
                let l = self.sort_of(a)?;
                self.vm.done(Val::Atom(Sort, l))?
            }
            MkSquash => {
                self.sort_of(a)?;
                let t = self.delay(a, env)?;
                self.check_value(b, t)?;
                self.value_node(Squash, &[t])?
            }
            ElimSquash => {
                let ty = self.infer_value(c)?;
                let [t, ..] = self.expect_node(ty, Squash)?;
                self.motive(a, ty)?;
                let m = self.delay(a, env)?;
                // Π (x : t). Squash (m (MkSquash t x)), over m and t.
                let (x, u, f) = (self.db.var(0)?, self.db.var(1)?, self.db.var(2)?);
                let packed = self.db.make(MkSquash, &[u, x])?;
                let cod = self.squashed_app(f, packed)?;
                let over = self.vm.extend(self.vm.root(0), m)?;
                let over = self.vm.extend(over, t)?;
                let branch = self.vm.done(Val::Bind { tag: Pi, dom: t, body: cod, env: over })?;
                self.check_value(b, branch)?;
                let p = self.delay(c, env)?;
                let r = self.vm.apply(m, p)?;
                self.value_node(Squash, &[r])?
            }
            UnsquashEmpty => {
                let ty = self.infer_value(a)?;
                let [t, ..] = self.expect_node(ty, Squash)?;
                let v = self.force(t)?;
                if !matches!(self.vm.val(v), Val::Atom(Empty, _)) { return Err(Error::Mismatch); }
                t
            }
            Nat => { let l = L::zero(); self.level_id(&l)? }
            Zero | NatLit | NatBig => self.nat()?,
            Succ => {
                let t = self.nat()?;
                self.check_value(a, t)?;
                t
            }
            ElimNat => {
                let t = self.nat()?;
                self.motive(a, t)?;
                let m = self.delay(a, env)?;
                let base = self.at_zero(m)?;
                self.check_value(b, base)?;
                let step = self.step_ty(m)?;
                self.check_value(c, step)?;
                self.check_value(d, t)?;
                let x = self.delay(d, env)?;
                self.vm.apply(m, x)?
            }
        })
    }
    pub(super) fn at_zero(&mut self, m: T) -> Result<T> {
        let zero = self.vm.done(Val::Atom(Zero, LevelId(0)))?;
        self.vm.apply(m, zero)
    }
    // Π (n : Nat). m n → m (Succ n), over m.
    pub(super) fn step_ty(&mut self, m: T) -> Result<T> {
        let (v0, v1, v2) = (self.db.var(0)?, self.db.var(1)?, self.db.var(2)?);
        let ih = self.db.make(App, &[v1, v0])?;
        let next = self.db.make(Succ, &[v1])?;
        let cod = self.db.make(App, &[v2, next])?;
        let body = self.db.make(Pi, &[ih, cod])?;
        let env = self.vm.extend(self.vm.root(0), m)?;
        let dom = self.nat()?;
        self.vm.done(Val::Bind { tag: Pi, dom, body, env })
    }
    /// `m` takes a `t` to a type.
    fn motive(&mut self, m: E, t: T) -> Result<()> {
        let n = self.db.node(m);
        if n.tag == Lam {
            let [a, b, ..] = n.operands.map(E);
            self.sort_of(a)?;
            let dom = self.delay(a, self.vm.env())?;
            if !self.same_type(t, dom)? { return Err(Error::Mismatch); }
            return self.local(a, |k, _| k.sort_of(b).map(|_| ()));
        }
        let ty = self.infer_value(m)?;
        let (dom, cod, env) = self.expect_bind(ty, Pi)?;
        if !self.same_type(t, dom)? { return Err(Error::Mismatch); }
        let x = self.vm.fresh(t)?;
        let cod = self.close(cod, env, x)?;
        self.expect_sort(cod).map(|_| ())
    }
    /// `m` takes any `y : t` and a path from `x` to `y` to a type. Both the
    /// endpoint and the path vary, even for a loop.
    fn path_motive(&mut self, m: E, t: T, x: T) -> Result<()> {
        let n = self.db.node(m);
        if n.tag == Lam {
            let [a, b, ..] = n.operands.map(E);
            self.sort_of(a)?;
            let dom = self.delay(a, self.vm.env())?;
            if !self.same_type(t, dom)? { return Err(Error::Mismatch); }
            return self.local(a, |k, y| {
                let path = k.value_node(Id, &[t, x, y])?;
                k.motive(b, path)
            });
        }
        let ty = self.infer_value(m)?;
        let (dom, cod, env) = self.expect_bind(ty, Pi)?;
        if !self.same_type(t, dom)? { return Err(Error::Mismatch); }
        let y = self.vm.fresh(t)?;
        let path = self.value_node(Id, &[t, x, y])?;
        let next = self.close(cod, env, y)?;
        let (dom, cod, env) = self.expect_bind(next, Pi)?;
        if !self.same_type(path, dom)? { return Err(Error::Mismatch); }
        let p = self.vm.fresh(path)?;
        let cod = self.close(cod, env, p)?;
        self.expect_sort(cod).map(|_| ())
    }

    /// Compare two terms of type `ty`. Each level of nesting counts once
    /// against the depth limit: here for eta, and otherwise in `same_values`.
    pub(super) fn same_term(&mut self, x: T, y: T, ty: T) -> Result<bool> {
        self.f.tick()?;
        if self.alike(x, y)? { return Ok(true); }
        let keys = (self.spell(x)?, self.spell(y)?);
        if let Some(&ok) = self.vm.decided.get(&keys) { return Ok(ok); }
        let noted = self.noted();
        let ok = self.same_inner(x, y, ty)? || self.put_off(x, y, noted)?;
        // An attempt that fails forgets what it noted, so such an answer
        // can't be used again. Neither can a no from inside an attempt, which
        // doesn't say whether the two wait for a hole.
        if self.noted() == noted && (ok || !self.trying || self.open.is_none()) { self.vm.decided.insert(keys, ok); }
        Ok(ok)
    }
    fn same_inner(&mut self, x: T, y: T, ty: T) -> Result<bool> {
        let t = self.force(ty)?;
        match self.vm.val(t) {
            Val::Atom(Unit | Empty | SEmpty, _) | Val::Node(SEq | Squash, _) => {
                self.fills_written(x, y)?;
                return Ok(true);
            }
            Val::Bind { tag: tag @ (Pi | Sigma), dom, body, env } => {
                let Some((l, r)) = self.unlike(x, y, true)? else { return Ok(true) };
                if self.fills(x, y)? { return Ok(true); }
                self.f.enter()?;
                let ok = self.same_eta(l, r, tag, (dom, body, env))?;
                self.f.leave();
                return Ok(ok);
            }
            Val::Const(..) | Val::App { .. } => {
                let (h, args) = self.vm.spine(t);
                if let Val::Const(id, ls) = self.vm.val(h)
                    && let Some(&Kind::Struct { params, fields }) = self.db.kinds.get(&id)
                {
                    if params != args.len() { return Err(Error::Mismatch); }
                    let Some((l, r)) = self.unlike(x, y, true)? else { return Ok(true) };
                    if self.fills(x, y)? { return Ok(true); }
                    self.f.enter()?;
                    let ok = self.same_struct(l, r, (id, ls), &args, fields)?;
                    self.f.leave();
                    return Ok(ok);
                }
            }
            _ => {}
        }
        let Some((l, r)) = self.unlike_values(x, y)? else { return Ok(true) };
        if self.fills(x, y)? { return Ok(true); }
        self.same_values(l, r)
    }
    /// Compare functions at a fresh argument, and pairs by projection.
    fn same_eta(&mut self, x: T, y: T, tag: Tag, (dom, body, env): (T, E, N)) -> Result<bool> {
        if tag == Pi {
            return self.under(dom, |k, v| {
                let (l, r) = (k.vm.apply(x, v)?, k.vm.apply(y, v)?);
                let cod = k.close(body, env, v)?;
                k.same_term(l, r, cod)
            });
        }
        let (a, b) = (self.value_node(Fst, &[x])?, self.value_node(Fst, &[y])?);
        if !self.same_term(a, b, dom)? { return Ok(false); }
        let cod = self.close(body, env, a)?;
        let (l, r) = (self.value_node(Snd, &[x])?, self.value_node(Snd, &[y])?);
        self.same_term(l, r, cod)
    }
    /// Compare projections in order. Later types use the left projections.
    fn same_struct(&mut self, x: T, y: T, (id, ls): (u32, u32), args: &[T], fields: usize) -> Result<bool> {
        if fields == 0 { return Ok(true); }
        let mut tail = self.const_ty(id + 1, ls)?;
        for &arg in args {
            let (_, cod, env) = self.expect_bind(tail, Pi)?;
            tail = self.close(cod, env, arg)?;
        }
        // A field that is written out is compared as it is written. Its
        // projection would have to be evaluated.
        let made = [self.as_made(x, id + 1)?, self.as_made(y, id + 1)?];
        for j in 0..fields {
            self.f.charge(args.len() + 1)?;
            let (dom, cod, env) = self.expect_bind(tail, Pi)?;
            let mut proj = self.vm.done(Val::Const(id + 2 + j as u32, ls))?;
            for &arg in args { proj = self.vm.apply(proj, arg)?; }
            let field = |k: &mut Self, i: usize, of: T| match &made[i] {
                Some(xs) => xs.get(args.len() + j).copied().ok_or(Error::InvalidBlock),
                None => k.vm.apply(proj, of),
            };
            let (l, r) = (field(self, 0, x)?, field(self, 1, y)?);
            if !self.same_term(l, r, dom)? { return Ok(false); }
            tail = self.close(cod, env, l)?;
        }
        Ok(true)
    }

    /// Compare two types.
    pub(super) fn same_type(&mut self, x: T, y: T) -> Result<bool> {
        let noted = self.noted();
        let Some((l, r)) = self.unlike_values(x, y)? else { return Ok(true) };
        if self.fills(x, y)? { return Ok(true); }
        Ok(self.same_values(l, r)? || self.put_off(x, y, noted)?)
    }

    /// Compare types, numbers, or terms of a type without eta.
    fn same_values(&mut self, l: V, r: V) -> Result<bool> {
        self.f.enter()?;
        let ok = self.same_shapes(l, r)?;
        self.f.leave();
        Ok(ok)
    }
    fn same_shapes(&mut self, mut l: V, mut r: V) -> Result<bool> {
        let noted = self.noted();
        // Cancel the successors both sides show, without nesting Rust calls.
        let (p, q) = loop {
            self.f.tick()?;
            if l == r || self.vm.converted.contains(&(l, r)) { return Ok(true); }
            let (Some((n, x)), Some((m, y))) = (self.vm.split(l), self.vm.split(r)) else {
                break (self.vm.val(l), self.vm.val(r))
            };
            let k = if self.compare(n, m)?.is_lt() { n } else { m };
            // One side is exactly 0, and the other starts with a successor or is 0.
            if k == ZERO {
                if n != m { self.set_apart(); }
                return Ok(n == m);
            }
            let (n, m) = (self.minus(n, k)?, self.minus(m, k)?);
            let (x, y) = (self.vm.joined(n, x)?, self.vm.joined(m, y)?);
            let Some(next) = self.unlike_values(x, y)? else { return Ok(true) };
            if self.fills(x, y)? { return Ok(true); }
            (l, r) = next;
        };
        let (l, r, p, q) = match (p, q) {
            // Two words of the same type are equal when their bits are.
            (Val::Word(_), Val::Word(_)) => return Ok(p == q),
            (Val::Word(w), _) | (_, Val::Word(w)) => {
                let (l, r) = (self.packed_like(l, w)?, self.packed_like(r, w)?);
                if let (Val::Word(p), Val::Word(q)) = (self.vm.val(l), self.vm.val(r)) { return Ok(p == q); }
                let (l, r) = (self.open(l)?, self.open(r)?);
                (l, r, self.vm.val(l), self.vm.val(r))
            }
            _ => (l, r, p, q),
        };
        let ok = match (p, q) {
            (Val::Atom(..), Val::Atom(..)) => return Ok(p == q),
            (Val::Bind { tag, dom, body, env }, Val::Bind { tag: t, dom: d, body: b, env: e })
                if tag == t && tag != Lam =>
            {
                self.same_type(dom, d)? && self.under(dom, |k, x| {
                    let (l, r) = (k.close(body, env, x)?, k.close(b, e, x)?);
                    k.same_type(l, r)
                })?
            }
            (Val::Node(Squash, x), Val::Node(Squash, y)) => self.same_type(x[0], y[0])?,
            (Val::Node(s @ (Id | SEq), x), Val::Node(t, y)) if s == t =>
                self.same_type(x[0], y[0])? && self.same_term(x[1], y[1], x[0])? && self.same_term(x[2], y[2], x[0])?,
            (Val::Node(Refl, x), Val::Node(Refl, y)) =>
                self.same_type(x[0], y[0])? && self.same_term(x[1], y[1], x[0])?,
            // Already counted by `same_values`.
            _ => self.same_stuck_inner(l, r)?.is_some(),
        };
        if ok && self.noted() == noted { self.vm.converted.insert((l, r)); }
        Ok(ok)
    }

    /// Compare two applications or stuck eliminators with the same head,
    /// returning their type. Each argument is compared at the type its head
    /// gives it.
    fn same_stuck(&mut self, l: V, r: V) -> Result<Option<T>> {
        self.f.enter()?;
        self.f.tick()?;
        let t = self.same_stuck_inner(l, r)?;
        self.f.leave();
        Ok(t)
    }
    fn same_target(&mut self, x: T, y: T) -> Result<Option<T>> {
        let Some((l, r)) = self.unlike_values(x, y)? else {
            // Equal, so only the type is wanted.
            let v = self.force(x)?;
            return self.same_stuck(v, v);
        };
        self.same_stuck(l, r)
    }
    fn same_stuck_inner(&mut self, mut l: V, mut r: V) -> Result<Option<T>> {
        // A division can stop before a step or after it.
        match (self.vm.val(l), self.vm.val(r)) {
            (Val::Node(ElimNat, _), Val::Node(ElimNat, _)) => {}
            (Val::Node(ElimNat, _), _) => if let Some(v) = self.stepped(l)? { l = v },
            (_, Val::Node(ElimNat, _)) => if let Some(v) = self.stepped(r)? { r = v },
            _ => {}
        }
        Ok(Some(match (self.vm.val(l), self.vm.val(r)) {
            (Val::Var(i), Val::Var(j)) if i == j => self.vm.var_ty(i),
            (Val::Const(i, a), Val::Const(j, b)) if (i, a) == (j, b) => self.const_ty(i, a)?,
            (Val::Word(v), Val::Word(w)) if v == w => self.word_ty(v)?,
            (Val::App { n, .. }, Val::App { n: m, .. }) if n == m => {
                let ((f, xs), (g, ys)) = (self.vm.spine(l), self.vm.spine(r));
                self.f.charge(xs.len())?;
                let Some(ty) = self.same_stuck(f, g)? else { return Ok(None) };
                // As for Fst and Snd, compare a stuck target without eta.
                let target = match self.vm.val(f) {
                    Val::Const(id, _) => match self.db.kinds.get(&id) {
                        Some(&Kind::StructProj { params, .. }) => Some(params),
                        _ => None,
                    },
                    _ => None,
                };
                return self.same_arguments(ty, &xs, &ys, target);
            }
            (Val::Node(s, xs), Val::Node(t, ys)) if s == t => return self.same_eliminators(s, xs, ys),
            _ => return Ok(None),
        }))
    }
    /// Compare the arguments of two functions of type `ty`, each at the type
    /// the ones before it give, and return the type of the result.
    pub(super) fn same_arguments(&mut self, mut ty: T, xs: &[T], ys: &[T], target: Option<usize>) -> Result<Option<T>> {
        for (i, (&x, &y)) in xs.iter().zip(ys).enumerate() {
            let (dom, cod, env) = self.expect_bind(ty, Pi)?;
            if !(if target == Some(i) { self.same_type(x, y)? } else { self.same_term(x, y, dom)? }) {
                return Ok(None);
            }
            ty = self.close(cod, env, x)?;
        }
        Ok(Some(ty))
    }
    /// The domain of a function value.
    fn domain(&mut self, f: T) -> Result<T> {
        let v = self.force(f)?;
        if let Val::Bind { tag: Lam, dom, .. } = self.vm.val(v) { return Ok(dom); }
        let ty = self.same_stuck(v, v)?.ok_or(Error::Mismatch)?;
        Ok(self.expect_bind(ty, Pi)?.0)
    }
    fn same_eliminators(&mut self, tag: Tag, xs: [T; 4], ys: [T; 4]) -> Result<Option<T>> {
        let ok = match tag {
            Fst | Snd => {
                let Some(ty) = self.same_target(xs[0], ys[0])? else { return Ok(None) };
                let (dom, cod, env) = self.expect_bind(ty, Sigma)?;
                if tag == Fst { return Ok(Some(dom)); }
                let x = self.value_node(Fst, &[xs[0]])?;
                return self.close(cod, env, x).map(Some);
            }
            // The target proves falsehood, so any two agree.
            ElimEmpty | ElimSEmpty => {
                let (dom, other) = (self.domain(xs[0])?, self.domain(ys[0])?);
                if !self.same_type(dom, other)? { return Ok(None); }
                let x = self.vm.fresh(dom)?;
                let (l, r) = (self.vm.apply(xs[0], x)?, self.vm.apply(ys[0], x)?);
                self.same_type(l, r)?.then_some((xs[0], xs[1]))
            }
            UnsquashEmpty => {
                let v = self.force(xs[0])?;
                let ty = self.same_stuck(v, v)?.ok_or(Error::Mismatch)?;
                return Ok(Some(self.expect_node(ty, Squash)?[0]));
            }
            // Only compared at Squash, where any two terms agree.
            ElimSquash if xs == ys => {
                let t = self.vm.apply(xs[0], xs[2])?;
                return self.value_node(Squash, &[t]).map(Some);
            }
            J => {
                let Some(ty) = self.same_target(xs[2], ys[2])? else { return Ok(None) };
                let [t, x, y, _] = self.expect_node(ty, Id)?;
                let z = self.vm.fresh(t)?;
                let path = self.value_node(Id, &[t, x, z])?;
                let p = self.vm.fresh(path)?;
                let (l, r) = (self.apply2(xs[0], z, p)?, self.apply2(ys[0], z, p)?);
                if !self.same_type(l, r)? { return Ok(None); }
                let refl = self.value_node(Refl, &[t, x])?;
                let base = self.apply2(xs[0], x, refl)?;
                if !self.same_term(xs[1], ys[1], base)? { return Ok(None); }
                return self.apply2(xs[0], y, xs[2]).map(Some);
            }
            ElimNat => {
                // A division can stop at a sum that starts with a known number.
                if !self.same_type(xs[3], ys[3])? { return Ok(None); }
                let nat = self.nat()?;
                let n = self.vm.fresh(nat)?;
                let (l, r) = (self.vm.apply(xs[0], n)?, self.vm.apply(ys[0], n)?);
                if !self.same_type(l, r)? { return Ok(None); }
                let base = self.at_zero(xs[0])?;
                let step = self.step_ty(xs[0])?;
                (self.same_term(xs[1], ys[1], base)? && self.same_term(xs[2], ys[2], step)?)
                    .then_some((xs[0], xs[3]))
            }
            _ => None,
        };
        ok.map(|(m, x)| self.vm.apply(m, x)).transpose()
    }
}
