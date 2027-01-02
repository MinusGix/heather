//! Declaration-local level expressions. K1's sorted offsets represent holes
//! above the rigid declaration parameters. Only solved levels reach K1.
use super::*;
use k::LevelExpr as L;

#[derive(Default)]
pub(super) struct Levels {
    params: Vec<SymId>,
    generic: Vec<(SymId, u32)>,
    rigid: usize,
    lists: Vec<Vec<u32>>,
    list_ids: HashMap<Vec<u32>, u32>,
    exprs: Vec<L>,
    expr_ids: HashMap<L, u32>,
    slots: Vec<Slot>,
    names: HashMap<SymId, u16>,
    generation: u64,
    pending: Vec<(u32, u32)>,
    // Shared declaration budget, including term traversal in Arena::tick.
    pub fuel: usize,
    /// What `fuel` was at first, and what was spent before that.
    given: usize,
    spent: u64,
    trail: Vec<u16>,
    pub stop: Option<Stop>,
}
struct Slot {
    site: Option<Span>,
    name: Option<SymId>,
    value: Option<L>,
    cache: Option<(u64, L)>,
}
/// The position of `x` in `seen`, which it joins if it is new.
pub(super) fn number<T: PartialEq>(seen: &mut Vec<T>, x: T) -> usize {
    seen.iter().position(|y| *y == x).unwrap_or_else(|| { seen.push(x); seen.len() - 1 })
}
pub(super) type Mark = (usize, usize, usize, usize, usize);
impl Levels {
    /// Several headers are those of functions that call each other. A type
    /// parameter with the same name in two of them has the same universe.
    pub fn bind(&mut self, ast: &s::Ast<'_>, hs: &[&s::Header]) -> Result<()> {
        let mut generic: Vec<SymId> = vec![];
        for p in hs.iter().flat_map(|h| &h.params).filter(|p| matches!(ast[p.kind.ty].kind, X::InferredSort)) {
            if hs.len() == 1 || !generic.contains(&p.kind.name.kind) { generic.push(p.kind.name.kind) }
        }
        let universes = || hs.iter().flat_map(|h| &h.universes);
        self.rigid = universes().count() + generic.len();
        ensure(u16::try_from(self.rigid).is_ok(), "too many universes")?;
        for name in universes() {
            self.charge(self.params.len())?;
            ensure(!self.params.contains(&name.kind), "duplicate universe").map_err(|e| e.at(name.span))?;
            self.params.push(name.kind);
        }
        // Keep the possible generalized parameters below all inference slots.
        self.slots.resize_with(self.rigid, || Slot { site: None, name: None, value: None, cache: None });
        for name in generic {
            let l = self.fresh(None)?;
            self.generic.push((name, l));
        }
        Ok(())
    }
    pub fn generic(&self, name: SymId) -> Result<u32> {
        self.generic.iter().find(|x| x.0 == name).map(|x| x.1).ok_or_else(|| "different mutual parameters".into())
    }
    /// Allow this many more steps.
    pub fn raise(&mut self, steps: usize) {
        (self.given, self.fuel) = (self.given + steps, self.fuel + steps);
    }
    /// Steps spent so far. Compare it only with an earlier one.
    pub fn steps(&self) -> u64 { self.spent + self.given.saturating_sub(self.fuel) as u64 }
    /// Go on for at most this many steps.
    pub fn leave(&mut self, steps: usize) {
        let rest = self.fuel.saturating_sub(steps);
        (self.given, self.fuel) = (self.given.saturating_sub(rest), self.fuel - rest);
    }
    pub fn generalize(&mut self) -> Result<u16> {
        let mut count = self.params.len() as u16;
        for i in 0..self.generic.len() {
            let l = self.generic[i].1;
            let value = self.resolve(l)?;
            if let &[(p, 0)] = value.offsets() && value.floor() == 0 && p as usize >= self.rigid {
                let param = self.put(L::param(count))?;
                self.unify(l, param)?;
                count += 1;
            } else if let &[(p, 0)] = value.offsets() && value.floor() == 0 {
                count = count.max(p + 1);
            }
        }
        Ok(count)
    }
    pub fn expr(&self, id: u32) -> &L { &self.exprs[id as usize] }
    /// Whether `id` is already known to equal `LevelExpr::zero()` without mutating caches.
    pub fn is_zero(&self, id: u32) -> bool {
        if id == 0 {
            return true;
        }
        let l = &self.exprs[id as usize];
        if l.floor() != 0 {
            return false;
        }
        if l.const_only() {
            return true;
        }
        let mut stack: Vec<u16> = Vec::with_capacity(l.offsets().len());
        for &(p, k) in l.offsets() {
            if k != 0 {
                return false;
            }
            stack.push(p);
        }
        while let Some(p) = stack.pop() {
            let Some(slot) = self.slots.get(p as usize) else {
                return false;
            };
            let Some(val) = &slot.value else {
                return false;
            };
            if val.floor() != 0 {
                return false;
            }
            for &(q, k) in val.offsets() {
                if k != 0 {
                    return false;
                }
                stack.push(q);
            }
        }
        true
    }
    pub fn args(&self, id: u32) -> &[u32] {
        if id == 0 { &[] } else { &self.lists[id as usize - 1] }
    }
    pub fn list(&mut self, args: Vec<u32>) -> Result<u32> {
        if args.is_empty() { return Ok(0) }
        if let Some(&id) = self.list_ids.get(&args) {
            return Ok(id);
        }
        let id: u32 = (self.lists.len() + 1).try_into().map_err(|_| "level overflow")?;
        self.list_ids.insert(args.clone(), id);
        self.lists.push(args);
        Ok(id)
    }
    pub fn generation(&self) -> u64 { self.generation }
    pub fn canonical(&mut self, a: u32) -> Result<u32> {
        if a < 2 || self.trail.is_empty() { return Ok(a) }
        let l = &self.exprs[a as usize];
        if l.const_only() || l.offsets().iter().all(|&(p, _)| self.slots.get(p as usize).is_none_or(|s| s.value.is_none())) {
            return Ok(a);
        }
        let l = self.resolve(a)?;
        self.put(l)
    }
    pub fn canonical_args(&mut self, id: u32) -> Result<u32> {
        if id == 0 || self.trail.is_empty() { return Ok(id) }
        let n = self.args(id).len();
        let mut out: Option<Vec<u32>> = None;
        for i in 0..n {
            let l = self.args(id)[i];
            let c = self.canonical(l)?;
            if c != l {
                out.get_or_insert_with(|| self.args(id)[..i].to_vec()).push(c);
            } else if let Some(out) = &mut out {
                out.push(c);
            }
        }
        match out {
            None => Ok(id),
            Some(out) => self.list(out),
        }
    }
    pub fn rec(&mut self, id: u32, args: u32, result: u32) -> Result<solve::Node> {
        let mut ls = self.args(args).to_vec();
        ls.push(result);
        Ok(Rec(id, self.list(ls)?))
    }
    #[inline]
    pub fn fresh_args(&mut self, n: u16) -> Result<u32> {
        if n == 0 { return Ok(0) }
        let args = (0..n).map(|_| self.fresh(None)).collect::<Result<_>>()?;
        self.list(args)
    }
    pub fn unify_args(&mut self, a: u32, b: u32) -> Result<()> {
        if a == b { return Ok(()); }
        let n = self.args(a).len();
        ensure(n == self.args(b).len(), "universe arity mismatch")?;
        for i in 0..n { self.unify(self.args(a)[i], self.args(b)[i])?; }
        Ok(())
    }
    /// Like `unify_args`, but without filling any hole.
    pub fn agree(&mut self, a: u32, b: u32) -> Result<()> {
        if a == b { return Ok(()); }
        let n = self.args(a).len();
        ensure(n == self.args(b).len(), "universe arity mismatch")?;
        for i in 0..n {
            let (x, y) = (self.args(a)[i], self.args(b)[i]);
            self.agree_one(x, y)?;
        }
        Ok(())
    }
    pub fn agree_one(&mut self, a: u32, b: u32) -> Result<()> {
        ensure(a == b || self.resolve(a)? == self.resolve(b)?, super::calls::UNDECIDED)
    }
    pub fn instantiate(&mut self, l: &L, args: u32) -> Result<u32> {
        if let &[(p, 0)] = l.offsets() && l.floor() == 0 {
            return self.args(args).get(p as usize).copied().ok_or_else(|| "missing universe".into());
        }
        let mut out = self.put(L::constant(l.floor()))?;
        for &(p, k) in l.offsets() {
            let a = *self.args(args).get(p as usize).ok_or("missing universe")?;
            let part = if k == 0 { a } else { self.add(a, k)? };
            out = self.max(out, part)?;
        }
        Ok(out)
    }
    pub fn reset(&mut self) {
        self.generic.clear();
        self.rigid = 0;
        self.spent += self.given.saturating_sub(self.fuel) as u64;
        (self.given, self.fuel) = (GAS as usize, GAS as usize);
        self.exprs.extend([L::zero(), L::constant(1)]);
    }
    /// Steps spent since this was last asked.
    pub fn take_steps(&mut self) -> u64 {
        let last = self.given.saturating_sub(self.fuel) as u64;
        self.given = self.fuel;
        std::mem::take(&mut self.spent) + last
    }
    pub fn mark(&self) -> Mark {
        (self.exprs.len(), self.slots.len(), self.trail.len(), self.pending.len(), self.lists.len())
    }
    /// Whether any level slot created before `slots_before` was assigned since `trail_before`.
    pub fn touched_before(&self, slots_before: usize, trail_before: usize) -> bool {
        self.trail[trail_before..].iter().any(|&m| (m as usize) < slots_before)
    }
    pub fn rollback(&mut self, (n, s, t, q, lists): Mark) {
        for xs in self.lists.drain(lists..) {
            self.list_ids.remove(&xs);
        }
        self.params.truncate(s);
        self.pending.truncate(q);
        if t != self.trail.len() {
            self.generation += 1;
        }
        for m in self.trail.drain(t..) {
            self.slots[m as usize].value = None;
        }
        for slot in self.slots.drain(s..) {
            if let Some(name) = slot.name {
                self.names.remove(&name);
            }
        }
        for l in self.exprs.drain(n..) {
            self.expr_ids.remove(&l);
        }
    }
    pub fn finish(&self) -> Result<()> {
        if self.slots.len() != self.rigid + self.trail.len() {
            let e = Box::<Error>::from("unsolved universe");
            let site = self.slots[self.rigid..].iter().find(|s| s.value.is_none()).and_then(|s| s.site);
            return Err(if let Some(span) = site { e.at(span) } else { e });
        }
        Ok(())
    }
    pub fn put(&mut self, l: L) -> Result<u32> {
        if l.const_only() && l.floor() < 2 {
            return Ok(l.floor() as u32);
        }
        if let Some(&id) = self.expr_ids.get(&l) {
            return Ok(id);
        }
        let i = self.exprs.len().try_into().map_err(|_| "level overflow")?;
        self.expr_ids.insert(l.clone(), i);
        self.exprs.push(l);
        Ok(i)
    }
    pub(super) fn fresh(&mut self, name: Option<SymId>) -> Result<u32> {
        if let Some(i) = name.and_then(|n| self.names.get(&n)) {
            return self.put(L::param(*i));
        }
        let i = self.slots.len().try_into().map_err(|_| "too many universes")?;
        if let Some(n) = name {
            self.names.insert(n, i);
        }
        self.slots.push(Slot { site: None, name, value: None, cache: None });
        self.put(L::param(i))
    }
    #[inline]
    pub fn charge(&mut self, n: usize) -> Result<()> {
        let left = self.fuel.checked_sub(n).ok_or("fuel")?;
        // Look about once in 1024 steps.
        if (left ^ self.fuel) >= 1024 { self.look()?; }
        self.fuel = left;
        Ok(())
    }
    #[cold] #[inline(never)]
    fn look(&self) -> Result<()> {
        if self.stop.as_ref().is_some_and(Stop::asked) { Err("fuel".into()) } else { Ok(()) }
    }
    fn width(&self, a: u32) -> usize {
        self.exprs[a as usize].offsets().len()
    }
    pub fn max(&mut self, a: u32, b: u32) -> Result<u32> {
        if a == b || b == 0 {
            return Ok(a);
        }
        if a == 0 {
            return Ok(b);
        }
        self.charge(self.width(a) + self.width(b))?;
        self.put(self.exprs[a as usize].max(&self.exprs[b as usize]))
    }
    pub fn add(&mut self, a: u32, k: u64) -> Result<u32> {
        self.charge(self.width(a))?;
        self.put(
            self.exprs[a as usize]
                .add(k)
                .map_err(|_| "level overflow")?,
        )
    }
    // Expand only reachable assignments, in iterative postorder. Assignment
    // and rollback both invalidate cached expansions, even at equal trail lengths.
    pub(super) fn resolve(&mut self, a: u32) -> Result<L> {
        self.charge(1 + self.width(a))?;
        let l = self.exprs[a as usize].clone();
        if l.const_only() || self.trail.is_empty() {
            return Ok(l);
        }
        let mut stack: Vec<_> = l.offsets().iter().map(|&(p, _)| (p, false)).collect();
        while let Some((p, ready)) = stack.pop() {
            self.charge(1)?;
            let slot = &self.slots[p as usize];
            let Some(value) = &slot.value else { continue };
            if matches!(slot.cache, Some((g, _)) if g == self.generation) {
                continue;
            }
            let n = value.offsets().len();
            self.fuel = self.fuel.checked_sub(n).ok_or("fuel")?;
            if ready || n == 0 {
                let out = Self::expand(value, &self.slots, self.generation, &mut self.fuel)?;
                self.slots[p as usize].cache = Some((self.generation, out));
            } else {
                stack.push((p, true));
                stack.extend(value.offsets().iter().map(|&(q, _)| (q, false)));
            }
        }
        Self::expand(&l, &self.slots, self.generation, &mut self.fuel)
    }
    fn expand(l: &L, slots: &[Slot], generation: u64, fuel: &mut usize) -> Result<L> {
        let mut out = L::constant(l.floor());
        for &(p, k) in l.offsets() {
            let base = slots[p as usize].cache.as_ref()
                .filter(|(g, _)| *g == generation)
                .map(|(_, value)| value);
            // Account for both the shifted copy and the sorted merge.
            let cost = 1 + out.offsets().len() + 2 * base.map_or(1, |b| b.offsets().len());
            *fuel = fuel.checked_sub(cost).ok_or("fuel")?;
            let shifted = match base {
                Some(value) => value.add(k),
                None => L::param(p).add(k),
            }.map_err(|_| "level overflow")?;
            out = out.max(&shifted);
        }
        Ok(out)
    }
    /// Whether the declaration has universes, so that asking for the lowest
    /// one can say something.
    pub fn any(&self) -> bool { !self.slots.is_empty() }
    // External proofs can mention arbitrary level parameters. Validate them
    // before resolve indexes the declaration-local slots.
    pub fn proof_level(&mut self, l: &L) -> Result<u32> {
        ensure(l.offsets().iter().all(|&(p, _)| (p as usize) < self.slots.len()),
            "unknown proof universe")?;
        self.put(l.clone())
    }

    // A tactic may use open header parameters as rigid constants. Leave
    // their original slot numbers in proofs for subsequent inference.
    /// Append `a` to a key. The levels in `open` have no value yet, and are
    /// known by their position there.
    pub fn pattern(&mut self, a: u32, open: &mut Vec<u16>, out: &mut Vec<u64>) -> Option<()> {
        let value = self.resolve(a).ok()?;
        out.extend([value.floor(), value.offsets().len() as u64]);
        for &(p, o) in value.offsets() {
            let fixed = (p as usize) < self.rigid;
            let p = if fixed { p as usize } else { self.rigid + number(open, p) };
            out.extend([p as u64, o]);
        }
        Some(())
    }
    /// Append the equations that wait for a level in `open`.
    pub fn waiting(&mut self, open: &mut Vec<u16>, out: &mut Vec<u64>) -> Option<()> {
        for i in 0..self.pending.len() {
            let (a, b) = self.pending[i];
            let sides = [self.resolve(a).ok()?, self.resolve(b).ok()?];
            if sides.iter().any(|l| l.offsets().iter().any(|(p, _)| open.contains(p))) {
                for l in [a, b] { self.pattern(l, open, out)?; }
            }
        }
        Some(())
    }
    pub fn tactic_level(&mut self, a: u32) -> Result<L> {
        let value = self.resolve(a)?;
        for &(p, _) in value.offsets() {
            if (p as usize) < self.rigid { continue }
            let mut header = false;
            for i in 0..self.generic.len() {
                if self.resolve(self.generic[i].1)?.offsets() == [(p, 0)] { header = true; break }
            }
            ensure(header, crate::solve::OPEN)?;
        }
        Ok(value)
    }
    /// Take the lowest value for whatever is still open in `a`, apart from the
    /// parameters of the header.
    pub fn settle(&mut self, a: u32) -> Result<()> {
        for p in self.open_in(a)? { self.assign(p, L::zero()); }
        Ok(())
    }
    pub fn slot_count(&self) -> usize { self.slots.len() }
    /// Take the lowest value for every open universe from `start` on.
    pub fn settle_from(&mut self, start: usize) -> Result<()> {
        for p in start.max(self.rigid)..self.slots.len() {
            if self.slots[p].value.is_some() { continue }
            let open = self.put(L::param(p as u16))?;
            self.unify(open, 0)?;
        }
        Ok(())
    }
    /// The universes in `a` that are left to choose.
    pub fn open_in(&mut self, a: u32) -> Result<Vec<u16>> {
        let mut open: Vec<u16> = self.resolve(a)?.offsets().iter().map(|o| o.0).filter(|&p| p as usize >= self.rigid).collect();
        for i in 0..self.generic.len() {
            if open.is_empty() { break }
            let header = self.resolve(self.generic[i].1)?;
            open.retain(|&p| header.offsets().iter().all(|o| o.0 != p));
        }
        Ok(open)
    }
    /// `a` with other universes for some of its parameters.
    pub fn replaced(&mut self, a: u32, by: &HashMap<u16, u32>) -> Result<u32> {
        let value = self.resolve(a)?;
        if !value.offsets().iter().any(|o| by.contains_key(&o.0)) { return Ok(a) }
        let mut out = self.put(L::constant(value.floor()))?;
        for &(p, k) in value.offsets() {
            let l = match by.get(&p) { Some(&l) => l, None => self.put(L::param(p))? };
            let l = self.add(l, k)?;
            out = self.max(out, l)?;
        }
        Ok(out)
    }
    /// Whether nothing in `a` is left to choose.
    pub fn is_closed(&mut self, a: u32) -> Result<bool> {
        if a < 2 { return Ok(true); }
        Ok(self.resolve(a)?.offsets().iter().all(|&(p, _)| (p as usize) < self.rigid))
    }
    pub fn tactic_params(&self) -> u16 { self.slots.len() as u16 }
    /// Take the first `n` parameters as given, without names.
    pub fn assume(&mut self, n: u16) {
        self.rigid = n.into();
        self.slots.resize_with(self.rigid, || Slot { site: None, name: None, value: None, cache: None });
    }
    /// A level as it was written, without what is known about its parameters.
    pub fn written(&self, a: u32) -> &L { &self.exprs[a as usize] }
    /// Number of interned level expressions in this solver table.
    pub fn expr_count(&self) -> usize { self.exprs.len() }
    /// The source name of a parameter.
    pub fn label(&self, p: u16) -> Option<SymId> { self.params.get(p as usize).copied() }

    pub fn closed(&mut self, a: u32) -> Result<L> {
        let l = self.resolve(a)?;
        ensure(l.offsets().iter().all(|&(p, _)| (p as usize) < self.rigid), "unsolved universe")?;
        Ok(l)
    }
    fn assign(&mut self, m: u16, value: L) {
        self.slots[m as usize].value = Some(value);
        self.trail.push(m);
        self.generation += 1;
    }
    pub fn unify(&mut self, a: u32, b: u32) -> Result<()> {
        if a == b { return Ok(()); }
        let mut before = self.trail.len();
        if !self.solve(a, b)? {
            self.pending.push((a, b));
        }
        // Retain original IDs for backtracking. The last assignment must
        // validate every pending equation at closed levels before finish.
        while before != self.trail.len() && !self.pending.is_empty() {
            before = self.trail.len();
            for i in 0..self.pending.len() {
                let (x, y) = self.pending[i];
                self.solve(x, y)?;
            }
        }
        Ok(())
    }
    // False means blocked. Never choose an arbitrary branch of a maximum.
    fn solve(&mut self, a: u32, b: u32) -> Result<bool> {
        let (a, b) = (self.resolve(a)?, self.resolve(b)?);
        self.charge(a.offsets().len() + b.offsets().len())?;
        if a == b {
            return Ok(true);
        }
        let header = self.rigid + self.generic.len();
        let order = match (a.offsets(), b.offsets()) {
            (&[(m1, k1)], &[(m2, k2)]) if a.floor() == k1 && b.floor() == k2 && k1 == k2
                && (m1 as usize) >= self.rigid && (m1 as usize) < header && (m2 as usize) >= header => [(&b, &a), (&a, &b)],
            _ => [(&a, &b), (&b, &a)],
        };
        for (lhs, rhs) in order {
            if lhs.const_only() {
                ensure(rhs.floor() <= lhs.floor(), "universe mismatch")?;
                // Each summand must fit the bound. Tight offsets force
                // zero even when other, looser summands remain blocked.
                let mut tight = 0;
                for &(m, k) in rhs.offsets() {
                    if k == lhs.floor() && m as usize >= self.rigid {
                        self.assign(m, L::zero());
                        tight += 1;
                    }
                }
                if tight != 0 {
                    return Ok(tight == rhs.offsets().len());
                }
            }
            let &[(m, k)] = lhs.offsets() else { continue };
            if (m as usize) < self.rigid || lhs.floor() != k {
                continue;
            }
            if let Some(&(_, j)) = rhs.offsets().iter().find(|x| x.0 == m) {
                ensure(j <= k, "universe cycle")?;
                continue;
            }
            if rhs.floor() < k || rhs.offsets().iter().any(|x| x.1 < k) {
                continue;
            }
            let mut value = L::constant(rhs.floor() - k);
            for &(p, j) in rhs.offsets() {
                self.charge(1 + value.offsets().len())?;
                value = value.max(&L::param(p).add(j - k).map_err(|_| "level overflow")?);
            }
            self.assign(m, value);
            return Ok(true);
        }
        ensure(a.offsets().iter().chain(b.offsets()).any(|&(p, _)| p as usize >= self.rigid),
               "universe mismatch")?;
        Ok(false)
    }
}
impl Elab<'_, '_> {
    pub(super) fn level(&mut self, i: Index, d: usize) -> Result<u32> {
        self.level_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }
    fn level_inner(&mut self, i: Index, d: usize) -> Result<u32> {
        self.a.tick(d)?;
        let number = |x: Index| match self.ast[x].kind {
            X::Nat(n) => natural(self.ast[n]),
            _ => Err("expected level offset".into()),
        };
        match &self.ast[i].kind {
            X::Path(p) if p.len() == 1 => {
                let i = self.a.levels.params.iter().position(|&n| n == p[0].kind).ok_or("unknown level")?;
                self.a.levels.put(L::param(i as u16))
            }
            X::Hole(name) => {
                let l = self.a.levels.fresh(name.as_ref().map(|n| n.kind))?;
                let id = self.a.levels.exprs[l as usize].offsets()[0].0;
                self.a.levels.slots[id as usize].site.get_or_insert(self.ast[i].span);
                Ok(l)
            }
            X::Nat(_) => self.a.levels.put(L::constant(number(i)?)),
            X::Group(x) => self.level(*x, d + 1),
            X::Binary(Binary::Add, x, y) => {
                let l = self.level(*x, d + 1)?;
                self.a.levels.add(l, number(*y)?)
            }
            X::Call(f, args) if self.name(*f) == Some("max") && args.len() == 2 => {
                let x = self.level(args[0].kind.value, d + 1)?;
                let y = self.level(args[1].kind.value, d + 1)?;
                self.a.levels.max(x, y)
            }
            _ => Err("unsupported level".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn self_bound_retries_after_assignment() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let bound = l.max(u, 1)?;
        l.unify(bound, u)?;
        assert_eq!(l.finish(), Err("unsolved universe".into()));
        let mark = l.mark();
        assert_eq!(l.unify(u, 0), Err("universe mismatch".into()));
        l.rollback(mark);
        let two = l.add(1, 1)?;
        l.unify(u, two)?;
        assert_eq!(l.closed(bound)?, L::constant(2));
        l.finish()
    }

    #[test]
    fn zero_max_and_strict_cycle() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let v = l.fresh(None)?;
        let sum = l.add(u, 1)?;
        let strict = l.max(sum, v)?;
        assert_eq!(l.unify(strict, u), Err("universe cycle".into()));
        let both = l.max(u, v)?;
        l.unify(both, 0)?;
        assert_eq!(l.closed(u)?, L::zero());
        assert_eq!(l.closed(v)?, L::zero());
        l.finish()
    }

    #[test]
    fn long_chain_is_metered_and_cached() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let first = l.fresh(None)?;
        let mut last = first;
        for _ in 0..10_000 {
            let next = l.fresh(None)?;
            l.unify(last, next)?;
            last = next;
        }
        let mark = l.mark();
        l.unify(last, 1)?;
        l.fuel = 100;
        assert_eq!(l.closed(first), Err("fuel".into()));
        l.fuel = 100_000;
        assert_eq!(l.closed(first)?, L::constant(1));
        l.fuel = 8;
        assert_eq!(l.closed(first)?, L::constant(1));
        l.rollback(mark);
        l.fuel = 100_000;
        l.unify(last, 0)?;
        assert_eq!(l.closed(first)?, L::zero());
        l.finish()
    }

    #[test]
    fn canonical_offsets_indirect_cycle_and_rollback() -> Result<()> {
        let mut l = Levels::default();
        l.reset();
        let u = l.fresh(None)?;
        let v = l.fresh(None)?;
        let u1 = l.add(u, 1)?;
        let u2 = l.add(u1, 1)?;
        let combined = l.max(u1, u2)?;
        assert_eq!(l.resolve(combined)?.offsets(), &[(0, 2)]);
        let mark = l.mark();
        l.unify(v, u1)?;
        assert_eq!(l.unify(u, v), Err("universe cycle".into()));
        l.rollback(mark);
        l.unify(u, 1)?;
        l.unify(v, combined)?;
        assert_eq!(l.closed(v)?, L::constant(3));
        l.finish()
    }
}
