//! Universe instantiation and weak-head reduction on flat nodes.
use super::*;

const MAX_PENDING: usize = 4096;
const MAX_MEMO: usize = 4096;

impl Arena {
    // Recognize the paired countdown used by Nat comparisons:
    //   λ k ih m. ElimNat M z (λ j _. ih j) m
    // Check the binder annotations too, since they determine rewrite fuel.
    // No unfolding, conversion or inspection of the discarded base.
    pub(super) fn paired_step(&self, step: E) -> bool {
        let parts = |e, tag| {
            let n = self.node(e);
            (n.tag == tag).then(|| n.operands.map(E))
        };
        let closed = |e| self.node(e).loose_bvars == 0;
        let var = |e, i| {
            let n = self.node(e);
            n.tag == Var && n.operands[0] == i
        };
        let domain = |e| {
            matches!(parts(e, App), Some([f, x, ..]) if closed(f) && var(x, 0))
        };
        if let Some([_, ih, ..]) = parts(step, Lam)
            && let Some([ty, m, ..]) = parts(ih, Lam)
            && domain(ty)
            && let Some([dom, body, ..]) = parts(m, Lam)
            && closed(dom)
            && let Some([motive, base, next, arg]) = parts(body, ElimNat)
            && closed(motive) && closed(base) && var(arg, 0)
            && let Some([pred, inner, ..]) = parts(next, Lam)
            && closed(pred)
            && let Some([ty, result, ..]) = parts(inner, Lam)
            && domain(ty)
            && let Some([f, x, ..]) = parts(result, App)
        {
            return var(f, 3) && var(x, 1);
        }
        false
    }

    pub(super) fn make_nat_types(&mut self) -> Result<(E, E)> {
        let zero = self.intern_level(&L::zero())?;
        Ok((self.make(Nat, &[])?, self.at_level(Sort, zero)?))
    }
}

impl Checker<'_> {
    pub(super) fn lift(&mut self, x: E, n: u32) -> Result<E> {
        self.db.shift_charged(x, n, 0, &mut self.f)
    }
    pub(super) fn sub(&mut self, x: E, y: E) -> Result<E> {
        let n = self.db.node(x);
        if n.loose_bvars == 0 || n.tag == Var || self.db.intern.is_none() {
            return self.db.subst_charged(x, y, &mut self.f);
        }
        const SLOTS: usize = 256;
        if self.substitutions.is_empty() {
            self.substitutions.resize(SLOTS, None);
        }
        let index = (x.0.wrapping_mul(31) ^ y.0) as usize % SLOTS;
        let slot = &mut self.substitutions[index];
        if let Some((a, b, result, cost)) = *slot
            && (a, b) == (x, y)
        {
            self.f.charge(cost)?;
            return Ok(result);
        }
        let start = self.f.spent;
        let result = self.db.subst_charged(x, y, &mut self.f)?;
        if let Ok(cost) = usize::try_from(self.f.spent - start) {
            *slot = Some((x, y, result, cost));
        }
        Ok(result)
    }
    // Reuse the two closed types across declarations even in flat mode.
    pub(super) fn nat_types(&mut self) -> Result<(E, E)> {
        if let Some(ids) = self.nat_types {
            return Ok(ids);
        }
        let ids = self.db.make_nat_types()?;
        self.nat_types = Some(ids);
        Ok(ids)
    }
    pub(super) fn universe(&mut self, l: L) -> Result<E> {
        let i = self.db.intern_level(&l)?;
        self.db.at_level(Sort, i)
    }
    pub(super) fn level<'a>(db: &'a Arena, params: u16, i: u32, fuel: &mut impl Charge) -> Result<&'a L> {
        fuel.tick()?;
        let l = db.level_ref(i, fuel)?;
        if l.offsets().iter().any(|&(p, _)| p >= params) {
            return Err(Error::Level);
        }
        Ok(l)
    }
    pub(super) fn constant(&mut self, n: Node, unfold: bool) -> Result<Option<E>> {
        let i = n.operands[0];
        let entry = self.db.prefix.get(i as usize).ok_or(Error::Unknown(i))?;
        let ls = self.db.arguments(n);
        if ls.len() != usize::from(entry.params) {
            return Err(Error::Level);
        }
        let root = if unfold { entry.body } else { Some(entry.ty) };
        if ls.is_empty() {
            return Ok(root);
        }
        let args = ls
            .iter()
            .map(|&i| Self::level(self.db, self.params, i, &mut self.f).cloned())
            .collect::<Result<Vec<_>>>()?;
        root.map(|e| self.instantiate(e, &args, &mut HashMap::new()))
            .transpose()
    }
    pub(super) fn instantiate(&mut self, e: E, args: &[L], memo: &mut HashMap<E, E>) -> Result<E> {
        if let Some(&v) = memo.get(&e) {
            return Ok(v);
        }
        self.f.enter()?;
        self.f.tick()?;
        let mut n = self.db.node(e);
        let mut ls = vec![];
        match n.tag {
            Const => {
                self.f.charge(self.db.arguments(n).len())?;
                ls = self.db.arguments(n).to_vec();
            }
            Sort | Unit | Triv | Empty | SEmpty => ls.push(n.operands[0]),
            _ => {
                for i in &mut n.operands[..n.tag.arity()] {
                    *i = self.instantiate(E(*i), args, memo)?.0;
                }
            }
        }
        for i in &mut ls {
            let level = self.db.level_ref(*i, &mut self.f)?;
            let l = level.subst_metered(args, &mut self.f.fuel)?;
            // k1::LevelExpr::subst_metered charges one per input offset,
            // referenced argument offset and canonical output offset.
            self.f.spent += (level.offsets().len() + l.offsets().len()) as u64;
            for &(p, _) in level.offsets() {
                self.f.spent += args[p as usize].offsets().len() as u64;
            }
            *i = self.db.intern_level(&l)?.0;
        }
        if n.tag != Const
            && let Some(&i) = ls.first()
        {
            n.operands[0] = i;
        }
        let out = self.db.push(n.tag, n.operands, &ls)?;
        memo.insert(e, out);
        self.f.leave();
        Ok(out)
    }
    #[inline]
    /// Call by name. Demand only the head and saturated eliminator targets.
    /// Arithmetic shortcuts must preserve discarded arguments' laziness.
    pub(super) fn whnf(&mut self, e: E) -> Result<E> {
        self.f.enter()?;
        // Already-normal heads need no application stack. Keep the same
        // depth check and head step as the general reduction loop.
        if !matches!(
            self.db.node(e).tag,
            App | Const | Fst | Snd | J | ElimSquash | UnsquashEmpty | ElimNat
        ) {
            self.f.tick()?;
            self.f.leave();
            return Ok(e);
        }
        self.reduce_head(e)
    }
    fn reduce_head(&mut self, mut e: E) -> Result<E> {
        let mut stack = vec![];
        // Each suspended eliminator owns its unapplied arguments. Descent
        // costs a head tick and each frame resumes at most once. Bound heap
        // nesting separately from the 160 recursive Rust calls.
        let mut pending = Vec::new();
        // Only complete, empty-spine demands share answers. IDs are exact
        // within this call (fixed prefix and parameters, no scratch reset).
        // A hit still resumes the original frame, even for stuck targets.
        let mut memo = HashMap::<E, (E, usize, usize)>::new();
        let mut peak = 0;
        'reduce: loop {
            self.f.tick()?;
            let n = self.db.node(e);
            let [a, b, c, d] = n.operands.map(E);
            let target = match n.tag {
                App => {
                    stack.push(b);
                    e = a;
                    continue;
                }
                Lam if !stack.is_empty() => {
                    e = self.sub(b, stack.pop().unwrap())?;
                    continue;
                }
                Const => {
                    if let Some(body) = self.constant(n, true)? {
                        e = body;
                        continue;
                    }
                    match self.db.kinds.get(&a.0) {
                        Some(nominal::Kind::Rec {
                            prefix, indices, ..
                        }) => stack.iter().rev().nth(prefix + indices).copied(),
                        Some(nominal::Kind::StructProj { params: target, .. })
                        | Some(nominal::Kind::Proj { target, .. }) => {
                            stack.iter().rev().nth(*target).copied()
                        }
                        _ => None,
                    }
                }
                Fst | Snd | UnsquashEmpty => Some(a),
                J | ElimSquash => Some(c),
                ElimNat => Some(d),
                _ => None,
            };
            if let Some(t) = target {
                if pending.len() >= MAX_PENDING {
                    return Err(Error::Depth);
                }
                if let Some(&(head, cost, depth)) = memo.get(&t)
                    && pending.len() + depth <= MAX_PENDING
                {
                    self.f.charge(cost)?;
                    peak = peak.max(depth);
                    if let Some(next) = self.resume(n, &mut stack, head)? {
                        e = next;
                        continue;
                    }
                } else {
                    pending.push((e, stack, t, self.f.spent, peak));
                    peak = 0;
                    e = t;
                    stack = vec![];
                    continue;
                }
            }
            loop {
                let scrut = stack
                    .into_iter()
                    .rev()
                    .try_fold(e, |f, x| self.db.make(App, &[f, x]))?;
                let Some(frame) = pending.pop() else {
                    self.f.leave();
                    return Ok(scrut);
                };
                let (outer, args, t, start, previous) = frame;
                (e, stack) = (outer, args);
                let depth = peak + 1;
                peak = previous.max(depth);
                if let Ok(cost) = usize::try_from(self.f.spent - start)
                    && cost > 1
                    && memo.len() < MAX_MEMO
                {
                    memo.insert(t, (scrut, cost, depth));
                }
                if let Some(next) = self.resume(self.db.node(e), &mut stack, scrut)? {
                    e = next;
                    continue 'reduce;
                }
                // Stuck: retain the original operand, as for neutral spines.
            }
        }
    }

    fn resume(&mut self, n: Node, stack: &mut Vec<E>, scrut: E) -> Result<Option<E>> {
        let [a, b, c, _] = n.operands.map(E);
        let s = self.db.node(scrut);
        let [lo, hi, ..] = s.operands;
        Ok(Some(match (n.tag, s.tag) {
            (Const, _) => {
                self.f.charge(stack.len())?;
                stack.reverse();
                let step = self.iota(n, stack, scrut)?;
                stack.reverse();
                let Some((value, used)) = step else {
                    return Ok(None);
                };
                stack.truncate(stack.len() - used);
                value
            }
            (Fst, Pair) | (UnsquashEmpty, MkSquash) => E(hi),
            (Snd, Pair) => E(s.operands[2]),
            (J, Refl) => b,
            (ElimSquash, MkSquash) => self.db.make(App, &[b, E(hi)])?,
            (ElimNat, Zero) => b,
            (ElimNat, NatLit) if wide(lo, hi) == 0 => b,
            (ElimNat, Succ | NatLit) => {
                // The outer successor has already been demanded. Only
                // batch literal pairs, leaving the first zero to the normal
                // rules. Each pair reduces to the same eliminator on the
                // two predecessors. Closedness keeps both IH lifts free.
                if s.tag == NatLit && n.loose_bvars == 0
                    && let Some(last) = stack.last_mut()
                    && self.db.paired_step(c)
                    && let other = self.db.node(*last)
                    && other.tag == NatLit
                {
                    let x = wide(lo, hi);
                    let y = wide(other.operands[0], other.operands[1]);
                    // Limit each batch to one representable fuel charge,
                    // including on platforms where usize is narrower than u64.
                    let pairs = x.min(y).min((usize::MAX / 26) as u64);
                    if pairs > 0 {
                        // Ten head ticks (two already paid), plus the five
                        // beta rewrites visiting 3, 6, 2, 5 and 0 open nodes.
                        self.f.charge(pairs as usize * 26 - 2)?;
                        *last = self.db.literal(y - pairs)?;
                        let rest = self.db.literal(x - pairs)?;
                        return self.db.make(ElimNat, &[a, b, c, rest]).map(Some);
                    }
                }
                let pred = if s.tag == Succ {
                    E(lo)
                } else {
                    self.db.literal(wide(lo, hi) - 1)?
                };
                let ih = self.db.make(ElimNat, &[a, b, c, pred])?;
                stack.push(ih);
                stack.push(pred);
                c
            }
            _ => return Ok(None),
        }))
    }
}

#[test]
fn substitution_hits_charge_full_cost_and_check_both_ids() {
    let mut db = Arena::new(true);
    let var = db.var(0).unwrap();
    let open = db.make(Succ, &[var]).unwrap();
    let a = db.literal(0).unwrap();
    // Force the same direct-mapped slot with a different argument.
    let mut b = a;
    for i in 1..=256 {
        b = db.literal(i).unwrap();
    }
    let mut checker = db.checker(0, Fuel::new(1000));
    let first = checker.sub(open, a).unwrap();
    let cost = checker.f.spent;
    assert!(cost > 0);
    assert_eq!(checker.sub(open, a).unwrap(), first);
    assert_eq!(checker.f.spent, 2 * cost);
    assert_ne!(checker.sub(open, b).unwrap(), first);
    assert_eq!(checker.sub(open, a).unwrap(), first);
    checker.f.fuel = Fuel::new(cost - 1);
    assert_eq!(checker.sub(open, a), Err(Error::Fuel));
}
