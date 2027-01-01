//! Computational lowering. No new global declarations are needed.
use super::*;

impl<A: TermArena> Work<'_, A> {
    fn is_arith_op(&self, id: u32) -> bool {
        id == self.l.add || id == self.l.mul || id == self.l.le || id == self.l.lt
    }

    fn is_nat_sub_elim(&mut self, m: A::Id, base: A::Id, step: A::Id) -> Result<bool> {
        let (tm, tb, ts) = match self.nat_sub_tpl {
            Some(tpl) => tpl,
            None => {
                let z = self.a.zero()?;
                let sample = self.a.nat_sub(z, z)?;
                let TermView::App(h, _) = self.a.view(sample) else { unreachable!() };
                let TermView::ElimNat(tm, tb, ts, _) = self.a.view(h) else { unreachable!() };
                self.nat_sub_tpl = Some((tm, tb, ts));
                (tm, tb, ts)
            }
        };
        Ok(self.a.term_eq(m, tm) && self.a.term_eq(base, tb) && self.a.term_eq(step, ts))
    }

    // Reduce only computational redexes, preserving the installed arithmetic
    // heads. The final declaration retains the original goal and telescope.
    pub(super) fn lower(&mut self, t: A::Id, depth: usize) -> Result<A::Id> {
        if let Some(&hit) = self.lowered.get(&t) {
            return Ok(hit);
        }
        self.f.tick()?;
        if depth > 512 {
            return Err(Fuel);
        }
        let next = depth + 1;
        let out = match self.a.view(t) {
            TermView::Const0(i) if self.raw_mul == Some(i) => self.a.const0(self.l.mul)?,
            TermView::Fst(p) => {
                let pair = self.lower(p, next)?;
                let TermView::Pair(_, a, _) = self.a.view(pair) else { return Err(Unsupported) };
                self.lower(a, next)?
            }
            TermView::Snd(p) => {
                let pair = self.lower(p, next)?;
                let TermView::Pair(_, _, b) = self.a.view(pair) else { return Err(Unsupported) };
                self.lower(b, next)?
            }
            TermView::ElimNat(m, base, step, x) => {
                let x = self.lower(x, next)?;
                let pred = match self.a.view(x) {
                    TermView::Zero | TermView::NatLit(0) => {
                        let out = self.lower(base, next)?;
                        self.lowered.insert(t, out);
                        return Ok(out);
                    }
                    TermView::Succ(p) => p,
                    TermView::NatLit(i) if i <= 64 => self.a.nat_lit(i - 1)?,
                    // Fast O(1) predecessor (`λ p _ => p`) without unary unfolding.
                    TermView::NatLit(i)
                        if matches!(
                            self.a.view(step),
                            TermView::Lam(_, b1)
                                if matches!(
                                    self.a.view(b1),
                                    TermView::Lam(_, b2) if matches!(self.a.view(b2), TermView::Var(1))
                                )
                        ) =>
                    {
                        let out = self.a.nat_lit(i - 1)?;
                        self.lowered.insert(t, out);
                        return Ok(out);
                    }
                    // Refuse to peel large Nat literals one-by-one in unary.
                    TermView::NatLit(_) | TermView::NatBig128(_) => return Err(Unsupported),
                    _ => return Err(Unsupported),
                };
                let ih = self.a.elim_nat(m, base, step, pred)?;
                let redex = self.a.apps(step, [pred, ih])?;
                self.lower(redex, next)?
            }
            TermView::Succ(x) => {
                let x2 = self.lower(x, next)?;
                if x2 == x { t } else { self.a.succ(x2)? }
            }
            TermView::Id(k, a, b) if matches!(self.a.view(k), TermView::Nat) => {
                let a2 = self.lower(a, next)?;
                let b2 = self.lower(b, next)?;
                if a2 == a && b2 == b { t } else { self.a.eq_nat(a2, b2)? }
            }
            TermView::Pi(d, e)
                if matches!(self.a.view(e), TermView::Empty0)
                    && (matches!(self.a.view(d), TermView::Id(k, _, _) if matches!(self.a.view(k), TermView::Nat))
                        || split_in(self.a, d).is_some_and(|(i, _, _)| i == self.l.le || i == self.l.lt)) =>
            {
                let d2 = self.lower(d, next)?;
                if d2 == d {
                    t
                } else {
                    let bot = self.a.empty0()?;
                    self.a.pi(d2, bot)?
                }
            }
            TermView::App(h, x) => {
                let is_sub = if let TermView::ElimNat(m, base, step, b) = self.a.view(h) {
                    if self.is_nat_sub_elim(m, base, step)? { Some(b) } else { None }
                } else {
                    None
                };
                if let Some(b) = is_sub {
                    let a = self.lower(x, next)?;
                    let b2 = self.lower(b, next)?;
                    let d = if a == x && b2 == b { t } else { self.a.nat_sub(a, b2)? };
                    if !self.diffs.iter().any(|&(old, _, _)| self.a.term_eq(old, d)) {
                        if self.diffs.len() == 4 {
                            return Err(Unsupported);
                        }
                        self.diffs.push((d, a, b2));
                    }
                    d
                } else {
                    let head = self.lower(h, next)?;
                    if let TermView::Lam(_, body) = self.a.view(head) {
                        let redex = self.a.subst(body, x, &mut self.f)?;
                        self.lower(redex, next)?
                    } else {
                        let arith_head = match self.a.view(head) {
                            TermView::Const0(i) => self.is_arith_op(i),
                            TermView::App(g, _) => {
                                matches!(self.a.view(g), TermView::Const0(i) if self.is_arith_op(i))
                            }
                            _ => false,
                        };
                        if !arith_head {
                            return Err(Unsupported);
                        }
                        let x2 = self.lower(x, next)?;
                        if head == h && x2 == x { t } else { self.a.app(head, x2)? }
                    }
                }
            }
            _ => t,
        };
        self.lowered.insert(t, out);
        Ok(out)
    }
}

// For d = a - b, one of b + d = a or (a + k = b and d = 0)
// suffices. Encode the alternatives as continuations into Empty.
// The proof is closed except for the installed add and succ_cong IDs.
fn difference_cases<A: TermArena>(a: &mut A, l: &Within, f: &mut k1::Fuel) -> Result<A::Id> {
    let add_c = a.const0(l.add)?;
    let succ_cong_c = a.const0(l.succ_cong)?;
    let nat = a.nat()?;
    let zero_id = a.zero()?;
    let bot = a.empty0()?;
    let v0 = a.var(0)?;
    let v1 = a.var(1)?;
    let v2 = a.var(2)?;
    let v3 = a.var(3)?;
    let v4 = a.var(4)?;
    let v5 = a.var(5)?;
    let v6 = a.var(6)?;
    let v7 = a.var(7)?;

    let property = |arena: &mut A, f: &mut k1::Fuel, b: A::Id, x: A::Id| -> Result<(A::Id, A::Id, A::Id)> {
        let d = arena.nat_sub(x, b)?;
        let bd = arena.apps(add_c, [b, d])?;
        let eq1 = arena.eq_nat(bd, x)?;
        let first = arena.pi(eq1, bot)?;
        let x2 = arena.shift(x, 2, 0, f)?;
        let b2 = arena.shift(b, 2, 0, f)?;
        let x2_v0 = arena.apps(add_c, [x2, v0])?;
        let gap = arena.eq_nat(x2_v0, b2)?;
        let d3 = arena.shift(d, 3, 0, f)?;
        let eq_d0 = arena.eq_nat(d3, zero_id)?;
        let p_eq = arena.pi(eq_d0, bot)?;
        let p_gap = arena.pi(gap, p_eq)?;
        let second = arena.pi(nat, p_gap)?;
        let s_bot = arena.pi(second, bot)?;
        let ty = arena.pi(first, s_bot)?;
        Ok((ty, first, second))
    };

    let base = {
        let (_, first, second) = property(a, f, zero_id, v0)?;
        let r2 = a.refl_nat(v2)?;
        let body = a.app(v1, r2)?;
        let inner = a.lam(second, body)?;
        let outer = a.lam(first, inner)?;
        a.lam(nat, outer)?
    };

    // b, ih, first, second
    let zero = {
        let sv1 = a.succ(v1)?;
        let (_, first, second) = property(a, f, sv1, zero_id)?;
        let sv3 = a.succ(v3)?;
        let r_sv3 = a.refl_nat(sv3)?;
        let r_z = a.refl_nat(zero_id)?;
        let body = a.apps(v0, [sv3, r_sv3, r_z])?;
        let inner = a.lam(second, body)?;
        a.lam(first, inner)?
    };

    // b, ih, a, unused inner ih, first, second. Lift each equality
    // through Succ, carrying the same gap and zero proof unchanged.
    let step = {
        let sv3 = a.succ(v3)?;
        let sv1 = a.succ(v1)?;
        let (_, first_ty, second_ty) = property(a, f, sv3, sv1)?;

        let sub_3_5 = a.nat_sub(v3, v5)?;
        let sum_5_3 = a.apps(add_c, [v5, sub_3_5])?;
        let sub_4_6 = a.nat_sub(v4, v6)?;
        let sum_6_4 = a.apps(add_c, [v6, sub_4_6])?;
        let lift1 = a.apps(succ_cong_c, [sum_6_4, v4, v0])?;
        let first_body = a.app(v2, lift1)?;
        let first_dom = a.eq_nat(sum_5_3, v3)?;
        let first_fn = a.lam(first_dom, first_body)?;

        let add_4_0 = a.apps(add_c, [v4, v0])?;
        let add_5_1 = a.apps(add_c, [v5, v1])?;
        let lift2 = a.apps(succ_cong_c, [add_5_1, v7, v0])?;
        let sec_body = a.apps(v2, [v1, lift2])?;
        let sec_dom = a.eq_nat(add_4_0, v6)?;
        let sec_inner = a.lam(sec_dom, sec_body)?;
        let second_fn = a.lam(nat, sec_inner)?;

        let body = a.apps(v4, [v3, first_fn, second_fn])?;
        let inner = a.lam(second_ty, body)?;
        a.lam(first_ty, inner)?
    };

    // b, ih, a. Inner induction only inspects a's constructor.
    let sv3 = a.succ(v3)?;
    let (next_motive, _, _) = property(a, f, sv3, v0)?;
    let zero_up = a.shift(zero, 1, 0, f)?;
    let step_up = a.shift(step, 1, 2, f)?;
    let inner_rec = a.rec_nat(next_motive, zero_up, step_up, v0)?;
    let next = a.lam(nat, inner_rec)?;

    let (outer_prop, _, _) = property(a, f, v1, v0)?;
    let motive = a.pi(nat, outer_prop)?;
    let outer_rec = a.rec_nat(motive, base, next, v0)?;
    a.lam(nat, outer_rec)
}

impl<A: TermArena> Work<'_, A> {
    // Abstract the difference only in arithmetic endpoints. After replay,
    // substitute the actual expression back before leaving this split.
    fn abstract_diff(
        &mut self,
        t: A::Id,
        d: A::Id,
        memo: &mut HashMap<A::Id, A::Id>,
    ) -> Result<A::Id> {
        if let Some(&hit) = memo.get(&t) {
            return Ok(hit);
        }
        self.f.tick()?;
        let out = if self.a.term_eq(t, d) {
            self.a.var(0)?
        } else {
            match self.a.view(t) {
                TermView::Succ(x) => {
                    let x2 = self.abstract_diff(x, d, memo)?;
                    if x2 == x { t } else { self.a.succ(x2)? }
                }
                TermView::App(h, x) => {
                    let h2 = self.abstract_diff(h, d, memo)?;
                    let x2 = self.abstract_diff(x, d, memo)?;
                    if h2 == h && x2 == x { t } else { self.a.app(h2, x2)? }
                }
                _ => t,
            }
        };
        memo.insert(t, out);
        Ok(out)
    }

    pub(super) fn cases(
        &mut self,
        bs: &[Bound<A::Id>],
        ne: &[Bound<A::Id>],
        depth: u32,
        d: A::Id,
        a: A::Id,
        b: A::Id,
    ) -> Result<A::Id> {
        // Charge the fixed recursor template as well as all substitutions.
        self.f.charge(1024)?;
        let add_c = self.a.const0(self.l.add)?;
        let mut bounds = self.under(bs)?;
        let mut rest = self.under(ne)?;
        let shifted = self.a.shift(d, 1, 0, &mut self.f)?;
        for h in bounds.iter_mut().chain(&mut rest) {
            let mut memo = HashMap::default();
            h.a = self.abstract_diff(h.a, shifted, &mut memo)?;
            h.b = self.abstract_diff(h.b, shifted, &mut memo)?;
        }
        let v0 = self.a.var(0)?;
        let v1 = self.a.var(1)?;
        let v2 = self.a.var(2)?;
        let v3 = self.a.var(3)?;
        let nat = self.a.nat()?;
        let zero = self.a.zero()?;

        // d, b+d=a
        let outer = self.local_nats.len();
        self.local_nats.push(depth + 1);
        let b1 = self.a.shift(b, 1, 0, &mut self.f)?;
        let sum = self.a.apps(add_c, [b1, v0])?;
        let a1 = self.a.shift(a, 1, 0, &mut self.f)?;
        let exact = self.a.eq_nat(sum, a1)?;
        let mut left = self.under(&bounds)?;
        let other = self.under(&rest)?;
        let lhs = self.a.shift(sum, 1, 0, &mut self.f)?;
        let rhs = self.a.shift(a, 2, 0, &mut self.f)?;
        left.extend(self.equality(lhs, rhs, v0)?);
        let first_body = self.refute(&left, &other, depth + 2)?;
        let first = self.a.lam(exact, first_body)?;

        // d, k, a+k=b, d=0
        self.local_nats.truncate(outer + 1);
        self.local_nats.push(depth + 2);
        let a2 = self.a.shift(a, 2, 0, &mut self.f)?;
        let b2 = self.a.shift(b, 2, 0, &mut self.f)?;
        let a2_v0 = self.a.apps(add_c, [a2, v0])?;
        let gap = self.a.eq_nat(a2_v0, b2)?;
        for _ in 0..3 {
            bounds = self.under(&bounds)?;
            rest = self.under(&rest)?;
        }
        let a4 = self.a.shift(a, 4, 0, &mut self.f)?;
        let lhs = self.a.apps(add_c, [a4, v2])?;
        let rhs = self.a.shift(b, 4, 0, &mut self.f)?;
        bounds.extend(self.equality(lhs, rhs, v1)?);
        bounds.extend(self.equality(v3, zero, v0)?);
        let eq_v2_0 = self.a.eq_nat(v2, zero)?;
        let sec_body = self.refute(&bounds, &rest, depth + 4)?;
        let l3 = self.a.lam(eq_v2_0, sec_body)?;
        let l2 = self.a.lam(gap, l3)?;
        let second = self.a.lam(nat, l2)?;
        self.local_nats.truncate(outer);

        let dc = difference_cases(self.a, self.l, &mut self.f)?;
        let first_sub = self.a.subst(first, d, &mut self.f)?;
        let second_sub = self.a.subst(second, d, &mut self.f)?;
        self.a.apps(dc, [b, a, first_sub, second_sub])
    }
}
