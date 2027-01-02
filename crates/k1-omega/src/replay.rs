//! Replay weighted sums using checked scaling and distributivity.
//! Only the number of distinct variables limits a normal form's depth.
use super::*;

const MAX_TERMS: usize = 64;
// A single rewrite can allocate several paths and dozens of applications.
const REWRITE_COST: usize = 128;

#[derive(Clone, Copy)]
pub(super) struct Path<Id: Copy> {
    from: Id,
    to: Id,
    p: Id,
}

impl<Id: Copy> Path<Id> {
    fn same<A: TermArena<Id = Id>>(a: &mut A, t: Id) -> Result<Self> {
        Ok(Self { from: t, to: t, p: a.refl_nat(t)? })
    }
    /// Whether both ends are the same by computation. Such a step needs no
    /// law, since whatever uses the path compares its ends.
    #[inline]
    fn computes<A: TermArena<Id = Id>>(&self, a: &A) -> bool {
        matches!(a.view(self.p), TermView::Refl(..))
    }
    fn then<A: TermArena<Id = Id>>(self, a: &mut A, l: &Within, next: Self) -> Result<Self> {
        if next.computes(a) { return Ok(Self { to: next.to, ..self }) }
        if self.computes(a) { return Ok(Self { from: self.from, ..next }) }
        let trans = a.const0(l.trans)?;
        let p = a.apps(trans, [self.from, self.to, next.to, self.p, next.p])?;
        Ok(Self { from: self.from, to: next.to, p })
    }
    fn back<A: TermArena<Id = Id>>(self, a: &mut A, l: &Within) -> Result<Id> {
        if self.computes(a) { return Ok(self.p) }
        let sym = a.const0(l.sym)?;
        a.apps(sym, [self.from, self.to, self.p])
    }
    fn reverse<A: TermArena<Id = Id>>(self, a: &mut A, l: &Within) -> Result<Self> {
        let p = self.back(a, l)?;
        Ok(Self { from: self.to, to: self.from, p })
    }
    fn succ<A: TermArena<Id = Id>>(self, a: &mut A, l: &Within) -> Result<Self> {
        let sf = a.succ(self.from)?;
        let st = a.succ(self.to)?;
        if self.computes(a) {
            return Ok(Self { from: sf, ..Self::same(a, st)? });
        }
        let cong = a.const0(l.succ_cong)?;
        let p = a.apps(cong, [self.from, self.to, self.p])?;
        Ok(Self { from: sf, to: st, p })
    }
    fn binary<A: TermArena<Id = Id>>(a: &mut A, id: u32, law: u32, x: Self, y: Self) -> Result<Self> {
        let op = a.const0(id)?;
        let from = a.apps(op, [x.from, y.from])?;
        let to = a.apps(op, [x.to, y.to])?;
        if x.computes(a) && y.computes(a) {
            return Ok(Self { from, ..Self::same(a, to)? });
        }
        let law_c = a.const0(law)?;
        let p = a.apps(law_c, [x.from, y.from, x.to, y.to, x.p, y.p])?;
        Ok(Self { from, to, p })
    }
}

fn head_in<A: TermArena>(a: &A, t: A::Id) -> Result<(i128, u32)> {
    let (_, k, x) = split_in(a, t).ok_or(Unsupported)?;
    let TermView::Var(i) = a.view(x) else { return Err(Unsupported) };
    Ok((number_in(a, k).ok_or(Unsupported)?, i))
}

impl<A: TermArena> Work<'_, A> {
    #[inline]
    pub(super) fn add(&mut self, x: A::Id, y: A::Id) -> Result<A::Id> {
        let op = self.a.const0(self.l.add)?;
        self.a.apps(op, [x, y])
    }
    #[inline]
    pub(super) fn mul(&mut self, x: A::Id, y: A::Id) -> Result<A::Id> {
        let op = self.a.const0(self.l.mul)?;
        self.a.apps(op, [x, y])
    }

    // Normal forms are sorted sums k*x + (... + constant). Closed
    // arithmetic on NatLit is checked by conversion, never trusted.
    fn merge(&mut self, x: A::Id, y: A::Id, d: usize) -> Result<Path<A::Id>> {
        self.f.charge(REWRITE_COST)?;
        if d > MAX_TERMS {
            return Err(Fuel);
        }
        let l = self.l;
        let from = self.add(x, y)?;
        if number_in(self.a, x) == Some(0) {
            return Ok(Path { from, ..Path::same(self.a, y)? });
        }
        if number_in(self.a, y) == Some(0) {
            let az = self.a.const0(l.add_zero)?;
            let p = self.a.app(az, x)?;
            return Ok(Path { from, to: x, p });
        }
        if let (Some(i), Some(j)) = (number_in(self.a, x), number_in(self.a, y)) {
            let sum = self.literal(i.checked_add(j).ok_or(Overflow)?)?;
            return Ok(Path { from, ..Path::same(self.a, sum)? });
        }
        let left = split_in(self.a, x).map(|(_, h, _)| head_in(self.a, h)).transpose()?;
        let right = split_in(self.a, y).map(|(_, h, _)| head_in(self.a, h)).transpose()?;
        // (k*x + b) + (w*x + t) = (k+w)*x + (b+t).
        if let (Some((k, i)), Some((w, j))) = (left, right)
            && i == j
        {
            let (_, a, b) = split_in(self.a, x).ok_or(Unsupported)?;
            let (_, h, t) = split_in(self.a, y).ok_or(Unsupported)?;
            let tail = self.merge(b, t, d + 1)?;
            let pair = self.add(a, h)?;
            let rest = self.add(b, t)?;
            let b_y = self.add(b, y)?;
            let a_by = self.add(a, b_y)?;
            let assoc = self.a.const0(l.assoc)?;
            let step_p = self.a.apps(assoc, [b, y, a])?;
            let step = Path { from, to: a_by, p: step_p };
            let h_rest = self.add(h, rest)?;
            let swap_c = self.a.const0(l.swap)?;
            let swap_p = self.a.apps(swap_c, [b, h, t])?;
            let swap = Path { from: b_y, to: h_rest, p: swap_p };
            let same_a = Path::same(self.a, a)?;
            let bin1 = Path::binary(self.a, l.add, l.add_cong, same_a, swap)?;
            let step = step.then(self.a, l, bin1)?;
            let pair_rest = self.add(pair, rest)?;
            let join_p = self.a.apps(assoc, [h, rest, a])?;
            let join = Path { from: pair_rest, to: step.to, p: join_p };
            let join_rev = join.reverse(self.a, l)?;
            let step = step.then(self.a, l, join_rev)?;

            let lit_k = self.literal(k)?;
            let lit_w = self.literal(w)?;
            let vi = self.a.var(i)?;
            let kw_sum = self.add(lit_k, lit_w)?;
            let kw_mul = self.mul(kw_sum, vi)?;
            let distrib = self.aux(Aux::Distrib)?;
            let combine_p = self.a.apps(distrib, [lit_w, vi, lit_k])?;
            let combine = Path { from: kw_mul, to: pair, p: combine_p };
            let kw_lit = self.literal(k.checked_add(w).ok_or(Overflow)?)?;
            let closed = Path { from: kw_sum, ..Path::same(self.a, kw_lit)? };
            let same_vi = Path::same(self.a, vi)?;
            let reduced = Path::binary(self.a, l.mul, l.mul_cong, closed, same_vi)?;
            let comb_rev = combine.reverse(self.a, l)?;
            let sum = comb_rev.then(self.a, l, reduced)?;
            let bin2 = Path::binary(self.a, l.add, l.add_cong, sum, tail)?;
            return step.then(self.a, l, bin2);
        }
        let take_left = right.is_none()
            || matches!((left, right), (Some((_, i)), Some((_, j))) if i < j);
        let (h, tail, p) = if take_left {
            let (_, a, b) = split_in(self.a, x).ok_or(Unsupported)?;
            let tail = self.merge(b, y, d + 1)?;
            let assoc = self.a.const0(l.assoc)?;
            let p = self.a.apps(assoc, [b, y, a])?;
            (a, tail, p)
        } else {
            let (_, h, t) = split_in(self.a, y).ok_or(Unsupported)?;
            let tail = self.merge(x, t, d + 1)?;
            let swap = self.a.const0(l.swap)?;
            let p = self.a.apps(swap, [x, h, t])?;
            (h, tail, p)
        };
        let to = self.add(h, tail.from)?;
        let step = Path { from, to, p };
        let same_h = Path::same(self.a, h)?;
        let bin = Path::binary(self.a, l.add, l.add_cong, same_h, tail)?;
        step.then(self.a, l, bin)
    }

    fn scale(&mut self, k: i128, x: A::Id, d: usize) -> Result<Path<A::Id>> {
        self.f.charge(REWRITE_COST)?;
        if d > MAX_TERMS {
            return Err(Fuel);
        }
        let l = self.l;
        let f = self.literal(k)?;
        let from = self.mul(f, x)?;
        if k == 0 {
            let z = self.a.zero()?;
            let eval_mul = self.aux(Aux::EvalMul)?;
            let p = self.a.apps(eval_mul, [f, x])?;
            return Ok(Path { from, to: z, p });
        }
        if k == 1 {
            let mul_one = self.aux(Aux::MulOne)?;
            let p = self.a.app(mul_one, x)?;
            return Ok(Path { from, to: x, p });
        }
        if let Some(w) = number_in(self.a, x) {
            if w == 1 {
                let to = self.mul(x, f)?;
                let mc = self.a.const0(l.mul_comm)?;
                let cp = self.a.apps(mc, [x, f])?;
                let commute = Path { from, to, p: cp };
                let mul_one = self.aux(Aux::MulOne)?;
                let op = self.a.app(mul_one, f)?;
                let one = Path { from: commute.to, to: f, p: op };
                return commute.then(self.a, l, one);
            }
            if w == 0 {
                let z = self.a.zero()?;
                let mz = self.aux(Aux::MulZero)?;
                let p = self.a.app(mz, f)?;
                return Ok(Path { from, to: z, p });
            }
            let prod = self.literal(k.checked_mul(w).ok_or(Overflow)?)?;
            let em = self.aux(Aux::EvalMul)?;
            let p = self.a.apps(em, [f, x])?;
            return Ok(Path { from, to: prod, p });
        }
        let (_, h, t) = split_in(self.a, x).ok_or(Unsupported)?;
        let (w, i) = head_in(self.a, h)?;
        let lit_w = self.literal(w)?;
        let vi = self.a.var(i)?;
        let fw = self.mul(f, lit_w)?;
        let fw_vi = self.mul(fw, vi)?;
        let fh = self.mul(f, h)?;
        let prod_law = self.aux(Aux::Product)?;
        let fp = self.a.apps(prod_law, [lit_w, vi, f])?;
        let factor = Path { from: fw_vi, to: fh, p: fp };
        let closed = self.scale(k, lit_w, d + 1)?;
        let same_vi = Path::same(self.a, vi)?;
        let reduced = Path::binary(self.a, l.mul, l.mul_cong, closed, same_vi)?;
        let ft = self.mul(f, t)?;
        let to = self.add(factor.to, ft)?;
        let spread = self.aux(Aux::Spread)?;
        let sp = self.a.apps(spread, [f, h, t])?;
        let step = Path { from, to, p: sp };
        let fact_rev = factor.reverse(self.a, l)?;
        let left_p = fact_rev.then(self.a, l, reduced)?;
        let right_p = self.scale(k, t, d + 1)?;
        let bin = Path::binary(self.a, l.add, l.add_cong, left_p, right_p)?;
        step.then(self.a, l, bin)
    }

    fn normalize(&mut self, t: A::Id, d: usize, memo: &mut HashMap<A::Id, Path<A::Id>>) -> Result<Path<A::Id>> {
        let leaf = matches!(
            self.a.view(t),
            TermView::Zero | TermView::NatLit(_) | TermView::NatBig128(_) | TermView::Var(_)
        );
        if !leaf && let Some(&path) = memo.get(&t) {
            return Ok(path);
        }
        self.f.charge(REWRITE_COST)?;
        if d > 512 {
            return Err(Fuel);
        }
        let l = self.l;
        let out = match self.a.view(t) {
            TermView::Zero => {
                let z = self.a.zero()?;
                Path::same(self.a, z)?
            }
            TermView::NatLit(_) | TermView::NatBig128(_) => {
                let val = self.literal(number_in(self.a, t).ok_or(Overflow)?)?;
                Path::same(self.a, val)?
            }
            TermView::Var(i) => {
                if let Some(&path) = self.variables.get(&i) {
                    return Ok(path);
                }
                let one = self.literal(1)?;
                let h = self.mul(one, t)?;
                let mul_one = self.aux(Aux::MulOne)?;
                let pp = self.a.app(mul_one, t)?;
                let p = Path { from: h, to: t, p: pp };
                let z = self.a.zero()?;
                let hz = self.add(h, z)?;
                let az = self.a.const0(l.add_zero)?;
                let qp = self.a.app(az, h)?;
                let q = Path { from: hz, to: h, p: qp };
                let qp_path = q.then(self.a, l, p)?;
                let path = qp_path.reverse(self.a, l)?;
                self.variables.insert(i, path);
                return Ok(path);
            }
            TermView::Succ(x) => {
                let a = self.normalize(x, d + 1, memo)?;
                let one = self.literal(1)?;
                let end = self.merge(one, a.to, 0)?;
                let sa = a.succ(self.a, l)?;
                sa.then(self.a, l, end)?
            }
            _ => {
                let (id, x, y) = split_in(self.a, t).ok_or(Unsupported)?;
                let a = self.normalize(x, d + 1, memo)?;
                let b = self.normalize(y, d + 1, memo)?;
                if id == l.add {
                    let end = self.merge(a.to, b.to, 0)?;
                    let bin = Path::binary(self.a, id, l.add_cong, a, b)?;
                    bin.then(self.a, l, end)?
                } else {
                    let mut path = Path::binary(self.a, id, l.mul_cong, a, b)?;
                    let (_, left, right) = split_in(self.a, path.to).ok_or(Unsupported)?;
                    let end = if let Some(k) = number_in(self.a, left) {
                        self.scale(k, right, 0)?
                    } else {
                        let k = number_in(self.a, right).ok_or(Nonlinear)?;
                        let end = self.scale(k, left, 0)?;
                        let mc = self.a.const0(l.mul_comm)?;
                        let sp = self.a.apps(mc, [right, left])?;
                        let swap = Path { from: path.to, to: end.from, p: sp };
                        path = path.then(self.a, l, swap)?;
                        end
                    };
                    path.then(self.a, l, end)?
                }
            }
        };
        if !leaf {
            memo.insert(t, out);
        }
        Ok(out)
    }

    pub(super) fn replay(
        &mut self,
        inputs: &[Bound<A::Id>],
        weights: &solver::Map,
        gap: i128,
    ) -> Result<A::Id> {
        let l = self.l;
        let mut level = Vec::new();
        for (i, k) in weights.iter() {
            self.f.tick()?;
            let x = inputs[i as usize];
            level.push(if k == 1 {
                x
            } else {
                let f = self.literal(k)?;
                let a = self.mul(f, x.a)?;
                let b = self.mul(f, x.b)?;
                let scale_law = self.aux(Aux::Scale)?;
                let p = self.a.apps(scale_law, [x.a, x.b, f, x.p])?;
                Bound { a, b, p }
            });
        }
        // Balanced sums keep kernel recursion shallow even on long chains.
        let sum_c = self.a.const0(l.sum)?;
        while level.len() > 1 {
            let mut next = Vec::new();
            let mut it = level.into_iter();
            while let Some(x) = it.next() {
                if let Some(y) = it.next() {
                    let a = self.add(x.a, y.a)?;
                    let b = self.add(x.b, y.b)?;
                    let p = self.a.apps(sum_c, [y.a, y.b, x.a, x.b, x.p, y.p])?;
                    next.push(Bound { a, b, p });
                } else {
                    next.push(x);
                }
            }
            level = next;
        }
        let b = level.pop().ok_or(Unsupported)?;
        let (rhs, p) = if gap == 1 {
            (b.b, b.p)
        } else {
            let extra = self.literal(gap.checked_sub(1).ok_or(Overflow)?)?;
            let rhs = self.add(extra, b.b)?;
            let pad = self.aux(Aux::Pad)?;
            let p = self.a.apps(pad, [b.a, b.b, extra, b.p])?;
            (rhs, p)
        };
        let s_rhs = self.a.succ(rhs)?;
        let mut norm_memo = HashMap::default();
        let left = self.normalize(b.a, 0, &mut norm_memo)?;
        let right = self.normalize(s_rhs, 0, &mut norm_memo)?;

        let left_rev = left.reverse(self.a, l)?;
        let equality = right.then(self.a, l, left_rev)?;
        let cast_c = self.a.const0(l.cast)?;
        let refl_rhs = self.a.refl_nat(rhs)?;
        let bad = self.a.apps(cast_c, [s_rhs, rhs, b.a, rhs, equality.p, refl_rhs, p])?;
        let absurd = self.a.const0(l.absurd)?;
        self.a.apps(absurd, [rhs, bad])
    }
}
