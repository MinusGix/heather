//! Each row means sum(coeff[i]*x[i]) + constant <= 0. We carry
//! nonnegative integral multipliers of the original inequalities.
use super::*;
use std::collections::BTreeSet;
/// Numbers other than zero, in the order of what they belong to. Rows are
/// short, and adding two walks both anyway.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Map(Vec<(u32, i128)>);
impl Map {
    fn one(i: u32, k: i128) -> Self { Self(vec![(i, k)]) }
    fn at(&self, i: u32) -> i128 { self.0.binary_search_by_key(&i, |x| x.0).map_or(0, |n| self.0[n].1) }
    fn len(&self) -> usize { self.0.len() }
    fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (u32, i128)> { self.0.iter().copied() }
}
#[derive(Clone, Default)]
struct Linear {
    coeff: Map,
    constant: i128,
}
struct Row {
    lin: Linear,
    weights: Map,
}
/// A row divided by `factor` and rounded. `weights` give the row that it
/// comes from, whose constant leaves `gap` when it is divided.
struct Rounded {
    lin: Linear,
    weights: Map,
    factor: i128,
    gap: i128,
}
/// Most cuts turn out not to matter, so only the ones that a contradiction
/// uses are proved.
struct Inputs {
    given: Vec<Bound>,
    cuts: Vec<Rounded>,
}
const MAX_CUTS: usize = 4096;
const MAX_PROVED_CUTS: usize = 32;

fn plus(x: i128, y: i128) -> Result<i128> {
    x.checked_add(y).ok_or(Overflow)
}
fn times(x: i128, y: i128) -> Result<i128> {
    x.checked_mul(y).ok_or(Overflow)
}
/// `x * a + y * b`
fn combine(a: &Map, x: i128, b: &Map, y: i128) -> Result<Map> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut left, mut right) = (a.iter().peekable(), b.iter().peekable());
    loop {
        let (i, k) = match (left.peek().copied(), right.peek().copied()) {
            (None, None) => return Ok(Map(out)),
            (Some((i, k)), Some((j, w))) if i == j => { left.next(); right.next(); (i, plus(times(k, x)?, times(w, y)?)?) }
            (Some((i, k)), other) if other.is_none_or(|(j, _)| i < j) => { left.next(); (i, times(k, x)?) }
            (_, Some((j, w))) => { right.next(); (j, times(w, y)?) }
            (Some(_), None) => unreachable!(),
        };
        if k != 0 { out.push((i, k)) }
    }
}
impl Linear {
    fn combine(a: &Self, x: i128, b: &Self, y: i128) -> Result<Self> {
        let constant = plus(times(a.constant, x)?, times(b.constant, y)?)?;
        Ok(Self { coeff: combine(&a.coeff, x, &b.coeff, y)?, constant })
    }
    fn times(self, k: i128) -> Result<Self> {
        if k == 1 { return Ok(self) }
        Self::combine(&self, k, &Self::default(), 0)
    }
    fn opposes(&self, other: &Self) -> bool {
        self.constant.checked_neg() == Some(other.constant) && self.coeff.len() == other.coeff.len()
            && self.coeff.iter().zip(other.coeff.iter()).all(|((i, a), (j, b))| i == j && a.checked_neg() == Some(b))
    }
    fn at(&self, i: u32) -> i128 { self.coeff.at(i) }
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}

impl Work<'_> {
    fn extract(
        &mut self,
        e: &Expr,
        vars: &mut BTreeSet<u32>,
        depth: usize,
        memo: &mut HashMap<usize, (Linear, Vec<u32>)>,
    ) -> Result<Linear> {
        let leaf = matches!(&**e, Var(_) | Zero | NatLit(_) | NatBig(_));
        let key = dag::ptr(e);
        if !leaf && let Some((lin, cached_vars)) = memo.get(&key) {
            vars.extend(cached_vars.iter().copied());
            return Ok(lin.clone());
        }
        self.f.tick()?;
        if depth > 512 {
            return Err(Fuel);
        }
        let mut out = Linear::default();
        let mut local_vars = BTreeSet::new();
        let target_vars = if leaf { &mut *vars } else { &mut local_vars };
        match &**e {
            Var(i) => {
                target_vars.insert(*i);
                out.coeff = Map::one(*i, 1);
            }
            Zero => {}
            NatLit(_) | NatBig(_) => out.constant = number(e).ok_or(Overflow)?,
            Succ(t) => {
                out = self.extract(t, target_vars, depth + 1, memo)?;
                out.constant = plus(out.constant, 1)?;
            }
            _ => {
                let (id, a, b) = split(e).ok_or(Unsupported)?;
                let x = self.extract(a, target_vars, depth + 1, memo)?;
                let y = self.extract(b, target_vars, depth + 1, memo)?;
                self.f.charge(x.coeff.len() + y.coeff.len())?;
                if id == self.l.add {
                    out = Linear::combine(&x, 1, &y, 1)?;
                } else if id != self.l.mul {
                    return Err(Unsupported);
                } else if x.coeff.is_empty() {
                    out = y.times(x.constant)?;
                } else if y.coeff.is_empty() {
                    out = x.times(y.constant)?;
                } else {
                    return Err(Nonlinear);
                }
            }
        }
        if !leaf {
            let collected: Vec<u32> = local_vars.into_iter().collect();
            vars.extend(collected.iter().copied());
            memo.insert(key, (out.clone(), collected));
        }
        Ok(out)
    }
    pub(super) fn solve(&mut self, bs: &[Bound], depth: u32) -> Result<Expr> {
        // Keep the inexpensive Farkas path for rational contradictions.
        match self.eliminate(bs, depth, false, false, None) {
            Err(Unproved(None)) => self.eliminate(bs, depth, true, true, None),
            result => result,
        }
    }
    fn eliminate(&mut self, bs: &[Bound], depth: u32, cuts: bool, split: bool, mut first: Option<u32>) -> Result<Expr> {
        let mut vars = BTreeSet::new();
        let mut inputs = bs.to_vec();
        let mut rows = Vec::new();
        let mut extract_memo = HashMap::default();
        for b in bs {
            let low = self.extract(&b.a, &mut vars, 0, &mut extract_memo)?;
            let high = self.extract(&b.b, &mut vars, 0, &mut extract_memo)?;
            let lin = Linear::combine(&low, 1, &high, -1)?;
            rows.push(Row {
                lin,
                weights: Map::one(rows.len() as u32, 1),
            });
        }
        // Only explicitly introduced difference witnesses are local Nats.
        for &i in &vars {
            if i < depth && !self.local_nats.contains(&(depth - i)) {
                return Err(Unsupported);
            }
            let index = i.saturating_sub(depth);
            if i >= depth && !matches!(
                self.ctx.iter().rev().nth(index as usize).map(|e| &**e),
                Some(Nat)
            ) {
                return Err(Unsupported);
            }
            rows.push(Row {
                lin: Linear {
                    constant: 0,
                    coeff: Map::one(i, -1),
                },
                weights: Map::one(inputs.len() as u32, 1),
            });
            inputs.push(Bound {
                a: z(),
                b: v(i),
                p: c(self.l.nonneg).app(v(i)),
            });
        }
        let mut inputs = Inputs { given: inputs, cuts: vec![] };
        let mut start = Vec::new();
        for row in rows {
            self.keep(row, &mut start, &mut inputs, cuts)?;
        }
        let mut rows = start;
        let mut history = Vec::new();
        loop {
            self.f.charge(rows.len())?;
            if let Some(r) = rows
                .iter()
                .find(|r| r.lin.coeff.is_empty() && r.lin.constant > 0)
            {
                return self.contradiction(&inputs, &r.weights, r.lin.constant);
            }
            let Some(i) = (if let Some(i) = first.take() { Some(i) } else if cuts { self.exact(&rows, &vars)? } else { vars.first().copied() }) else { break };
            vars.remove(&i);
            let (mut pos, mut neg, mut keep) = (vec![], vec![], vec![]);
            for r in rows {
                match r.lin.at(i).cmp(&0) {
                    std::cmp::Ordering::Greater => pos.push(r),
                    std::cmp::Ordering::Less => neg.push(r),
                    _ if !r.lin.coeff.is_empty() => keep.push(r),
                    _ => {}
                }
            }
            // An equation gives the variable's value, so the other rows only
            // have to be combined with it and not with each other. Combining
            // everything can find a shorter proof if there isn't much. With
            // cuts, the extra rows get in the way of the ones that matter.
            let mut given: Option<(usize, usize)> = None;
            for (x, p) in pos.iter().enumerate().filter(|_| cuts || pos.len() * neg.len() > 64) {
                for (y, q) in neg.iter().enumerate() {
                    self.f.tick()?;
                    if p.lin.opposes(&q.lin) && given.is_none_or(|(b, _)| p.lin.at(i) < pos[b].lin.at(i)) {
                        given = Some((x, y));
                    }
                }
            }
            for (x, p) in pos.iter().enumerate() {
                for (y, q) in neg.iter().enumerate() {
                    if given.is_some_and(|g| (x == g.0) == (y == g.1)) { continue }
                    self.f.charge(
                        1 + p.lin.coeff.len()
                            + q.lin.coeff.len()
                            + p.weights.len()
                            + q.weights.len(),
                    )?;
                    let a = p.lin.at(i);
                    let b = q.lin.at(i).checked_neg().ok_or(Overflow)?;
                    let d = gcd(a, b);
                    let lin = Linear::combine(&p.lin, b / d, &q.lin, a / d)?;
                    let weights = combine(&p.weights, b / d, &q.weights, a / d)?;
                    if lin.coeff.is_empty() {
                        if lin.constant > 0 {
                            return self.contradiction(&inputs, &weights, lin.constant);
                        }
                    } else {
                        if keep.len() >= 8192 {
                            return Err(Fuel);
                        }
                        self.keep(Row { lin, weights }, &mut keep, &mut inputs, cuts)?;
                    }
                }
            }
            history.push((
                i,
                pos.into_iter()
                    .chain(neg)
                    .map(|r| r.lin)
                    .collect::<Vec<_>>(),
            ));
            rows = keep;
        }
        // Choose the least integral lower bound in reverse elimination order.
        // Recheck upper bounds too: a rational solution need not be a Nat model.
        let mut model: BTreeMap<u32, i128> = BTreeMap::new();
        for (i, rows) in history.into_iter().rev() {
            let mut lower = 0;
            let mut upper = i128::MAX;
            for r in rows {
                self.f.charge(1 + r.coeff.len())?;
                let mut rest = r.constant;
                for (j, k) in r.coeff.iter() {
                    if i != j {
                        rest = plus(rest, times(k, model[&j])?)?;
                    }
                }
                let k = r.at(i);
                if k < 0 {
                    let d = k.checked_neg().ok_or(Overflow)?;
                    lower = lower.max(plus(
                        rest.div_euclid(d),
                        i128::from(rest.rem_euclid(d) != 0),
                    )?);
                } else {
                    upper = upper.min(rest.checked_neg().ok_or(Overflow)?.div_euclid(k));
                }
            }
            if lower > upper {
                // Fix one fractional interval by splitting at its floor.
                // Both children rerun elimination with cuts, without further
                // splits, and start with the variable that is now bounded.
                // In particular 2*x+3*y=1 needs x<=0 or 1<=x.
                if split && upper >= 0 {
                    let k = self.literal(upper)?;
                    let mut next = self.under(bs)?;
                    let x = v(i.checked_add(1).ok_or(Overflow)?);
                    next.push(Bound { a: s(k.clone()), b: x.clone(), p: v(0) });
                    let high = self.eliminate(&next, depth + 1, true, false, Some(i + 1))?;
                    next.pop();
                    next.push(Bound { a: x, b: k.clone(), p: v(0) });
                    let low = self.eliminate(&next, depth + 1, true, false, Some(i + 1))?;
                    let lt = c(self.l.le).apps([s(k.clone()), v(i)]);
                    let le = c(self.l.le).apps([v(i), k.clone()]);
                    let bound = c(self.l.total).apps([k, v(i), lam(lt, high)]);
                    return Ok(lam(le, low).app(bound));
                }
                return Err(Unproved(None));
            }
            model.insert(i, lower);
        }
        Err(Unproved(Some(
            model.into_iter().filter(|(i, _)| *i >= depth).map(|(i, x)| (i - depth, x)).collect(),
        )))
    }

    // Eliminating a variable loses no integer solutions when it has
    // coefficient one in all its upper bounds or in all its lower bounds, or
    // in an equation, which gives its value: `n = 4 * a`.
    // Take such a variable first, and then the one that makes the fewest rows.
    fn exact(&mut self, rows: &[Row], vars: &BTreeSet<u32>) -> Result<Option<u32>> {
        let mut best = None;
        for &i in vars {
            self.f.charge(rows.len())?;
            let (mut above, mut below, mut high, mut low) = (0usize, 0usize, 1, -1);
            for r in rows {
                let k = r.lin.at(i);
                if k > 0 { above += 1; high = high.max(k); }
                if k < 0 { below += 1; low = low.min(k); }
            }
            low = low.checked_neg().ok_or(Overflow)?;
            let whole = high == 1 || low == 1 || {
                self.f.charge(above * below)?;
                rows.iter().filter(|p| p.lin.at(i) == 1).any(|p| rows.iter().any(|q| p.lin.opposes(&q.lin)))
            };
            let rank = (!whole, above * below, i);
            if best.is_none_or(|b| rank < b) { best = Some(rank) }
        }
        Ok(best.map(|b| b.2))
    }

    /// Add a row unless a row with the same variables says at least as much.
    fn keep(&mut self, mut row: Row, rows: &mut Vec<Row>, inputs: &mut Inputs, cuts: bool) -> Result<()> {
        let rounded = if cuts { round(&mut row)? } else { None };
        self.f.charge(rows.len())?;
        if let Some(old) = rows.iter().position(|r| r.lin.coeff == row.lin.coeff) {
            if rows[old].lin.constant >= row.lin.constant { return Ok(()) }
            rows.swap_remove(old);
        }
        if let Some(cut) = rounded {
            if inputs.cuts.len() >= MAX_CUTS {
                return Err(Fuel);
            }
            row.weights = Map::one((inputs.given.len() + inputs.cuts.len()) as u32, 1);
            inputs.cuts.push(cut);
        }
        rows.push(row);
        Ok(())
    }

    /// Prove the cuts behind a contradictory sum, and then the sum.
    fn contradiction(&mut self, inputs: &Inputs, weights: &Map, gap: i128) -> Result<Expr> {
        let given = inputs.given.len() as u32;
        // A cut only builds on earlier ones.
        let mut used: BTreeSet<u32> = weights.iter().map(|x| x.0).filter(|&i| i >= given).collect();
        let mut next = used.last().copied();
        while let Some(i) = next {
            self.f.tick()?;
            used.extend(inputs.cuts[(i - given) as usize].weights.iter().map(|x| x.0).filter(|&i| i >= given));
            next = used.range(..i).next_back().copied();
        }
        if used.len() > MAX_PROVED_CUTS {
            return Err(Fuel);
        }
        let mut proved = BTreeMap::new();
        for i in used {
            let bound = self.cut(&inputs.cuts[(i - given) as usize], inputs, &proved)?;
            proved.insert(i, bound);
        }
        let (bounds, weights) = select(inputs, &proved, weights);
        self.replay(&bounds, &weights, gap)
    }

    // If g divides all variable coefficients, replace g*L+c <= 0 by
    // L+ceil(c/g) <= 0. Its strict opposite, scaled by g and added to
    // the source, leaves c mod g > 0. Exact rows need no rounding.
    fn cut(&mut self, cut: &Rounded, inputs: &Inputs, proved: &BTreeMap<u32, Bound>) -> Result<Bound> {
        let mut a = z();
        let mut b = z();
        let mut append = |k: i128, x: Option<u32>| -> Result<()> {
            let dst = if k > 0 { &mut a } else { &mut b };
            let mag = k.checked_abs().ok_or(Overflow)?;
            let t = match x {
                None => self.literal(mag)?,
                Some(i) if mag == 1 => v(i),
                Some(i) => c(self.l.mul).apps([self.literal(mag)?, v(i)]),
            };
            *dst = if matches!(**dst, Zero) { t } else { c(self.l.add).apps([t, dst.clone()]) };
            Ok(())
        };
        if cut.lin.constant != 0 {
            append(cut.lin.constant, None)?;
        }
        for (i, k) in cut.lin.coeff.iter() {
            append(k, Some(i))?;
        }
        let (bounds, mut weights) = select(inputs, proved, &cut.weights);
        let mut shifted = self.under(&bounds)?;
        weights.0.push((shifted.len() as u32, cut.factor));
        shifted.push(Bound {
            a: s(dag::shift(&mut self.f, &b, 1, 0)?),
            b: dag::shift(&mut self.f, &a, 1, 0)?,
            p: v(0),
        });
        let contradiction = self.replay(&shifted, &weights, cut.gap)?;
        let p = c(self.l.total).apps([b.clone(), a.clone(),
            lam(c(self.l.le).apps([s(b.clone()), a.clone()]), contradiction)]);
        Ok(Bound { a, b, p })
    }
}

fn round(row: &mut Row) -> Result<Option<Rounded>> {
    let mut g = 0;
    for (_, k) in row.lin.coeff.iter() {
        g = gcd(g, k.checked_abs().ok_or(Overflow)?);
    }
    if g <= 1 || row.lin.constant.rem_euclid(g) == 0 {
        return Ok(None);
    }
    let gap = row.lin.constant.rem_euclid(g);
    row.lin.constant = plus(row.lin.constant.div_euclid(g), 1)?;
    for (_, k) in &mut row.lin.coeff.0 { *k /= g; }
    Ok(Some(Rounded { lin: row.lin.clone(), weights: row.weights.clone(), factor: g, gap }))
}

/// The bounds that `weights` use, and the weights counted from the first.
fn select(inputs: &Inputs, proved: &BTreeMap<u32, Bound>, weights: &Map) -> (Vec<Bound>, Map) {
    let given = |i: u32| inputs.given.get(i as usize).unwrap_or_else(|| &proved[&i]).clone();
    (weights.iter().map(|x| given(x.0)).collect(), Map(weights.iter().enumerate().map(|(i, x)| (i as u32, x.1)).collect()))
}
