//! Each row means sum(coeff[i]*x[i]) + constant <= 0. We carry
//! nonnegative integral multipliers of the original inequalities.
use super::*;
use std::collections::BTreeSet;
type Map = BTreeMap<u32, i128>;
#[derive(Default)]
struct Linear {
    coeff: Map,
    constant: i128,
}
struct Row {
    lin: Linear,
    weights: Map,
}

fn plus(x: i128, y: i128) -> Result<i128> {
    x.checked_add(y).ok_or(Overflow)
}
fn times(x: i128, y: i128) -> Result<i128> {
    x.checked_mul(y).ok_or(Overflow)
}
fn merge(dst: &mut Map, src: &Map, k: i128) -> Result<()> {
    for (&i, &x) in src {
        let y = plus(*dst.get(&i).unwrap_or(&0), times(x, k)?)?;
        if y == 0 {
            dst.remove(&i);
        } else {
            dst.insert(i, y);
        }
    }
    Ok(())
}
impl Linear {
    fn accumulate(&mut self, other: &Self, k: i128) -> Result<()> {
        self.constant = plus(self.constant, times(other.constant, k)?)?;
        merge(&mut self.coeff, &other.coeff, k)
    }
    fn opposes(&self, other: &Self) -> bool {
        self.constant.checked_neg() == Some(other.constant) && self.coeff.len() == other.coeff.len()
            && self.coeff.iter().zip(&other.coeff).all(|((i, a), (j, b))| i == j && a.checked_neg() == Some(*b))
    }
    fn at(&self, i: u32) -> i128 {
        self.coeff.get(&i).copied().unwrap_or(0)
    }
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}

impl Work<'_> {
    fn extract(&mut self, e: &Expr, vars: &mut BTreeSet<u32>, depth: usize) -> Result<Linear> {
        self.f.tick()?;
        if depth > 64 {
            return Err(Fuel);
        }
        let mut out = Linear::default();
        match &**e {
            Var(i) => {
                vars.insert(*i);
                out.coeff.insert(*i, 1);
            }
            Zero => {}
            NatLit(k) => out.constant = (*k).into(),
            Succ(t) => {
                out = self.extract(t, vars, depth + 1)?;
                out.constant = plus(out.constant, 1)?;
            }
            _ => {
                let (id, a, b) = split(e).ok_or(Unsupported)?;
                let x = self.extract(a, vars, depth + 1)?;
                let y = self.extract(b, vars, depth + 1)?;
                self.f.charge(x.coeff.len() + y.coeff.len())?;
                if id == self.l.add {
                    out = x;
                    out.accumulate(&y, 1)?;
                } else if id != self.l.mul {
                    return Err(Unsupported);
                } else if x.coeff.is_empty() {
                    out.accumulate(&y, x.constant)?;
                } else if y.coeff.is_empty() {
                    out.accumulate(&x, y.constant)?;
                } else {
                    return Err(Nonlinear);
                }
            }
        }
        Ok(out)
    }
    pub(super) fn solve(&mut self, bs: &[Bound], depth: u32) -> Result<Expr> {
        // Keep the inexpensive Farkas path for rational contradictions.
        match self.eliminate(bs, depth, false, false) {
            Err(Unproved(None)) => self.eliminate(bs, depth, true, true),
            result => result,
        }
    }
    fn eliminate(&mut self, bs: &[Bound], depth: u32, cuts: bool, split: bool) -> Result<Expr> {
        let mut vars = BTreeSet::new();
        let mut inputs = bs.to_vec();
        let mut rows = Vec::new();
        for b in bs {
            let mut lin = self.extract(&b.a, &mut vars, 0)?;
            lin.accumulate(&self.extract(&b.b, &mut vars, 0)?, -1)?;
            rows.push(Row {
                lin,
                weights: Map::from([(rows.len() as u32, 1)]),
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
                    coeff: Map::from([(i, -1)]),
                },
                weights: Map::from([(inputs.len() as u32, 1)]),
            });
            inputs.push(Bound {
                a: z(),
                b: v(i),
                p: c(self.l.nonneg).app(v(i)),
            });
        }
        let original = inputs.len();
        if cuts {
            for row in &mut rows {
                self.cut(row, &mut inputs, original)?;
            }
        }
        let mut history = Vec::new();
        loop {
            self.f.charge(rows.len())?;
            if let Some(r) = rows
                .iter()
                .find(|r| r.lin.coeff.is_empty() && r.lin.constant > 0)
            {
                return self.replay(&inputs, &r.weights, r.lin.constant);
            }
            let Some(i) = vars.pop_first() else { break };
            let (mut pos, mut neg, mut keep) = (vec![], vec![], vec![]);
            for r in rows {
                match r.lin.at(i).cmp(&0) {
                    std::cmp::Ordering::Greater => pos.push(r),
                    std::cmp::Ordering::Less => neg.push(r),
                    _ if !r.lin.coeff.is_empty() => keep.push(r),
                    _ => {}
                }
            }
            // An equation gives the variable, and that is all it has to say.
            // Combining everything can find a shorter proof, if it isn't much.
            let many = pos.len() * neg.len() > 64;
            let given = pos.iter().filter(|_| many).enumerate().filter(|(_, p)| p.lin.at(i) == 1)
                .find_map(|(x, p)| neg.iter().position(|q| p.lin.opposes(&q.lin)).map(|y| (x, y)));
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
                    let mut lin = Linear::default();
                    let mut weights = Map::new();
                    for (r, k) in [(p, b / d), (q, a / d)] {
                        lin.accumulate(&r.lin, k)?;
                        merge(&mut weights, &r.weights, k)?;
                    }
                    if lin.coeff.is_empty() {
                        if lin.constant > 0 {
                            return self.replay(&inputs, &weights, lin.constant);
                        }
                    } else {
                        if keep.len() >= 8192 {
                            return Err(Fuel);
                        }
                        let mut row = Row { lin, weights };
                        if cuts {
                            self.cut(&mut row, &mut inputs, original)?;
                        }
                        keep.push(row);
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
        let mut model = Map::new();
        for (i, rows) in history.into_iter().rev() {
            let mut lower = 0;
            let mut upper = i128::MAX;
            for r in rows {
                self.f.charge(1 + r.coeff.len())?;
                let mut rest = r.constant;
                for (&j, &k) in &r.coeff {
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
                // splits. In particular 2*x+3*y=1 needs x<=0 or 1<=x.
                if split && upper >= 0 {
                    let k = literal(upper)?;
                    let mut next = self.under(bs)?;
                    let x = v(i.checked_add(1).ok_or(Overflow)?);
                    next.push(Bound { a: s(k.clone()), b: x.clone(), p: v(0) });
                    let high = self.eliminate(&next, depth + 1, true, false)?;
                    next.pop();
                    next.push(Bound { a: x, b: k.clone(), p: v(0) });
                    let low = self.eliminate(&next, depth + 1, true, false)?;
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

    // If g divides all variable coefficients, replace g*L+c <= 0 by
    // L+ceil(c/g) <= 0. Its strict opposite, scaled by g and added to
    // the source, leaves c mod g > 0. Exact rows need no rounding.
    fn cut(&mut self, row: &mut Row, inputs: &mut Vec<Bound>, original: usize) -> Result<()> {
        let mut g = 0;
        for &k in row.lin.coeff.values() {
            g = gcd(g, k.checked_abs().ok_or(Overflow)?);
        }
        if g <= 1 || row.lin.constant.rem_euclid(g) == 0 {
            return Ok(());
        }
        if inputs.len() - original >= 32 {
            return Err(Fuel);
        }
        let gap = row.lin.constant.rem_euclid(g);
        row.lin.constant = plus(row.lin.constant.div_euclid(g), 1)?;
        for k in row.lin.coeff.values_mut() {
            *k /= g;
        }
        let mut a = z();
        let mut b = z();
        let mut append = |k: i128, x: Option<u32>| -> Result<()> {
            let dst = if k > 0 { &mut a } else { &mut b };
            let mag = k.checked_abs().ok_or(Overflow)?;
            let t = match x {
                None => literal(mag)?,
                Some(i) if mag == 1 => v(i),
                Some(i) => c(self.l.mul).apps([literal(mag)?, v(i)]),
            };
            *dst = if matches!(**dst, Zero) { t } else { c(self.l.add).apps([t, dst.clone()]) };
            Ok(())
        };
        if row.lin.constant != 0 {
            append(row.lin.constant, None)?;
        }
        for (&i, &k) in &row.lin.coeff {
            append(k, Some(i))?;
        }
        let mut shifted = Vec::new();
        let mut weights = Map::new();
        for (&i, &k) in &row.weights {
            weights.insert(shifted.len() as u32, k);
            shifted.extend(self.under(std::slice::from_ref(&inputs[i as usize]))?);
        }
        weights.insert(shifted.len() as u32, g);
        shifted.push(Bound {
            a: s(self.f.shift(&b, 1, 0)?),
            b: self.f.shift(&a, 1, 0)?,
            p: v(0),
        });
        let contradiction = self.replay(&shifted, &weights, gap)?;
        let p = c(self.l.total).apps([b.clone(), a.clone(),
            lam(c(self.l.le).apps([s(b.clone()), a.clone()]), contradiction)]);
        row.weights = Map::from([(inputs.len() as u32, 1)]);
        inputs.push(Bound { a, b, p });
        Ok(())
    }
}
