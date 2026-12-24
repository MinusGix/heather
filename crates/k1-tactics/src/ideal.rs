//! Write a polynomial as a combination of others.
//!
//! `ring(h1, h2)` proves `a ≈ b` when `a - b = c1 * (l1 - r1) + c2 * (l2 - r2)`.
//! This finds the `c`. Nothing here is trusted: the proof that uses them is
//! checked, so a mistake only makes `ring` fail.
use std::collections::BTreeMap;

/// The powers of the atoms, larger degrees first.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Power(u32, Vec<u32>);

/// A polynomial with integer coefficients, none of them zero.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Poly(BTreeMap<Power, i128>);

impl Power {
    fn new(mut powers: Vec<u32>) -> Self {
        while powers.last() == Some(&0) { powers.pop(); }
        Power(powers.iter().sum(), powers)
    }
    fn at(&self, i: usize) -> u32 { self.1.get(i).copied().unwrap_or(0) }
    fn zip(&self, o: &Self, f: impl Fn(u32, u32) -> u32) -> Self {
        Self::new((0..self.1.len().max(o.1.len())).map(|i| f(self.at(i), o.at(i))).collect())
    }
    fn divides(&self, o: &Self) -> bool { (0..self.1.len()).all(|i| self.at(i) <= o.at(i)) }
}

impl Poly {
    pub fn constant(n: i128) -> Self { Self::term(n, Power::new(vec![])) }
    pub fn atom(i: usize) -> Self {
        let mut powers = vec![0; i + 1];
        powers[i] = 1;
        Self::term(1, Power::new(powers))
    }
    pub fn is_zero(&self) -> bool { self.0.is_empty() }
    /// Each term's coefficient, and the power of each atom.
    pub fn terms(&self) -> impl Iterator<Item = (i128, &[u32])> { self.0.iter().rev().map(|(p, &c)| (c, &p.1[..])) }

    fn term(c: i128, p: Power) -> Self { Poly(if c == 0 { BTreeMap::new() } else { BTreeMap::from([(p, c)]) }) }
    fn lead(&self) -> Option<(&Power, i128)> { self.0.last_key_value().map(|(p, &c)| (p, c)) }

    /// `self + c * p * o`. `None` when a coefficient gets too large.
    fn plus(&self, c: i128, p: &Power, o: &Self) -> Option<Self> {
        let mut out = self.clone();
        for (q, &k) in &o.0 {
            let q = p.zip(q, |a, b| a + b);
            let sum = out.0.get(&q).copied().unwrap_or(0).checked_add(k.checked_mul(c)?)?;
            if sum == 0 { out.0.remove(&q); } else { out.0.insert(q, sum); }
        }
        Some(out)
    }
    pub fn add(&self, o: &Self) -> Option<Self> { self.plus(1, &Power::new(vec![]), o) }
    pub fn sub(&self, o: &Self) -> Option<Self> { self.plus(-1, &Power::new(vec![]), o) }
    pub fn mul(&self, o: &Self) -> Option<Self> {
        self.0.iter().try_fold(Self::default(), |sum, (p, &c)| sum.plus(c, p, o))
    }
}

/// A polynomial with the combination of the given ones that it is.
#[derive(Clone)]
struct Known { poly: Poly, from: Vec<Poly> }

impl Known {
    fn plus(&self, c: i128, p: &Power, o: &Self) -> Option<Self> {
        Some(Known {
            poly: self.poly.plus(c, p, &o.poly)?,
            from: self.from.iter().zip(&o.from).map(|(a, b)| a.plus(c, p, b)).collect::<Option<_>>()?,
        })
    }

    /// Cancel every term that is a multiple of a leading term.
    fn reduce(mut self, basis: &[Self], budget: &mut usize) -> Option<Self> {
        'again: loop {
            for (p, &c) in self.poly.0.iter().rev() {
                for b in basis {
                    let (q, k) = b.poly.lead()?;
                    if c % k != 0 || !q.divides(p) { continue }
                    *budget = budget.checked_sub(1 + b.poly.0.len())?;
                    self = self.plus(-(c / k), &p.zip(q, |a, b| a - b), b)?;
                    continue 'again
                }
            }
            return Some(self)
        }
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 { (a, b) = (b, a % b); }
    a.abs().max(1)
}

/// Find `c` with `goal = c[0] * given[0] + c[1] * given[1] + …`. This is
/// Buchberger's algorithm, stopped as soon as the goal reduces to zero.
pub fn combination(goal: &Poly, given: &[Poly]) -> Option<Vec<Poly>> {
    let mut budget = 200_000;
    let none = vec![Poly::default(); given.len()];
    let mut basis: Vec<Known> = vec![];
    let mut queue: std::collections::VecDeque<_> = given.iter().enumerate().map(|(i, p)| {
        let mut from = none.clone();
        from[i] = Poly::constant(1);
        Known { poly: p.clone(), from }
    }).collect();
    let mut left = Known { poly: goal.clone(), from: none };
    loop {
        left = left.reduce(&basis, &mut budget)?;
        if left.poly.is_zero() {
            let zero = Poly::default();
            return left.from.iter().map(|p| zero.sub(p)).collect()
        }
        let new = loop {
            let next = queue.pop_front()?.reduce(&basis, &mut budget)?;
            if !next.poly.is_zero() { break next }
        };
        let (p, c) = new.poly.lead()?;
        for b in &basis {
            let (q, k) = b.poly.lead()?;
            let both = p.zip(q, u32::max);
            let common = gcd(c, k);
            // Leading terms with nothing in common give nothing new. Numbers
            // count too: `2 * x = 1` and `4 * y = 1` give `x = 2 * y`.
            if both.0 == p.0 + q.0 && common == 1 { continue }
            let (c, k) = (c / common, k / common);
            let zero = Known { poly: Poly::default(), from: vec![Poly::default(); given.len()] };
            let pair = zero.plus(k, &both.zip(p, |a, b| a - b), &new)?.plus(-c, &both.zip(q, |a, b| a - b), b)?;
            queue.push_back(pair);
        }
        basis.push(new);
        budget = budget.checked_sub(1)?;
    }
}
