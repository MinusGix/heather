//! One way to write each sum of words.
//!
//! A sum, difference or product with a constant is read as a combination of
//! parts with coefficients. Rebuilding it from those gives equal sums the same
//! gates, wherever their parts were. `sums_equal` in `sum.hthr` is the proof.
use super::*;
use k1_arena::nat;

/// The coefficients of a sum, by the number of the part, and the constant.
#[derive(Clone)]
struct Combined { sum: Local, weights: BTreeMap<u32, Vec<u64>>, constant: Vec<u64> }

/// The part numbers in `Combined` are local to one normalization.
/// On the first visit, just remember seeing a term. Saving a copy of
/// every prefix of a long sum would take quadratic space.
#[derive(Default)]
struct Sums {
    seen: HashMap<Local, Option<Combined>>,
    complements: bool,
}

/// The low `n` bits of a number.
fn truncated(mut x: Vec<u64>, n: u32) -> Vec<u64> {
    x.truncate(n.div_ceil(64) as usize);
    if !n.is_multiple_of(64) && x.len() == n.div_ceil(64) as usize && let Some(top) = x.last_mut() { *top &= (1 << (n % 64)) - 1 }
    while x.last() == Some(&0) { x.pop(); }
    x
}

fn opposite(x: &[u64], n: u32) -> Vec<u64> { truncated(nat::sub(&read::power(n), x).unwrap(), n) }

impl Front<'_, '_, '_> {
    /// The constant that a word is, if it's written as one.
    pub(super) fn fixed_word(&mut self, x: Local, n: u32) -> Result<Option<Vec<u64>>> {
        Ok(match self.exposed(x)? {
            (Some(Op::Zero), ..) => Some(vec![]),
            (Some(Op::AllOnes), ..) => Some(opposite(&[1], n)),
            (Some(Op::OfNat), _, args) => match &args[..] {
                &[_, k] => self.known_number(k)?.map(|c| truncated(c, n)),
                _ => None,
            },
            _ => None,
        })
    }

    fn fixed_term(&mut self, c: Vec<u64>, n: u32) -> Result<Local> {
        let args = [self.small(n)?, self.number(c)?];
        self.call("BitVec::of_nat", &args)
    }

    fn combined(&mut self, x: Local, n: u32, d: usize, sums: &mut Sums) -> Result<Combined> {
        self.el.a.tick(d)?;
        if let Some(Some(sum)) = sums.seen.get(&x) {
            self.el.a.levels.charge(sum.weights.len())?;
            return Ok(sum.clone());
        }
        let sum = self.combine_one(x, n, d, sums)?;
        match sums.seen.entry(x) {
            std::collections::hash_map::Entry::Vacant(e) => { e.insert(None); }
            std::collections::hash_map::Entry::Occupied(mut e) => {
                self.el.a.levels.charge(sum.weights.len())?;
                e.insert(Some(sum.clone()));
            }
        }
        Ok(sum)
    }

    fn combine_one(&mut self, x: Local, n: u32, d: usize, sums: &mut Sums) -> Result<Combined> {
        let width = self.small(n)?;
        if let Some(c) = self.fixed_word(x, n)? {
            let term = self.fixed_term(c.clone(), n)?;
            return Ok(Combined { sum: self.call("BvDecide::Fixed", &[width, term])?, weights: BTreeMap::new(), constant: c });
        }
        let (op, y, args) = self.exposed(x)?;
        match (op, &args[..]) {
            (Some(op @ (Op::Add | Op::Sub)), &[_, a, b]) => {
                let (mut a, b) = (self.combined(a, n, d + 1, sums)?, self.combined(b, n, d + 1, sums)?);
                let signed = |c: Vec<u64>| if op == Op::Sub { opposite(&c, n) } else { c };
                for (j, c) in b.weights {
                    let sum = a.weights.entry(j).or_default();
                    *sum = truncated(nat::add(sum, &signed(c)), n);
                }
                a.constant = truncated(nat::add(&a.constant, &signed(b.constant)), n);
                a.sum = self.call(if op == Op::Sub { "BvDecide::Minus" } else { "BvDecide::Plus" }, &[width, a.sum, b.sum])?;
                return Ok(a);
            }
            (Some(Op::Complement), &[_, a]) if sums.complements => {
                let mut a = self.combined(a, n, d + 1, sums)?;
                // ~(c + v) = -(c + 1) - v modulo 2^n.
                a.constant = opposite(&nat::add(&a.constant, &[1]), n);
                for c in a.weights.values_mut() { *c = opposite(c, n); }
                a.sum = self.call("BvDecide::Complemented", &[width, a.sum])?;
                return Ok(a);
            }
            (Some(Op::Mul), &[_, a, b]) => {
                let (c, x, first) = match (self.fixed_word(a, n)?, self.fixed_word(b, n)?) {
                    (Some(c), _) => (Some(c), b, true),
                    (None, c) => (c, a, false),
                };
                if let Some(c) = c {
                    let mut x = self.combined(x, n, d + 1, sums)?;
                    for w in x.weights.values_mut().chain([&mut x.constant]) { *w = truncated(nat::mul(w, &c), n) }
                    let c = self.fixed_term(c, n)?;
                    x.sum = if first { self.call("BvDecide::Times", &[width, c, x.sum])? } else { self.call("BvDecide::TimesFixed", &[width, x.sum, c])? };
                    return Ok(x);
                }
            }
            _ => {}
        }
        let next = self.parts.len() as u32;
        let (j, _) = *self.parts.entry(y).or_insert((next, x));
        // The numbers within this sum are only known in the end.
        let term = self.el.a.fresh(&[], Local::NAT)?;
        self.places.push((j, term));
        Ok(Combined { sum: self.call("BvDecide::Part", &[width, term])?, weights: BTreeMap::from([(j, vec![1])]), constant: vec![] })
    }

    /// Cancel before collecting coefficients. Even a coefficient of -1
    /// can ask the small kernel to compute on every bit of a wide word.
    pub(super) fn cancel(&mut self, op: Op, width: Local, a: Local, b: Local) -> Result<Option<(Local, Local)>> {
        if op == Op::Sub {
            return if a == b {
                Ok(Some((self.call("BitVec::zero", &[width])?, self.call("BvDecide::sub_self", &[width, a])?)))
            } else { Ok(None) };
        }
        for (x, y, rule) in [(a, b, "BvDecide::complement_add_one"), (b, a, "BvDecide::one_add_complement")] {
            let (Some(Op::Complement), _, args) = self.exposed(x)? else { continue };
            let (Some(Op::OfNat), _, number) = self.exposed(y)? else { continue };
            let (&[_, value], &[_, k]) = (&args[..], &number[..]) else { continue };
            if self.known_small(k)? == Some(1) {
                let input = [width, value];
                return Ok(Some((self.call("BitVec::neg", &input)?, self.call(rule, &input)?)));
            }
        }
        Ok(None)
    }

    /// The usual way to write the sum `x`, with a proof that they are equal,
    /// or nothing if `x` is written that way.
    pub(super) fn normal_sum(&mut self, x: Local, n: u32) -> Result<Option<(Local, Local)>> {
        self.places.clear();
        let all = self.combined(x, n, self.d, &mut Sums::default())?;
        let width = self.small(n)?;
        let words = self.number_parts(|j| all.weights.contains_key(j))?;
        let (mut plus, mut minus) = (vec![], vec![]);
        for (i, (_, c)) in all.weights.iter().enumerate() {
            if c.is_empty() { continue }
            let away = opposite(c, n);
            let negative = nat::cmp(&away, c).is_lt();
            let c = if negative { away } else { c.clone() };
            let mut word = words[i].1;
            let place = self.small(i as u32)?;
            let mut sum = self.call("BvDecide::Part", &[width, place])?;
            if c != [1] {
                let c = self.fixed_term(c, n)?;
                word = self.call("BitVec::mul", &[width, c, word])?;
                sum = self.call("BvDecide::Times", &[width, c, sum])?;
            }
            if negative { &mut minus } else { &mut plus }.push((word, sum));
        }
        if !all.constant.is_empty() || plus.is_empty() {
            let word = self.fixed_term(all.constant, n)?;
            plus.push((word, self.call("BvDecide::Fixed", &[width, word])?));
        }
        let (mut word, mut sum) = plus.remove(0);
        for (parts, f, node) in [(plus, "BitVec::add", "BvDecide::Plus"), (minus, "BitVec::sub", "BvDecide::Minus")] {
            for (w, s) in parts {
                word = self.call(f, &[width, word, w])?;
                sum = self.call(node, &[width, sum, s])?;
            }
        }
        if self.copy(word)? == self.copy(x)? { return Ok(None) }
        Ok(Some((word, self.sums_equal(width, &words, all.sum, sum)?)))
    }

    /// Complementing a wire is free. Leave it that way for the solver,
    /// and use its arithmetic meaning only to settle a whole equality.
    pub(super) fn same_sum(&mut self, x: Local, y: Local, n: u32) -> Result<Option<Local>> {
        self.places.clear();
        let mut sums = Sums { complements: true, ..Sums::default() };
        let mut a = self.combined(x, n, self.d, &mut sums)?;
        let mut b = self.combined(y, n, self.d, &mut sums)?;
        // Both sides refer to the same list. Settle every place even if
        // the sums differ, including parts with a zero coefficient.
        let words = self.number_parts(|j| a.weights.contains_key(j) || b.weights.contains_key(j))?;
        a.weights.retain(|_, c| !c.is_empty());
        b.weights.retain(|_, c| !c.is_empty());
        if a.constant != b.constant || a.weights != b.weights { return Ok(None) }
        let width = self.small(n)?;
        self.sums_equal(width, &words, a.sum, b.sum).map(Some)
    }

    fn number_parts(&mut self, used: impl Fn(&u32) -> bool) -> Result<Vec<(u32, Local)>> {
        let mut words: Vec<(u32, Local)> = self.parts.values().copied().filter(|(j, _)| used(j)).collect();
        words.sort_unstable_by_key(|w| w.0);
        for (j, term) in std::mem::take(&mut self.places) {
            let i = words.binary_search_by_key(&j, |w| w.0).unwrap();
            let i = self.small(i as u32)?;
            self.el.a.attempt(self.el.module, term, i, false)?;
        }
        Ok(words)
    }

    fn sums_equal(&mut self, width: Local, words: &[(u32, Local)], a: Local, b: Local) -> Result<Local> {
        let mut list = self.call("BvDecide::NoPart", &[width])?;
        for &(_, w) in words.iter().rev() { list = self.call("BvDecide::AndPart", &[width, w, list])?; }
        let args = [width, list, self.el.a.zonk(a)?, self.el.a.zonk(b)?, self.checked()?];
        self.call("BvDecide::sums_equal", &args)
    }
}
