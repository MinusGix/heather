//! Natural numbers of any size, as little-endian words. The last word is
//! never 0, so each number has one spelling and 0 has no words.
use std::cmp::Ordering;

fn trim(mut n: Vec<u64>) -> Vec<u64> {
    while n.last() == Some(&0) { n.pop(); }
    n
}
pub fn cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}
pub fn add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut out = Vec::with_capacity(long.len() + 1);
    let mut carry = false;
    for (i, &x) in long.iter().enumerate() {
        let (s, c) = x.overflowing_add(short.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_add(u64::from(carry));
        out.push(s);
        carry = c || d;
    }
    if carry { out.push(1); }
    out
}
/// `a - b`, or nothing when `b` is larger.
pub fn sub(a: &[u64], b: &[u64]) -> Option<Vec<u64>> {
    if cmp(a, b) == Ordering::Less { return None; }
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, &x) in a.iter().enumerate() {
        let (s, c) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (s, d) = s.overflowing_sub(u64::from(borrow));
        out.push(s);
        borrow = c || d;
    }
    Some(trim(out))
}
pub fn mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0;
        for (j, &y) in b.iter().enumerate() {
            let t = u128::from(x) * u128::from(y) + u128::from(out[i + j]) + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    trim(out)
}
/// Quotient and remainder, or nothing when `d` is 0. The answer is checked
/// by multiplying back, so nothing rests on how it was found.
pub fn divide(n: &[u64], d: &[u64]) -> Option<(Vec<u64>, Vec<u64>)> {
    let mut q = vec![0; n.len()];
    let r = if let [d] = d {
        let mut r = 0;
        for i in (0..n.len()).rev() {
            let t = r << 64 | u128::from(n[i]);
            q[i] = t.checked_div(u128::from(*d))? as u64;
            r = t % u128::from(*d);
        }
        trim(vec![r as u64])
    } else {
        // Long division, one word at a time. With the divisor's first bit set,
        // a guess from its first word is at most 2 too large.
        let shift = [1 << d.last()?.leading_zeros()];
        let (n, d) = (mul(n, &shift), mul(d, &shift));
        q.resize(n.len(), 0);
        let mut r = vec![];
        for i in (0..n.len()).rev() {
            r.insert(0, n[i]);
            r = trim(r);
            let word = |i: usize| u128::from(r.get(i).copied().unwrap_or(0));
            let guess = (word(d.len()) << 64 | word(d.len() - 1)) / u128::from(*d.last()?);
            q[i] = u64::try_from(guess).unwrap_or(u64::MAX);
            let mut part = mul(&d, &[q[i]]);
            while cmp(&part, &r) == Ordering::Greater {
                q[i] -= 1;
                part = sub(&part, &d)?;
            }
            r = sub(&r, &part)?;
        }
        divide(&r, &shift)?.0
    };
    let q = trim(q);
    (cmp(&r, d) == Ordering::Less && add(&mul(&q, d), &r) == n).then_some((q, r))
}
/// Read digits in a base up to 36.
pub fn parse(digits: &str, base: u32) -> Option<Vec<u64>> {
    if digits.is_empty() { return None; }
    digits.chars().try_fold(vec![], |n, c| {
        let digit = trim(vec![u64::from(c.to_digit(base)?)]);
        Some(add(&mul(&n, &[u64::from(base)]), &digit))
    })
}
pub fn decimal(n: &[u64]) -> String {
    const CHUNK: u64 = 10_000_000_000_000_000_000;
    let (mut n, mut parts) = (n.to_vec(), vec![]);
    while n.len() > 1 || n.first().is_some_and(|&x| x >= CHUNK) {
        let (q, r) = divide(&n, &[CHUNK]).expect("nonzero divisor");
        parts.push(format!("{:019}", r.first().copied().unwrap_or(0)));
        n = q;
    }
    parts.push(n.first().copied().unwrap_or(0).to_string());
    parts.reverse();
    parts.concat()
}

#[test]
fn agrees_with_machine_arithmetic_and_its_own_laws() {
    let of = |n: u128| trim(vec![n as u64, (n >> 64) as u64]);
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = || {
        seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
        // Favor the edges, where carries and borrows happen.
        match seed % 5 { 0 => 0, 1 => u64::MAX, 2 => 1, _ => seed }
    };
    for _ in 0..20_000 {
        let (a, b) = (u128::from(next()) << 63 | u128::from(next() >> 1), u128::from(next()) << (next() % 64));
        let (a, b) = (a >> (next() % 100), b);
        let (x, y) = (of(a), of(b));
        assert_eq!(cmp(&x, &y), a.cmp(&b));
        assert_eq!(sub(&x, &y), a.checked_sub(b).map(of));
        assert_eq!(add(&x, &y), of(a.checked_add(b).unwrap()));
        assert_eq!(mul(&of(a >> 64), &y), a.checked_shr(64).and_then(|a| a.checked_mul(b)).map_or_else(|| mul(&y, &of(a >> 64)), of));
        assert_eq!(divide(&x, &y), (b != 0).then(|| (of(a / b), of(a % b))));
        assert_eq!(parse(&a.to_string(), 10), Some(x.clone()));
        assert_eq!(decimal(&x), a.to_string());
        // Wider than any machine word.
        let wide: Vec<u64> = trim((0..next() % 7).map(|_| next()).collect());
        let by = trim((0..1 + next() % 4).map(|_| next()).collect());
        match divide(&wide, &by) {
            Some((q, r)) => {
                assert_eq!(add(&mul(&by, &q), &r), wide);
                assert_eq!(parse(&decimal(&wide), 10), Some(wide.clone()));
                assert_eq!(sub(&add(&wide, &by), &by), Some(wide));
            }
            None => assert!(by.is_empty()),
        }
    }
    assert_eq!(parse("10000000000000000", 16), Some(vec![0, 1]));
    assert!(parse("", 10).is_none() && parse("1a", 10).is_none());
}
