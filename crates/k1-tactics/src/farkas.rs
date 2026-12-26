//! Which sums of inequalities are impossible.

/// Stop after this many pivots so degenerate systems cannot spin forever.
const MAX_PIVOTS: usize = 4096;

/// Find whole numbers `c[i] >= 0` such that `c[0] * rows[0] + c[1] * rows[1] + …`
/// is zero in every column, and some `strict` row has `c[i] > 0`. If each row is
/// a linear form that is at least zero, or above zero where it is strict, these
/// numbers show that they can't all hold.
///
/// This is the first phase of the simplex method, on whole numbers with one
/// common denominator. It always takes the first choice (Bland's rule), so it
/// ends, and it gives up when a number doesn't fit.
pub fn contradiction(rows: &[(Vec<i128>, bool)]) -> Option<Vec<i128>> {
    let (n, columns) = (rows.len(), rows.iter().map(|r| r.0.len()).max()?);
    // An equation per column and one that says that the strict rows count for
    // 1 in total. The last entry is the right side.
    let mut table: Vec<Vec<i128>> = (0..columns)
        .map(|c| rows.iter().map(|r| r.0.get(c).copied().unwrap_or(0)).chain([0]).collect()).collect();
    table.push(rows.iter().map(|r| i128::from(r.1)).chain([1]).collect());
    // The unknown that each equation gives. Without one it isn't met yet.
    let mut gives: Vec<Option<usize>> = vec![None; table.len()];
    let mut common = 1;
    let mut pivots = 0;
    loop {
        let open = |gives: &[Option<usize>], j: usize| (0..table.len()).filter(|&r| gives[r].is_none())
            .try_fold(0i128, |sum, r| sum.checked_add(table[r][j]));
        if open(&gives, n)? == 0 { break }
        if pivots >= MAX_PIVOTS { return None }
        pivots += 1;
        let mut next = None;
        for j in 0..n { if open(&gives, j)? > 0 { next = Some(j); break } }
        let j = next?;
        let mut row: Option<usize> = None;
        for r in (0..table.len()).filter(|&r| table[r][j] > 0) {
            let Some(best) = row else { row = Some(r); continue };
            let (x, y) = (table[r][n].checked_mul(table[best][j])?, table[best][n].checked_mul(table[r][j])?);
            // `None` comes first, so an equation that isn't met is preferred.
            if x < y || x == y && gives[r] < gives[best] { row = Some(r) }
        }
        let r = row?;
        let (pivot, line) = (table[r][j], table[r].clone());
        for (i, other) in table.iter_mut().enumerate() {
            if i == r { continue }
            let factor = other[j];
            for (x, &y) in other.iter_mut().zip(&line) {
                *x = x.checked_mul(pivot)?.checked_sub(factor.checked_mul(y)?)?.checked_div(common)?;
            }
        }
        (gives[r], common) = (Some(j), pivot);
    }
    let mut out = vec![0; n];
    for (r, j) in gives.iter().enumerate() { if let Some(j) = j { out[*j] = table[r][n]; } }
    let shared = out.iter().fold(0, |a, &b| gcd(a, b));
    if shared == 0 { return None }
    for x in &mut out { *x = x.checked_div(shared)?; }
    Some(out)
}

fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a } else { gcd(b, a % b) } }

#[cfg(test)]
mod tests {
    use super::*;

    fn holds(rows: &[(Vec<i128>, bool)]) -> Option<Vec<i128>> {
        let c = contradiction(rows)?;
        assert!(c.iter().all(|&c| c >= 0) && c.iter().zip(rows).any(|(&c, r)| c > 0 && r.1));
        for j in 0..rows[0].0.len() { assert_eq!(c.iter().zip(rows).map(|(c, r)| c * r.0[j]).sum::<i128>(), 0); }
        Some(c)
    }

    #[test]
    fn finds_multiples() {
        // x + x > 0 and -x >= 0.
        assert_eq!(holds(&[(vec![2], true), (vec![-1], false)]), Some(vec![1, 2]));
        // 3x - 2y >= 0, 2y - z >= 0 and z - 3x > 0, with one that doesn't help.
        assert_eq!(holds(&[(vec![3, -2, 0], false), (vec![1, 1, 1], false), (vec![0, 2, -1], false), (vec![-3, 0, 1], true)]),
            Some(vec![1, 0, 1, 1]));
    }

    #[test]
    fn needs_a_strict_row_and_the_right_signs() {
        assert_eq!(contradiction(&[(vec![1], false), (vec![-1], false)]), None);
        assert_eq!(contradiction(&[(vec![1], true), (vec![1], false)]), None);
        assert_eq!(contradiction(&[]), None);
        assert_eq!(holds(&[(vec![0], true)]), Some(vec![1]));
    }

    #[test]
    fn agrees_with_trying_all_small_combinations() {
        let mut seed = 7u64;
        let mut draw = |n: u64| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) % n };
        let mut found = 0;
        for _ in 0..3000 {
            let rows: Vec<_> = (0..4).map(|_| ((0..3).map(|_| draw(3) as i128 - 1).collect::<Vec<_>>(), draw(2) == 0)).collect();
            let small = (0..256).any(|k: i128| {
                let c = [k % 4, k / 4 % 4, k / 16 % 4, k / 64];
                (0..3).all(|j| (0..4).map(|i| c[i] * rows[i].0[j]).sum::<i128>() == 0) && (0..4).any(|i| c[i] > 0 && rows[i].1)
            });
            let ours = holds(&rows).is_some();
            assert!(ours || !small, "{rows:?}");
            found += usize::from(ours);
        }
        assert!(found > 100);
    }
}
