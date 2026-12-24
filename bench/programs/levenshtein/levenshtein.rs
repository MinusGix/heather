/// `row` has room for `ys.len() + 1` numbers.
pub fn levenshtein(row: &mut [u32], xs: &[u8], ys: &[u8]) -> u32 {
    let row = &mut row[..ys.len() + 1];
    for (j, r) in row.iter_mut().enumerate() {
        *r = j as u32;
    }
    for (i, x) in xs.iter().enumerate() {
        let mut corner = i as u32;
        let mut left = corner + 1;
        row[0] = left;
        for (r, y) in row[1..].iter_mut().zip(ys) {
            let above = *r;
            left = (above.min(left) + 1).min(corner + u32::from(x != y));
            *r = left;
            corner = above;
        }
    }
    row[ys.len()]
}

#[export_name = "levenshtein"]
unsafe extern "C" fn from_c(row: *mut u32, xs: *const u8, n: usize, ys: *const u8, m: usize) -> u32 {
    levenshtein(std::slice::from_raw_parts_mut(row, m + 1), std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts(ys, m))
}
