pub fn lower_bound(xs: &[u32], c: u32) -> usize {
    let (mut lo, mut hi) = (0, xs.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if xs[m] < c {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    lo
}

#[export_name = "lower_bound"]
unsafe extern "C" fn from_c(xs: *const u32, n: usize, c: u32) -> usize {
    lower_bound(std::slice::from_raw_parts(xs, n), c)
}
