pub fn add_big(xs: &mut [u64], ys: &[u64]) -> bool {
    let mut carry = false;
    for (x, &y) in xs.iter_mut().zip(ys) {
        let (s, c) = x.overflowing_add(y);
        let (t, d) = s.overflowing_add(u64::from(carry));
        *x = t;
        carry = c | d;
    }
    carry
}

#[export_name = "add_big"]
unsafe extern "C" fn from_c(xs: *mut u64, ys: *const u64, n: usize) -> u64 {
    u64::from(add_big(std::slice::from_raw_parts_mut(xs, n), std::slice::from_raw_parts(ys, n)))
}
