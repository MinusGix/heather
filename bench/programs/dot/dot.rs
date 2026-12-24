pub fn dot(xs: &[u32], ys: &[u32]) -> u64 {
    xs.iter().zip(ys).fold(0, |total, (&x, &y)| total.wrapping_add(u64::from(x) * u64::from(y)))
}

#[export_name = "dot"]
unsafe extern "C" fn from_c(xs: *const u32, ys: *const u32, n: usize) -> u64 {
    dot(std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts(ys, n))
}
