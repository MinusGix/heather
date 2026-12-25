pub fn dot_in_lanes(xs: &[u32], ys: &[u32]) -> u64 {
    xs.iter().zip(ys).fold(0, |total, (&x, &y)| total.wrapping_add(u64::from(x) * u64::from(y)))
}

#[export_name = "dot_in_lanes"]
unsafe extern "C" fn from_c(xs: *const u32, ys: *const u32, n: usize) -> u64 {
    dot_in_lanes(std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts(ys, n))
}
