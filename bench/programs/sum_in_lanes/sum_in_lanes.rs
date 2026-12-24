pub fn sum_in_lanes(xs: &[u32]) -> u64 {
    xs.iter().map(|&x| u64::from(x)).sum()
}

#[export_name = "sum_in_lanes"]
unsafe extern "C" fn from_c(xs: *const u32, n: usize) -> u64 {
    sum_in_lanes(std::slice::from_raw_parts(xs, n))
}
