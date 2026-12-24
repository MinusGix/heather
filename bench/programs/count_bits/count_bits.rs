pub fn count_bits(xs: &[u64]) -> u64 {
    xs.iter().map(|x| u64::from(x.count_ones())).sum()
}

#[export_name = "count_bits"]
unsafe extern "C" fn from_c(xs: *const u64, n: usize) -> u64 {
    count_bits(std::slice::from_raw_parts(xs, n))
}
