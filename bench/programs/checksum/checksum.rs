pub fn checksum(xs: &[u32]) -> u32 {
    xs.iter().fold(0, |total, &x| total.wrapping_add(x))
}

#[export_name = "checksum"]
unsafe extern "C" fn from_c(xs: *const u32, n: usize) -> u32 {
    checksum(std::slice::from_raw_parts(xs, n))
}
