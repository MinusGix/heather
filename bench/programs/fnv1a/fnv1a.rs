pub fn fnv1a(xs: &[u8]) -> u64 {
    xs.iter().fold(0xcbf29ce484222325, |h, &x| (h ^ u64::from(x)).wrapping_mul(0x100000001b3))
}

#[export_name = "fnv1a"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> u64 {
    fnv1a(std::slice::from_raw_parts(xs, n))
}
