pub fn find_in_lanes(xs: &[u8], c: u8) -> usize {
    xs.iter().position(|&x| x == c).unwrap_or(xs.len())
}

#[export_name = "find_in_lanes"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize, c: u8) -> usize {
    find_in_lanes(std::slice::from_raw_parts(xs, n), c)
}
