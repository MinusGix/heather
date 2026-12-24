pub fn find_byte(xs: &[u8], c: u8) -> usize {
    xs.iter().position(|&x| x == c).unwrap_or(xs.len())
}

#[export_name = "find_byte"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize, c: u8) -> usize {
    find_byte(std::slice::from_raw_parts(xs, n), c)
}
