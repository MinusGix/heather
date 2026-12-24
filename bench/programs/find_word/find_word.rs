pub fn find_word(word: &[u8], xs: &[u8]) -> usize {
    xs.windows(word.len()).position(|x| x == word).unwrap_or(xs.len())
}

#[export_name = "find_word"]
unsafe extern "C" fn from_c(word: *const u8, xs: *const u8, m: usize, n: usize) -> usize {
    find_word(std::slice::from_raw_parts(word, m), std::slice::from_raw_parts(xs, n))
}
