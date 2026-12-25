fn in_word(x: &u8) -> bool {
    x.is_ascii_alphanumeric() || *x == b'_'
}

/// Lines with `\bcat\b` in them.
pub fn grep_word(xs: &[u8]) -> usize {
    xs.split(|&x| x == b'\n').filter(|line| line.split(|x| !in_word(x)).any(|word| word == b"cat")).count()
}

#[export_name = "grep_word"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> usize {
    grep_word(std::slice::from_raw_parts(xs, n))
}
