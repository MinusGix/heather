static LETTERS: [u8; 64] = *b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Three bytes become four letters. This is the part before the padding.
pub fn base64(to: &mut [u8], xs: &[u8]) {
    for (t, x) in to.chunks_exact_mut(4).zip(xs.chunks_exact(3)) {
        let (a, b, c) = (x[0], x[1], x[2]);
        t[0] = LETTERS[(a >> 2) as usize];
        t[1] = LETTERS[((a & 3) << 4 | b >> 4) as usize];
        t[2] = LETTERS[((b & 15) << 2 | c >> 6) as usize];
        t[3] = LETTERS[(c & 63) as usize];
    }
}

#[export_name = "base64"]
unsafe extern "C" fn from_c(to: *mut u8, xs: *const u8, n: usize) {
    base64(std::slice::from_raw_parts_mut(to, 4 * n), std::slice::from_raw_parts(xs, 3 * n))
}
