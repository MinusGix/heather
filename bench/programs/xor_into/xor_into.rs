pub fn xor_into(out: &mut [u8], key: &[u8]) {
    for (x, k) in out.iter_mut().zip(key) {
        *x ^= k;
    }
}

#[export_name = "xor_into"]
unsafe extern "C" fn from_c(out: *mut u8, key: *const u8, n: usize) {
    xor_into(std::slice::from_raw_parts_mut(out, n), std::slice::from_raw_parts(key, n))
}
