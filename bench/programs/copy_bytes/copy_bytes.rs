pub fn copy_bytes(to: &mut [u8], from: &[u8]) {
    for (t, f) in to.iter_mut().zip(from) {
        *t = *f;
    }
}

#[export_name = "copy_bytes"]
unsafe extern "C" fn from_c(to: *mut u8, from: *const u8, n: usize) {
    copy_bytes(std::slice::from_raw_parts_mut(to, n), std::slice::from_raw_parts(from, n))
}
