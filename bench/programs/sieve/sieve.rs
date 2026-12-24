pub fn sieve(xs: &mut [u8]) {
    let mut i = 2;
    while i * i < xs.len() {
        if xs[i] == 0 {
            for j in (i * i..xs.len()).step_by(i) {
                xs[j] = 1;
            }
        }
        i += 1;
    }
}

#[export_name = "sieve"]
unsafe extern "C" fn from_c(xs: *mut u8, n: usize) {
    sieve(std::slice::from_raw_parts_mut(xs, n))
}
