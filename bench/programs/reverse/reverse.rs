pub fn reverse(xs: &mut [u32]) {
    let n = xs.len();
    for i in 0..n / 2 {
        xs.swap(i, n - 1 - i);
    }
}

#[export_name = "reverse"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    reverse(std::slice::from_raw_parts_mut(xs, n))
}
