pub fn bubble_pass(xs: &mut [u32]) {
    for i in 1..xs.len() {
        if xs[i] < xs[i - 1] {
            xs.swap(i - 1, i);
        }
    }
}

#[export_name = "bubble_pass"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    bubble_pass(std::slice::from_raw_parts_mut(xs, n))
}
