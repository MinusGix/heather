pub fn insertion_sort(xs: &mut [u32]) {
    for i in 0..xs.len() {
        let x = xs[i];
        let mut j = i;
        while j > 0 && xs[j - 1] > x {
            xs[j] = xs[j - 1];
            j -= 1;
        }
        xs[j] = x;
    }
}

#[export_name = "insertion_sort"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    insertion_sort(std::slice::from_raw_parts_mut(xs, n))
}
