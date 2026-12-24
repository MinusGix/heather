pub fn prefix_sums(xs: &mut [u32]) {
    let mut total = 0u32;
    for x in xs {
        total = total.wrapping_add(*x);
        *x = total;
    }
}

#[export_name = "prefix_sums"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    prefix_sums(std::slice::from_raw_parts_mut(xs, n))
}
