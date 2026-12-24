pub fn merge(to: &mut [u32], xs: &[u32], ys: &[u32]) {
    let (mut i, mut j) = (0, 0);
    while i < xs.len() && j < ys.len() {
        if xs[i] <= ys[j] {
            to[i + j] = xs[i];
            i += 1;
        } else {
            to[i + j] = ys[j];
            j += 1;
        }
    }
    while i < xs.len() {
        to[i + j] = xs[i];
        i += 1;
    }
    while j < ys.len() {
        to[i + j] = ys[j];
        j += 1;
    }
}

#[export_name = "merge"]
unsafe extern "C" fn from_c(to: *mut u32, xs: *const u32, n: usize, ys: *const u32, m: usize) {
    merge(std::slice::from_raw_parts_mut(to, n + m), std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts(ys, m))
}
