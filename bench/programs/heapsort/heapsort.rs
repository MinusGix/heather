/// Let the word at `i` sink below the larger ones.
fn sink(xs: &mut [u32], mut i: usize) {
    while 2 * i + 1 < xs.len() {
        let mut k = 2 * i + 1;
        if k + 1 < xs.len() && xs[k] < xs[k + 1] {
            k += 1;
        }
        if xs[i] >= xs[k] {
            return;
        }
        xs.swap(i, k);
        i = k;
    }
}

pub fn heapsort(xs: &mut [u32]) {
    for i in (0..xs.len() >> 1).rev() {
        sink(xs, i);
    }
    for m in (1..xs.len()).rev() {
        xs.swap(0, m);
        sink(&mut xs[..m], 0);
    }
}

#[export_name = "heapsort"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    heapsort(std::slice::from_raw_parts_mut(xs, n))
}
