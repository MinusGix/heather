/// Put the words below the last one in front, and the last one after them.
fn partition(xs: &mut [u32]) -> usize {
    let last = xs.len() - 1;
    let pivot = xs[last];
    let mut i = 0;
    for j in 0..last {
        if xs[j] < pivot {
            xs.swap(i, j);
            i += 1;
        }
    }
    xs.swap(i, last);
    i
}

pub fn quicksort(xs: &mut [u32]) {
    if xs.len() < 2 {
        return;
    }
    let m = partition(xs);
    let (low, high) = xs.split_at_mut(m);
    quicksort(low);
    quicksort(&mut high[1..]);
}

#[export_name = "quicksort"]
unsafe extern "C" fn from_c(xs: *mut u32, n: usize) {
    quicksort(std::slice::from_raw_parts_mut(xs, n))
}
