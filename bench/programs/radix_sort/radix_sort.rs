fn pass(to: &mut [u32], from: &[u32], places: &mut [u32; 256], shift: u32) {
    places.fill(0);
    for x in from {
        places[(x >> shift) as u8 as usize] += 1;
    }
    let mut sum = 0;
    for place in places.iter_mut() {
        let count = *place;
        *place = sum;
        sum += count;
    }
    for x in from {
        let place = &mut places[(x >> shift) as u8 as usize];
        to[*place as usize] = *x;
        *place += 1;
    }
}

pub fn radix_sort(xs: &mut [u32], other: &mut [u32], places: &mut [u32; 256]) {
    pass(other, xs, places, 0);
    pass(xs, other, places, 8);
    pass(other, xs, places, 16);
    pass(xs, other, places, 24);
}

#[export_name = "radix_sort"]
unsafe extern "C" fn from_c(xs: *mut u32, other: *mut u32, places: *mut [u32; 256], n: usize) {
    radix_sort(std::slice::from_raw_parts_mut(xs, n), std::slice::from_raw_parts_mut(other, n), &mut *places)
}
