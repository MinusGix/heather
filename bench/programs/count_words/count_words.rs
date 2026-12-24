/// The table has a power of two places. Each is a word and how often it was there.
pub fn count_words(xs: &[u64], table: &mut [[u64; 2]]) {
    let mask = table.len() - 1;
    for &x in xs {
        let mut i = (x.wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & mask;
        while table[i][1] != 0 && table[i][0] != x {
            i = (i + 1) & mask;
        }
        table[i][0] = x;
        table[i][1] += 1;
    }
}

#[export_name = "count_words"]
unsafe extern "C" fn from_c(xs: *const u64, table: *mut [u64; 2], n: usize, mask: usize) {
    count_words(std::slice::from_raw_parts(xs, n), std::slice::from_raw_parts_mut(table, mask + 1))
}
