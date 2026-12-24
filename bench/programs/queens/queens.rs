fn place(all: u32, down: u32, left: u32, right: u32, rows: u32) -> u64 {
    let mut free = all & !(down | left | right);
    let mut count = 0;
    while free != 0 {
        let queen = free & free.wrapping_neg();
        free &= free - 1;
        count += if rows <= 1 { 1 } else { place(all, down | queen, (left | queen) << 1, (right | queen) >> 1, rows - 1) };
    }
    count
}

#[no_mangle]
pub extern "C" fn queens(n: u32) -> u64 {
    place((1 << n) - 1, 0, 0, 0, n)
}
