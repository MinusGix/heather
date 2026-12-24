/// `None` if there is something else than digits, or the number doesn't fit.
pub fn parse_decimal(xs: &[u8]) -> Option<u64> {
    if xs.is_empty() {
        return None;
    }
    let mut total = 0u64;
    for &x in xs {
        let digit = x.wrapping_sub(b'0');
        if digit >= 10 {
            return None;
        }
        total = total.checked_mul(10)?.checked_add(u64::from(digit))?;
    }
    Some(total)
}

#[export_name = "parse_decimal"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize, out: *mut u64) -> bool {
    match parse_decimal(std::slice::from_raw_parts(xs, n)) {
        Some(total) => {
            *out = total;
            true
        }
        None => false,
    }
}
