fn follows(b: u8) -> bool {
    b & 0xc0 == 0x80
}

pub fn utf8_valid(xs: &[u8]) -> bool {
    let mut rest = xs;
    loop {
        rest = match *rest {
            [] => return true,
            [0..=0x7f, ref rest @ ..] => rest,
            [0xc2..=0xdf, b, ref rest @ ..] if follows(b) => rest,
            [a @ 0xe0..=0xef, b, c, ref rest @ ..] if follows(b) && follows(c) && !(a == 0xe0 && b < 0xa0) && !(a == 0xed && b >= 0xa0) => rest,
            [a @ 0xf0..=0xf4, b, c, d, ref rest @ ..] if follows(b) && follows(c) && follows(d) && !(a == 0xf0 && b < 0x90) && !(a == 0xf4 && b >= 0x90) => rest,
            _ => return false,
        }
    }
}

#[export_name = "utf8_valid"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> bool {
    utf8_valid(std::slice::from_raw_parts(xs, n))
}
