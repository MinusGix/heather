const fn entry(k: u32) -> u32 {
    let (mut c, mut i) = (k, 0);
    while i < 8 {
        c = if c & 1 == 0 { c >> 1 } else { c >> 1 ^ 0xedb88320 };
        i += 1;
    }
    c
}

static TABLE: [u32; 256] = {
    let (mut t, mut k) = ([0; 256], 0);
    while k < 256 {
        t[k] = entry(k as u32);
        k += 1;
    }
    t
};

pub fn crc32(xs: &[u8]) -> u32 {
    !xs.iter().fold(!0, |crc, &x| crc >> 8 ^ TABLE[(crc as u8 ^ x) as usize])
}

#[export_name = "crc32"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> u32 {
    crc32(std::slice::from_raw_parts(xs, n))
}
