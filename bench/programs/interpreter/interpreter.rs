pub fn interpreter(code: &[u32], r: &mut [u64; 256], steps: u64) {
    let mut at = 0;
    for _ in 0..steps {
        let Some(i) = code.get(at) else { return };
        let [what, a, b, c] = i.to_le_bytes().map(usize::from);
        at += 1;
        match what {
            0 => return,
            1 => r[a] = (i >> 16) as u64,
            2 => r[a] = r[b].wrapping_add(r[c]),
            3 => r[a] = r[b].wrapping_sub(r[c]),
            4 => r[a] = r[b].wrapping_mul(r[c]),
            5 => r[a] = r[b] ^ r[c],
            6 => r[a] = r[b] >> (r[c] & 63),
            7 => if r[a] < r[b] { at = c },
            8 => if r[a] == 0 { at = c },
            _ => at = c,
        }
    }
}

#[export_name = "interpreter"]
unsafe extern "C" fn from_c(code: *const u32, r: *mut [u64; 256], n: usize, steps: u64) {
    interpreter(std::slice::from_raw_parts(code, n), &mut *r, steps)
}
