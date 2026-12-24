fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\n' | b'\r' | b'\t')
}

fn is_end(b: u8) -> bool {
    is_space(b) || matches!(b, b',' | b':' | b']' | b'}')
}

/// The number of values, or `None` if a string has no end or the brackets don't match.
pub fn json_scan(xs: &[u8]) -> Option<usize> {
    let (mut i, mut values, mut open, mut depth) = (0, 0, 0u64, 0);
    while i < xs.len() {
        match xs[i] {
            b if is_space(b) || b == b',' || b == b':' => i += 1,
            b'"' => {
                i += 1;
                while i < xs.len() && xs[i] != b'"' {
                    i += if xs[i] == b'\\' && i + 1 < xs.len() { 2 } else { 1 };
                }
                if i >= xs.len() {
                    return None;
                }
                values += 1;
                i += 1;
            }
            b @ (b'[' | b'{') if depth < 64 => {
                open = open << 1 | (b == b'{') as u64;
                depth += 1;
                values += 1;
                i += 1;
            }
            b @ (b']' | b'}') if depth > 0 && (open & 1 == 1) == (b == b'}') => {
                open >>= 1;
                depth -= 1;
                i += 1;
            }
            _ => {
                let start = i;
                while i < xs.len() && !is_end(xs[i]) {
                    i += 1;
                }
                if i == start {
                    return None;
                }
                values += 1;
            }
        }
    }
    if depth == 0 { Some(values) } else { None }
}

#[export_name = "json_scan"]
unsafe extern "C" fn from_c(xs: *const u8, n: usize) -> isize {
    json_scan(std::slice::from_raw_parts(xs, n)).map_or(-1, |v| v as isize)
}
