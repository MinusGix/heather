/// A length starts with 4 bits. If they are 15, bytes follow that are added, up to one that isn't 255.
fn length(xs: &[u8], i: &mut usize, start: usize) -> Option<usize> {
    let mut value = start;
    if start == 15 {
        loop {
            let x = *xs.get(*i)?;
            *i += 1;
            value += x as usize;
            if x != 255 {
                break;
            }
        }
    }
    Some(value)
}

/// How many bytes came out, or `None` if the block is broken or the room too small.
pub fn lz4(to: &mut [u8], xs: &[u8]) -> Option<usize> {
    let (mut i, mut o) = (0, 0);
    while i < xs.len() {
        let token = xs[i];
        i += 1;
        let plain = length(xs, &mut i, (token >> 4) as usize)?;
        to.get_mut(o..o + plain)?.copy_from_slice(xs.get(i..i + plain)?);
        o += plain;
        i += plain;
        if i == xs.len() {
            break;
        }
        let back = u16::from_le_bytes([*xs.get(i)?, *xs.get(i + 1)?]) as usize;
        i += 2;
        let same = length(xs, &mut i, (token & 15) as usize)? + 4;
        if back == 0 || back > o || same > to.len() - o {
            return None;
        }
        for k in o..o + same {
            to[k] = to[k - back];
        }
        o += same;
    }
    Some(o)
}

#[export_name = "lz4"]
unsafe extern "C" fn from_c(to: *mut u8, m: usize, xs: *const u8, n: usize) -> isize {
    lz4(std::slice::from_raw_parts_mut(to, m), std::slice::from_raw_parts(xs, n)).map_or(-1, |o| o as isize)
}
