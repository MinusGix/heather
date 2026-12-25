/// A product mod 2^255 - 19, in five limbs of 51 bits. They may be a little larger, up to 2^54.
pub fn mul_25519(to: &mut [u64; 5], x: &[u64; 5], y: &[u64; 5]) {
    const MASK: u64 = (1 << 51) - 1;
    let wide = |a: u64, b: u64| a as u128 * b as u128;
    let w = y.map(|y| y.wrapping_mul(19));
    let t0 = wide(x[0], y[0]) + wide(x[1], w[4]) + wide(x[2], w[3]) + wide(x[3], w[2]) + wide(x[4], w[1]);
    let mut t1 = wide(x[0], y[1]) + wide(x[1], y[0]) + wide(x[2], w[4]) + wide(x[3], w[3]) + wide(x[4], w[2]);
    let mut t2 = wide(x[0], y[2]) + wide(x[1], y[1]) + wide(x[2], y[0]) + wide(x[3], w[4]) + wide(x[4], w[3]);
    let mut t3 = wide(x[0], y[3]) + wide(x[1], y[2]) + wide(x[2], y[1]) + wide(x[3], y[0]) + wide(x[4], w[4]);
    let mut t4 = wide(x[0], y[4]) + wide(x[1], y[3]) + wide(x[2], y[2]) + wide(x[3], y[1]) + wide(x[4], y[0]);
    t1 += (t0 >> 51) as u64 as u128;
    t2 += (t1 >> 51) as u64 as u128;
    t3 += (t2 >> 51) as u64 as u128;
    t4 += (t3 >> 51) as u64 as u128;
    let r0 = (t0 as u64 & MASK).wrapping_add(((t4 >> 51) as u64).wrapping_mul(19));
    *to = [r0 & MASK, (t1 as u64 & MASK) + (r0 >> 51), t2 as u64 & MASK, t3 as u64 & MASK, t4 as u64 & MASK];
}

#[export_name = "mul_25519"]
unsafe extern "C" fn from_c(to: *mut [u64; 5], x: *const [u64; 5], y: *const [u64; 5]) {
    mul_25519(&mut *to, &*x, &*y)
}
