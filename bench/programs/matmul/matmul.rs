/// Matrices of 32 rows and 32 columns.
pub fn matmul_32(to: &mut [u32; 1024], a: &[u32; 1024], b: &[u32; 1024]) {
    for i in 0..32 {
        for j in 0..32 {
            to[i * 32 + j] = (0..32).fold(0u32, |total, k| total.wrapping_add(a[i * 32 + k].wrapping_mul(b[k * 32 + j])));
        }
    }
}

#[export_name = "matmul_32"]
unsafe extern "C" fn from_c(to: *mut [u32; 1024], a: *const [u32; 1024], b: *const [u32; 1024]) {
    matmul_32(&mut *to, &*a, &*b)
}
