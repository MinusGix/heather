/// The table has a power of two places, and 0 marks a free one.
pub fn hash_probe(keys: &[u64], key: u64) -> usize {
    let mask = keys.len() - 1;
    let mut i = (key.wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & mask;
    while keys[i] != key && keys[i] != 0 {
        i = (i + 1) & mask;
    }
    i
}

#[export_name = "hash_probe"]
unsafe extern "C" fn from_c(keys: *const u64, mask: usize, key: u64) -> usize {
    hash_probe(std::slice::from_raw_parts(keys, mask + 1), key)
}
