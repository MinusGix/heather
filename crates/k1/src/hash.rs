//! Hash tables that behave the same on every run. The standard ones pick a
//! random seed per process, so any code that walks over one, or stops at a
//! limit, could give a different answer the next time.
use std::hash::{BuildHasherDefault, Hasher};

pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Fixed>>;
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Fixed>>;

/// A quick multiplicative hash. Equality still decides every lookup, so a
/// collision costs time and nothing else.
#[derive(Default, Clone, Copy)]
pub struct Fixed(u64);
impl Hasher for Fixed {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
        self.write_u64(bytes.len() as u64);
    }
    fn write_u8(&mut self, n: u8) { self.write_u64(n.into()) }
    fn write_u16(&mut self, n: u16) { self.write_u64(n.into()) }
    fn write_u32(&mut self, n: u32) { self.write_u64(n.into()) }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    fn write_usize(&mut self, n: usize) { self.write_u64(n as u64) }
    // Tables index by the low bits, which multiplying mixes least.
    fn finish(&self) -> u64 { self.0 ^ (self.0 >> 32) }
}
