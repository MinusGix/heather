//! Hash tables that behave the same on every run. The standard ones pick a
//! random seed per process, so any code that walks over one, or stops at a
//! limit, could give a different answer the next time.
use std::hash::{BuildHasherDefault, Hasher};

pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Fixed>>;
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Fixed>>;

/// Multiply by a constant and fold the two halves of the product, so that every
/// bit of the input reaches the low bits, which tables index by. Equality still
/// decides every lookup, so a collision costs time and nothing else.
#[derive(Default, Clone, Copy)]
pub struct Fixed(u64);
impl Hasher for Fixed {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks();
        for word in words { self.write_u64(u64::from_le_bytes(*word)) }
        // The length tells apart texts that differ in zeros at the end.
        let rest = rest.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b));
        self.write_u64(rest ^ (bytes.len() as u64) << 56);
    }
    fn write_u8(&mut self, n: u8) { self.write_u64(n.into()) }
    fn write_u16(&mut self, n: u16) { self.write_u64(n.into()) }
    fn write_u32(&mut self, n: u32) { self.write_u64(n.into()) }
    fn write_u64(&mut self, n: u64) {
        let product = u128::from(self.0 ^ n ^ 0x2d35_8dcc_aa6c_78a5) * 0x9e37_79b9_7f4a_7c15;
        self.0 = product as u64 ^ (product >> 64) as u64;
    }
    fn write_usize(&mut self, n: usize) { self.write_u64(n as u64) }
    fn finish(&self) -> u64 { self.0 }
}
