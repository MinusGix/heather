#![forbid(unsafe_code)]
//! Append-only expression DAG. IDs and equality are local to one arena.
//! Wire arrays follow docs/kernel/k1-mathlib-100x.md §3. Hashes and
//! construction indexes are transient. Decode checks shape, not typing.
mod arena;
pub use arena::*;
pub mod nat;
pub mod tally;
#[cfg(test)]
mod tests;
