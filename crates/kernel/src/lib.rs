//! The Heather kernel: trusted checker for DeLaM (dependent layered modal
//! type theory). Correctness over performance; mirrors the structure of the
//! Coq formalization and of docs/delam/04–06, so divergences stay auditable.
//! See DESIGN.md for the v0 scope and representation decisions.
//!
//! Nothing outside this crate is trusted. The compiler, elaborator, and any
//! code-analysis functions produce terms/proofs that this crate re-checks.

mod bounds;
pub mod rc;
pub mod checks;
pub mod conv;
pub mod eval;
mod few_map;
pub mod fmt;
pub mod layer;
pub mod level;
mod premises;
mod recording;
pub mod rec;
pub mod reduce;
mod shape;
pub mod stats;
pub mod subst;
mod syntax_eq;
pub mod term;
pub mod typing;
pub mod unseal;
pub mod value;
pub mod withheld;
