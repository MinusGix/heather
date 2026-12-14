//! `K0`: minimal, zero-dependency core kernel for Heather's layer-free fragment.
//!
//! Design: `docs/kernel/core-kernel-bootstrap-design.md`.
//!
//! `K0` trades all operational accelerations (`NatRun`, `BitRun`, transducers,
//! environment machines, closure memos, `bounds` caches) and all modal DeLaM
//! machinery (`□`, `box`, `letbox`, `CtxPi`, `TyPi`, `ΠΠ`, the 65-branch code
//! recursor) for a small, self-contained, human-auditable trusted base:
//!
//! - **One Russell-style `Expr` sort**: `Sort(l)` lives at `Sort(l + 1)`,
//!   non-cumulative, with closed `u64` levels.
//! - **Derived `Vec` and `Fin`**: not primitives; built directly as `ElimNat`
//!   terms (`expr::mk_vec`, `expr::mk_fin`, `expr::mk_nth`).
//! - **Absolute global indices**: declarations are numbered `0..N` in
//!   dependency order; every declaration is closed, so constants never shift.
//! - **Sound fuel-skipping**: checking an environment skips declarations that
//!   exhaust fuel and poisons any declaration that transitively depends on
//!   them, never admitting a skipped declaration as an axiom.

#![forbid(unsafe_code)]

pub mod check;
pub mod conv;
pub mod expr;
pub(crate) mod hash;
pub mod reduce;
pub mod subst;
pub mod wire;

pub use check::{CheckConfig, CheckReport, DeclStatus, Error, check_env};
pub use expr::{Decl, Env, Expr, Level, Node};
pub use reduce::Budget;
