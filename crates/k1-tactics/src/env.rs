//! Read-only kernel environment interface for tactics and arithmetic replay.
use k1::{Decl, Draft, Entry, Expr, Result};
use std::{ops::Deref, sync::Arc};

/// Borrowed or reference-counted view of a kernel declaration entry.
pub enum EntryRef<'a> {
    Borrowed(&'a Entry),
    Shared(Arc<Entry>),
}

impl Deref for EntryRef<'_> {
    type Target = Entry;
    #[inline]
    fn deref(&self) -> &Entry {
        match self {
            Self::Borrowed(e) => e,
            Self::Shared(e) => e,
        }
    }
}

/// Read-only view of a checked K1 prefix used by tactics and arithmetic replay.
///
/// Implemented for [`Draft`] (for standalone tests and reference checks) and
/// for arena-backed environments so elaborator tactics can query the live
/// `k1_arena::Arena` directly without copying the module prefix into a `Draft`.
pub trait KernelEnv {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn is_vacant(&self, id: u32) -> bool;
    fn decl(&self, id: u32) -> Result<EntryRef<'_>>;
    fn check_decl(&self, d: &Decl, fuel: u64) -> Result<()>;
    fn infer(&self, univ_params: u16, e: &Expr, fuel: u64) -> Result<Expr>;
    fn whnf(&self, univ_params: u16, e: &Expr, fuel: u64) -> Result<Expr>;
    fn whnf_in(&self, univ_params: u16, ctx: &[Expr], e: &Expr, fuel: u64) -> Result<Expr>;
    fn def_eq(&self, univ_params: u16, a: &Expr, b: &Expr, fuel: u64) -> Result<bool>;
    fn def_eq_in(&self, univ_params: u16, ctx: &[Expr], a: &Expr, b: &Expr, fuel: u64) -> Result<bool> {
        let close = |e: &Expr| ctx.iter().rev().fold(e.clone(), |b, t| k1::Node::Lam(t.clone(), b).expr());
        self.def_eq(univ_params, &close(a), &close(b), fuel)
    }
}

impl KernelEnv for Draft {
    fn len(&self) -> usize {
        Draft::len(self)
    }
    fn is_vacant(&self, id: u32) -> bool {
        Draft::is_vacant(self, id)
    }
    fn decl(&self, id: u32) -> Result<EntryRef<'_>> {
        Draft::decl(self, id).map(EntryRef::Borrowed)
    }
    fn check_decl(&self, d: &Decl, fuel: u64) -> Result<()> {
        Draft::check_decl(self, d, fuel).map(drop)
    }
    fn infer(&self, univ_params: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        Draft::infer(self, univ_params, e, fuel)
    }
    fn whnf(&self, univ_params: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        Draft::whnf(self, univ_params, e, fuel)
    }
    fn whnf_in(&self, univ_params: u16, ctx: &[Expr], e: &Expr, fuel: u64) -> Result<Expr> {
        Draft::whnf_in(self, univ_params, ctx, e, fuel)
    }
    fn def_eq(&self, univ_params: u16, a: &Expr, b: &Expr, fuel: u64) -> Result<bool> {
        Draft::def_eq(self, univ_params, a, b, fuel)
    }
}
