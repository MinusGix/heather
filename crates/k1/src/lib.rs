#![forbid(unsafe_code)]
//! K1 reference kernel. Declaration inputs are untrusted, including wire data.
//! Axioms are explicit assumptions. Use opaque definitions for checked theorems.
//! Like other recursive reference implementations, use external stack and
//! memory limits for adversarial inputs. Fuel is a work counter, not a byte cap.
//! A walk is limited to 160 nested calls, or to more on a thread with a large
//! stack (see [nesting]). Generated telescope widths and
//! serialized term depths are bounded too. Depth, fuel and universe arithmetic overflow
//! (beyond u64::MAX) are partial resource errors that discard the pending declaration.
//!
//! # Building declarations
//!
//! Local variables count outwards from zero. Global IDs are absolute offsets
//! in the checked prefix. Use the range returned by [Env::add] to populate
//! the elaborator's name table. All nominal heads are [Node::Const].
//!
//! ```
//! use heather_k1::{Decl, Env, Node::*};
//! let mut env = Env::default();
//! let identity = Decl::Def {
//!     univ_params: 0,
//!     ty: Pi(Nat.expr(), Nat.expr()).expr(),
//!     body: Lam(Nat.expr(), Var(0).expr()).expr(),
//!     reducible: true,
//! };
//! let ids = env.add(&identity, 1000)?;
//! let term = Const(ids.start, vec![]).expr().app(NatLit(3).expr());
//! assert_eq!(env.whnf(0, &term, 1000)?, NatLit(3).expr());
//! # Ok::<(), heather_k1::Error>(())
//! ```
mod check;
mod expr;
pub mod hash;
mod level;
pub mod nesting;
mod nominal;
mod reduce;
pub mod wire;
use LevelExpr as L;
use Node::*;
pub use expr::{Expr, Fuel, Node};
use expr::var;
pub use level::LevelExpr;
pub use nominal::*;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Fuel,
    Depth,
    Overflow,
    Level,
    Unknown(u32),
    Unbound(u32),
    Mismatch,
    Expected(&'static str),
    InvalidBlock,
    Wire,
}
pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decl {
    Def {
        univ_params: u16,
        ty: Expr,
        body: Expr,
        reducible: bool,
    },
    Axiom {
        univ_params: u16,
        ty: Expr,
    },
    IndBlock(IndBlock),
    CoInd(CoIndDecl),
}

/// Checked entries cannot be inserted directly.
#[derive(Clone, Debug)]
pub struct Entry {
    pub univ_params: u16,
    pub ty: Expr,
    pub kind: Kind,
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Opaque,
    Def(Expr),
    Ind,
    Struct { params: usize, fields: usize },
    StructProj { ctor: u32, params: usize, field: usize },
    CoInd,
    Ctor {
        /// Eliminator owner. For eta records this is the Struct head itself.
        rec: u32,
        minor: usize,
        fields: Vec<FieldDecl>,
    },
    Rec {
        first: u32,
        params: usize,
        prefix: usize,
        indices: usize,
    },
    Corec {
        params: usize,
        fields: usize,
    },
    Proj {
        corec: u32,
        target: usize,
        field: usize,
        shape: FieldDecl,
    },
}

/// An [Env] to look for proofs in. It can take a declaration that something else
/// has checked, so nothing that it accepts counts as checked here.
///
/// `Draft` cannot coerce to [`Env`] or be converted back into one:
///
/// ```compile_fail
/// use heather_k1::{Draft, Env};
/// fn takes_env(_: &Env) {}
/// let draft = Draft::default();
/// takes_env(&draft);
/// ```
///
/// ```compile_fail
/// use heather_k1::{Draft, Env};
/// let draft = Draft::default();
/// let _env: Env = (*draft).clone();
/// ```
#[derive(Clone, Default, Debug)]
pub struct Draft(Env);
impl Draft {
    /// Start a scratchpad from a checked environment. Forgetting trust is one-way.
    pub fn from_env(env: Env) -> Self {
        Self(env)
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn decl(&self, id: u32) -> Result<&Entry> {
        self.0.decl(id)
    }
    pub fn is_vacant(&self, id: u32) -> bool {
        self.0.is_vacant(id)
    }
    /// Leave the IDs before `end` vacant.
    pub fn leave(&mut self, end: usize) {
        self.0.leave(end)
    }
    /// Forget the entries from `end` on.
    pub fn truncate(&mut self, end: usize) {
        self.0.truncate(end)
    }
    /// Put a definition, a theorem or an axiom at a vacant ID or at the end.
    /// Types have more entries than one, which only [Self::add] or [Self::fill] makes.
    pub fn assume(&mut self, id: u32, d: Decl) -> Result<()> {
        let (univ_params, ty, kind) = match d {
            Decl::Def { univ_params, ty, body, reducible: true } => (univ_params, ty, Kind::Def(body)),
            Decl::Def { univ_params, ty, .. } => (univ_params, ty, Kind::Opaque),
            Decl::Axiom { univ_params, ty } => (univ_params, ty, Kind::Axiom),
            _ => return Err(Error::InvalidBlock),
        };
        let end = id.checked_add(1).ok_or(Error::Overflow)? as usize;
        if (id as usize) < self.0.0.len() && self.0.0[id as usize].is_some() {
            return Err(Error::InvalidBlock);
        }
        self.0.leave(end);
        self.0.0[id as usize] = Some(Entry { univ_params, ty, kind });
        Ok(())
    }
    /// Check against this draft prefix and append the resulting entries.
    pub fn add(&mut self, d: &Decl, fuel: u64) -> Result<std::ops::Range<u32>> {
        self.0.add(d, fuel)
    }
    /// Check against this draft prefix and fill a vacant ID range.
    pub fn fill(&mut self, id: u32, d: &Decl, fuel: u64) -> Result<std::ops::Range<u32>> {
        self.0.fill(id, d, fuel)
    }
    /// Checks against this immutable draft prefix without publishing anything.
    pub fn check_decl(&self, d: &Decl, fuel: u64) -> Result<Vec<Entry>> {
        self.0.check_decl(d, fuel)
    }
    /// [Self::check_decl], leaving in `fuel` what wasn't needed.
    pub fn check_metered(&self, d: &Decl, fuel: &mut u64) -> Result<Vec<Entry>> {
        self.0.check_metered(d, fuel)
    }
    pub fn infer(&self, universes: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        self.0.infer(universes, e, fuel)
    }
    pub fn whnf(&self, universes: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        self.0.whnf(universes, e, fuel)
    }
    pub fn whnf_in(&self, universes: u16, ctx: &[Expr], e: &Expr, fuel: u64) -> Result<Expr> {
        self.0.whnf_in(universes, ctx, e, fuel)
    }
    pub fn def_eq(&self, universes: u16, a: &Expr, b: &Expr, fuel: u64) -> Result<bool> {
        self.0.def_eq(universes, a, b, fuel)
    }
}
impl From<Env> for Draft {
    fn from(env: Env) -> Self {
        Self(env)
    }
}

/// Checked entries by ID. An ID can be left vacant and filled later, where the
/// declaration is still checked against the IDs before its own only.
#[derive(Clone, Default, Debug)]
pub struct Env(Vec<Option<Entry>>);
impl Env {
    /// Clone this checked prefix into an untrusted [Draft] scratchpad.
    pub fn to_draft(&self) -> Draft {
        Draft(self.clone())
    }
    pub fn decl(&self, id: u32) -> Result<&Entry> {
        self.0.get(id as usize).and_then(Option::as_ref).ok_or(Error::Unknown(id))
    }
    pub fn is_vacant(&self, id: u32) -> bool {
        self.decl(id).is_err()
    }
    /// Leave the IDs before `end` vacant.
    pub fn leave(&mut self, end: usize) {
        self.0.resize_with(end.max(self.len()), || None);
    }
    /// Forget the entries from `end` on.
    pub fn truncate(&mut self, end: usize) {
        self.0.truncate(end);
    }
    /// Add a declaration at a vacant ID. It must fit in vacant IDs.
    pub fn fill(&mut self, id: u32, d: &Decl, fuel: u64) -> Result<std::ops::Range<u32>> {
        let from = (id as usize).min(self.len());
        let mut later = self.0.split_off(from);
        let added = self.add(d, fuel).and_then(|ids| {
            if ids.len() <= later.len() && later[..ids.len()].iter().all(Option::is_none) {
                later.drain(..ids.len());
                return Ok(ids);
            }
            self.0.truncate(from);
            Err(Error::InvalidBlock)
        });
        self.0.append(&mut later);
        added
    }
    fn lookup<'a>(&'a self, pending: &'a [Entry], id: u32) -> Result<&'a Entry> {
        if let Some(i) = (id as usize).checked_sub(self.len()) {
            pending.get(i).ok_or(Error::Unknown(id))
        } else {
            self.decl(id)
        }
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    fn checker(&self, universes: u16, fuel: u64) -> Checker<'_> {
        Checker {
            env: self,
            pending: vec![],
            ctx: vec![],
            universes,
            f: Fuel::new(fuel),
            trying: false,
        }
    }
    /// Checks against this immutable prefix without publishing anything.
    pub fn check_decl(&self, d: &Decl, mut fuel: u64) -> Result<Vec<Entry>> {
        self.check_metered(d, &mut fuel)
    }
    /// [Self::check_decl], leaving in `fuel` what wasn't needed.
    pub fn check_metered(&self, d: &Decl, fuel: &mut u64) -> Result<Vec<Entry>> {
        let mut c = self.checker(0, *fuel);
        match d {
            Decl::Def {
                univ_params,
                ty,
                body,
                reducible,
            } => {
                c.universes = *univ_params;
                c.sort(ty)?;
                c.check(body, ty)?;
                c.push(
                    ty.clone(),
                    if *reducible {
                        Kind::Def(body.clone())
                    } else {
                        Kind::Opaque
                    },
                )?;
            }
            Decl::Axiom { univ_params, ty } => {
                c.universes = *univ_params;
                c.sort(ty)?;
                c.push(ty.clone(), Kind::Axiom)?;
            }
            Decl::IndBlock(b) => c.ind(b)?,
            Decl::CoInd(b) => c.coind(b)?,
        }
        *fuel = c.f.remaining;
        Ok(c.pending)
    }
    /// Atomic even on exhaustion. Returns the range of assigned absolute IDs.
    pub fn add(&mut self, d: &Decl, mut fuel: u64) -> Result<std::ops::Range<u32>> {
        self.add_metered(d, &mut fuel)
    }
    fn add_metered(&mut self, d: &Decl, fuel: &mut u64) -> Result<std::ops::Range<u32>> {
        let start = self.len() as u32;
        let entries = self.check_metered(d, fuel)?;
        self.0.extend(entries.into_iter().map(Some));
        Ok(start..self.len() as u32)
    }
    pub fn infer(&self, universes: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        self.checker(universes, fuel).infer(e)
    }
    /// Only reduce checked inputs.
    pub fn whnf(&self, universes: u16, e: &Expr, fuel: u64) -> Result<Expr> {
        self.whnf_in(universes, &[], e, fuel)
    }
    /// Checked weak-head reduction under an outermost-first local telescope.
    /// Local assumptions are temporary and cannot introduce global entries.
    pub fn whnf_in(&self, universes: u16, ctx: &[Expr], e: &Expr, fuel: u64) -> Result<Expr> {
        let mut c = self.checker(universes, fuel);
        for domain in ctx {
            c.sort(domain)?;
            c.ctx.push(domain.clone());
        }
        c.infer(e)?;
        c.whnf(e)
    }
    pub fn def_eq(&self, universes: u16, a: &Expr, b: &Expr, fuel: u64) -> Result<bool> {
        let mut c = self.checker(universes, fuel);
        let t = c.infer(a)?;
        c.check(b, &t)?;
        c.equal(a, b, &t)
    }
}

struct Checker<'a> {
    env: &'a Env,
    pending: Vec<Entry>,
    ctx: Vec<Expr>,
    universes: u16,
    f: Fuel,
    trying: bool,
}
impl Checker<'_> {
    fn next(&self) -> Result<u32> {
        (self.env.len() + self.pending.len())
            .try_into()
            .map_err(|_| Error::Overflow)
    }
    fn push(&mut self, ty: Expr, kind: Kind) -> Result<()> {
        self.next()?.checked_add(1).ok_or(Error::Overflow)?;
        self.pending.push(Entry {
            univ_params: self.universes,
            ty,
            kind,
        });
        Ok(())
    }
    fn under<T>(&mut self, ty: &Expr, k: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.ctx.push(ty.clone());
        let result = k(self);
        self.ctx.pop();
        result
    }
}

#[cfg(test)]
mod lean_tests;
#[cfg(test)]
mod tests;
