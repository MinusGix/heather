use crate::{Error, LevelExpr as L, Result, nesting};
use std::{
    hash::{Hash, Hasher},
    ops::Deref,
    sync::Arc,
};

#[derive(Clone)]
pub struct Expr(Arc<Data>);
struct Data {
    node: Node,
    loose: u64,
    univ_params: bool,
    hash: u64,
}

// Iterative reduction can accumulate arbitrarily deep terms without
// nesting Rust calls. Drain uniquely owned children on a heap worklist.
// Each extracted Data drops with a leaf in place of its original node.
impl Drop for Data {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.take_children(&mut work);
        while let Some(child) = work.pop() {
            if let Some(mut data) = Arc::into_inner(child.0) {
                data.take_children(&mut work);
            }
        }
    }
}
impl Data {
    fn take_children(&mut self, work: &mut Vec<Expr>) {
        // What is still in use elsewhere can't be deep to drop.
        let mut take = |child: Expr| if Arc::strong_count(&child.0) == 1 { work.push(child) };
        match std::mem::replace(&mut self.node, Nat) {
            Var(_) | Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat
            | Zero | NatLit(_) | NatBig(_) => {}
            Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => take(a),
            Pi(a, b)
            | Lam(a, b)
            | Sigma(a, b)
            | App(a, b)
            | Refl(a, b)
            | SRefl(a, b)
            | MkSquash(a, b)
            | ElimEmpty(a, b)
            | ElimSEmpty(a, b) => [a, b].into_iter().for_each(take),
            Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => {
                [a, b, c].into_iter().for_each(take)
            }
            ElimNat(a, b, c, d) => [a, b, c, d].into_iter().for_each(take),
        }
    }
}

impl Deref for Expr {
    type Target = Node;
    fn deref(&self) -> &Node {
        &self.0.node
    }
}
impl std::fmt::Debug for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.node.fmt(f)
    }
}
impl Hash for Expr {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.hash.hash(h)
    }
}
impl PartialEq for Expr {
    fn eq(&self, b: &Self) -> bool {
        Arc::ptr_eq(&self.0, &b.0) || (self.0.hash == b.0.hash && self.0.node == b.0.node)
    }
}
impl Eq for Expr {}

/// Pair carries its Sigma type. Motives are ordinary functions.
/// Only the second child of Pi, Lam and Sigma binds a variable.
#[derive(Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Var(u32),
    Const(u32, Vec<L>),
    Sort(L),
    Pi(Expr, Expr),
    Lam(Expr, Expr),
    App(Expr, Expr),
    Sigma(Expr, Expr),
    Pair(Expr, Expr, Expr),
    Fst(Expr),
    Snd(Expr),
    Unit(L),
    Triv(L),
    Empty(L),
    ElimEmpty(Expr, Expr),
    Id(Expr, Expr, Expr),
    Refl(Expr, Expr),
    J(Expr, Expr, Expr),
    SEq(Expr, Expr, Expr),
    SRefl(Expr, Expr),
    SEmpty(L),
    ElimSEmpty(Expr, Expr),
    Squash(Expr),
    MkSquash(Expr, Expr),
    ElimSquash(Expr, Expr, Expr),
    UnsquashEmpty(Expr),
    Nat,
    Zero,
    Succ(Expr),
    NatLit(u64),
    ElimNat(Expr, Expr, Expr, Expr),
    /// A number of at least 2^64, as little-endian words. The last isn't 0.
    NatBig(Vec<u64>),
}
use Node::*;

impl Node {
    /// Single binder map for scope checks and simultaneous substitutions.
    pub fn map<C>(
        &self,
        ctx: &mut C,
        mut visit: impl FnMut(&mut C, &Expr, u32) -> Result<Expr>,
        mut level: impl FnMut(&mut C, &L) -> Result<L>,
    ) -> Result<Node> {
        macro_rules! plain {
            ($tag:ident, $($x:expr),*) => { $tag($(visit(ctx,$x, 0)?),*) }
        }
        Ok(match self {
            Var(i) => Var(*i),
            Const(i, ls) => Const(*i, ls.iter().map(|l| level(ctx, l)).collect::<Result<_>>()?),
            Sort(l) => Sort(level(ctx, l)?),
            Unit(l) => Unit(level(ctx, l)?),
            Triv(l) => Triv(level(ctx, l)?),
            Empty(l) => Empty(level(ctx, l)?),
            SEmpty(l) => SEmpty(level(ctx, l)?),
            Pi(a, b) => Pi(visit(ctx, a, 0)?, visit(ctx, b, 1)?),
            Lam(a, b) => Lam(visit(ctx, a, 0)?, visit(ctx, b, 1)?),
            Sigma(a, b) => Sigma(visit(ctx, a, 0)?, visit(ctx, b, 1)?),
            App(a, b) => plain!(App, a, b),
            Pair(t, a, b) => plain!(Pair, t, a, b),
            Fst(a) => plain!(Fst, a),
            Snd(a) => plain!(Snd, a),
            ElimEmpty(m, t) => plain!(ElimEmpty, m, t),
            Id(t, a, b) => plain!(Id, t, a, b),
            Refl(t, a) => plain!(Refl, t, a),
            J(m, b, t) => plain!(J, m, b, t),
            SEq(t, a, b) => plain!(SEq, t, a, b),
            SRefl(t, a) => plain!(SRefl, t, a),
            ElimSEmpty(m, t) => plain!(ElimSEmpty, m, t),
            Squash(t) => plain!(Squash, t),
            MkSquash(t, a) => plain!(MkSquash, t, a),
            ElimSquash(m, b, t) => plain!(ElimSquash, m, b, t),
            UnsquashEmpty(t) => plain!(UnsquashEmpty, t),
            Nat => Nat,
            Zero => Zero,
            NatLit(n) => NatLit(*n),
            NatBig(n) => NatBig(n.clone()),
            Succ(t) => plain!(Succ, t),
            ElimNat(m, b, s, t) => plain!(ElimNat, m, b, s, t),
        })
    }
    /// Fuel for reading or copying a large number or level once, beside the
    /// step itself. Those of ordinary size cost nothing more.
    pub(crate) fn bulk(&self) -> usize {
        let size = match self {
            NatBig(words) => words.len(),
            Sort(l) | Unit(l) | Triv(l) | Empty(l) | SEmpty(l) => l.offsets().len(),
            Const(_, ls) => ls.iter().map(|l| 1 + l.offsets().len()).sum(),
            _ => 0,
        };
        size / 16
    }
    /// One less than a nonzero literal.
    pub(crate) fn pred(&self) -> Option<Expr> {
        Some(match self {
            NatLit(n) if *n > 0 => NatLit(n - 1),
            NatBig(words) => {
                let mut words = words.clone();
                for w in &mut words {
                    *w = w.wrapping_sub(1);
                    if *w != u64::MAX {
                        break;
                    }
                }
                if words.last() == Some(&0) {
                    words.pop();
                }
                if let [n] = words[..] { NatLit(n) } else { NatBig(words) }
            }
            _ => return None,
        }.expr())
    }
    fn univ_params(&self) -> bool {
        match self {
            Var(_) | Nat | Zero | NatLit(_) | NatBig(_) => false,
            Const(_, ls) => ls.iter().any(|l| !l.const_only()),
            Sort(l) | Unit(l) | Triv(l) | Empty(l) | SEmpty(l) => !l.const_only(),
            Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => a.has_univ_params(),
            Pi(a, b)
            | Lam(a, b)
            | Sigma(a, b)
            | App(a, b)
            | Refl(a, b)
            | SRefl(a, b)
            | MkSquash(a, b)
            | ElimEmpty(a, b)
            | ElimSEmpty(a, b) => a.has_univ_params() || b.has_univ_params(),
            Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => {
                a.has_univ_params() || b.has_univ_params() || c.has_univ_params()
            }
            ElimNat(a, b, c, d) => {
                a.has_univ_params()
                    || b.has_univ_params()
                    || c.has_univ_params()
                    || d.has_univ_params()
            }
        }
    }
    pub fn expr(self) -> Expr {
        // Avoid rebuilding nodes or cloning universe vectors for metadata.
        let loose = match &self {
            Var(i) => u64::from(*i) + 1,
            Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero
            | NatLit(_) | NatBig(_) => 0,
            Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
                a.loose_bvars().max(b.loose_bvars().saturating_sub(1))
            }
            Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => a.loose_bvars(),
            App(a, b)
            | Refl(a, b)
            | SRefl(a, b)
            | MkSquash(a, b)
            | ElimEmpty(a, b)
            | ElimSEmpty(a, b) => a.loose_bvars().max(b.loose_bvars()),
            Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => {
                a.loose_bvars().max(b.loose_bvars()).max(c.loose_bvars())
            }
            ElimNat(a, b, c, d) => a
                .loose_bvars()
                .max(b.loose_bvars())
                .max(c.loose_bvars())
                .max(d.loose_bvars()),
        };
        let univ_params = self.univ_params();
        let mut h = crate::hash::Fixed::default();
        self.hash(&mut h);
        Expr(Arc::new(Data {
            node: self,
            loose,
            univ_params,
            hash: h.finish(),
        }))
    }
}
impl Expr {
    pub fn loose_bvars(&self) -> u64 {
        self.0.loose
    }
    pub fn has_univ_params(&self) -> bool {
        self.0.univ_params
    }
    pub fn structural_hash(&self) -> u64 {
        self.0.hash
    }
    pub fn app(&self, arg: Expr) -> Self {
        App(self.clone(), arg).expr()
    }
    pub fn apps(&self, args: impl IntoIterator<Item = Expr>) -> Self {
        args.into_iter().fold(self.clone(), |f, a| f.app(a))
    }
    pub fn spine(&self) -> (&Expr, Vec<Expr>) {
        let mut h = self;
        let mut args = vec![];
        while let App(f, a) = &**h {
            args.push(a.clone());
            h = f
        }
        args.reverse();
        (h, args)
    }
}

pub(crate) fn var(i: usize) -> Expr {
    Var(i.try_into().expect("bounded telescope")).expr()
}

// Keep a separate nesting bound for recursive Rust walks. In particular,
// a cheap chain of neutral eliminators can be deep even with ample gas.
pub struct Fuel {
    pub(super) remaining: u64,
    depth: usize,
    limit: usize,
}
impl Fuel {
    pub fn new(remaining: u64) -> Self {
        Self {
            remaining,
            depth: 0,
            limit: nesting::limit(),
        }
    }
    pub fn remaining(&self) -> u64 { self.remaining }
    /// At most this much of the fuel, at the same depth.
    pub fn portion(&self, limit: u64) -> Self { Self { remaining: self.remaining.min(limit), ..*self } }
    pub fn enter(&mut self) -> Result<()> {
        if self.depth >= self.limit {
            return Err(Error::Depth);
        }
        self.depth += 1;
        Ok(())
    }
    pub fn leave(&mut self) {
        self.depth -= 1;
    }
    pub fn tick(&mut self) -> Result<()> {
        self.charge(1)
    }
    pub fn charge(&mut self, n: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(n as u64).ok_or(Error::Fuel)?;
        Ok(())
    }
    pub fn levels(&mut self, e: &Expr, args: &[L]) -> Result<Expr> {
        if args.is_empty() || !e.has_univ_params() {
            return Ok(e.clone());
        }
        self.enter()?;
        let result = self.levels_inner(e, args);
        self.leave();
        result
    }
    fn levels_inner(&mut self, e: &Expr, args: &[L]) -> Result<Expr> {
        self.tick()?;
        Ok(e.map(
            self,
            |f, a, _| f.levels(a, args),
            |f, l| l.subst_metered(args, f),
        )?
        .expr())
    }
    pub fn shift(&mut self, e: &Expr, n: usize, cut: usize) -> Result<Expr> {
        if n == 0 {
            return Ok(e.clone());
        }
        self.replace(e, &[], n, cut)
    }
    pub fn sub(&mut self, e: &Expr, a: &Expr) -> Result<Expr> {
        self.replace(e, std::slice::from_ref(a), 0, 0)
    }
    /// Replace a telescope (outermost first), then shift remaining free variables.
    pub fn replace(&mut self, e: &Expr, args: &[Expr], up: usize, cut: usize) -> Result<Expr> {
        self.enter()?;
        let result = self.replace_inner(e, args, up, cut);
        self.leave();
        result
    }
    fn replace_inner(&mut self, e: &Expr, args: &[Expr], up: usize, cut: usize) -> Result<Expr> {
        if e.loose_bvars() <= cut as u64 {
            return Ok(e.clone());
        }
        self.tick()?;
        if let Var(i) = **e {
            let i = i as usize;
            let j = i - cut;
            return if j < args.len() {
                self.shift(&args[args.len() - 1 - j], cut, 0)
            } else {
                Ok(Var((i - args.len() + up)
                    .try_into()
                    .map_err(|_| Error::Overflow)?)
                .expr())
            };
        }
        Ok(e.map(
            self,
            |f, a, d| f.replace(a, args, up, cut + d as usize),
            |_, l| Ok(l.clone()),
        )?
        .expr())
    }
}

#[cfg(test)]
impl Expr {
    /// A closed term, as if its hash were `hash`.
    pub(crate) fn forged(node: Node, hash: u64) -> Self {
        let univ_params = node.univ_params();
        Expr(Arc::new(Data { node, loose: 0, univ_params, hash }))
    }
}
