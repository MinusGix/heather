//! Arena-generic term interface for `k1-omega` and flat hash-consed arena for `k1::Expr`.
use super::{OmegaError, Result, dag};
use k1::hash::{HashMap, HashSet};
use k1::{Expr, LevelExpr, Node};

/// Structural view of the core term subset inspected by `k1-omega`.
#[derive(Clone, Copy, Debug)]
pub enum TermView<Id: Copy> {
    Nat,
    Zero,
    Succ(Id),
    NatLit(u64),
    NatBig128(u128),
    Var(u32),
    /// Monomorphic constant (`Const(id, [])`).
    Const0(u32),
    /// `Empty(LevelExpr::zero())`.
    Empty0,
    Id(Id, Id, Id),
    Refl(Id, Id),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Pair(Id, Id, Id),
    Fst(Id),
    Snd(Id),
    ElimNat(Id, Id, Id, Id),
    Other,
}

/// Arena abstraction over term IDs used by `k1-omega` lowering, extraction,
/// and proof replay.
///
/// Implemented by [`FlatArena`] for standalone `k1::Expr` callers and by
/// elaborator arenas (such as `solve::Arena`) so proofs are built directly as
/// native hash-consed IDs without allocating intermediate `Arc<k1::Node>` trees.
pub trait TermArena {
    type Id: Copy + Eq + std::hash::Hash;

    fn view(&self, id: Self::Id) -> TermView<Self::Id>;
    fn nat(&mut self) -> Result<Self::Id>;
    fn zero(&mut self) -> Result<Self::Id>;
    fn succ(&mut self, x: Self::Id) -> Result<Self::Id>;
    fn nat_lit(&mut self, k: u64) -> Result<Self::Id>;
    fn nat_big128(&mut self, k: u128) -> Result<Self::Id>;
    fn var(&mut self, i: u32) -> Result<Self::Id>;
    fn const0(&mut self, id: u32) -> Result<Self::Id>;
    fn empty0(&mut self) -> Result<Self::Id>;
    fn id_ty(&mut self, ty: Self::Id, a: Self::Id, b: Self::Id) -> Result<Self::Id>;
    fn refl(&mut self, ty: Self::Id, x: Self::Id) -> Result<Self::Id>;
    fn pi(&mut self, a: Self::Id, b: Self::Id) -> Result<Self::Id>;
    fn lam(&mut self, a: Self::Id, b: Self::Id) -> Result<Self::Id>;
    fn app(&mut self, f: Self::Id, x: Self::Id) -> Result<Self::Id>;
    fn j(&mut self, fam: Self::Id, base: Self::Id, eq: Self::Id) -> Result<Self::Id>;
    fn elim_nat(&mut self, m: Self::Id, base: Self::Id, step: Self::Id, x: Self::Id) -> Result<Self::Id>;

    fn shift(&mut self, id: Self::Id, by: u32, cut: u32, fuel: &mut k1::Fuel) -> Result<Self::Id>;
    fn subst(&mut self, id: Self::Id, arg: Self::Id, fuel: &mut k1::Fuel) -> Result<Self::Id>;
    fn replace(&mut self, id: Self::Id, args: &[Self::Id], depth: u32, fuel: &mut k1::Fuel) -> Result<Self::Id>;
    /// Replace every occurrence of `Const(target, _)` with `with` (which must be closed).
    fn replace_const(&mut self, id: Self::Id, target: u32, with: Self::Id) -> Result<Self::Id>;
    /// Replace every occurrence of `Const(target, _)` with `Var(depth + 1)` where `depth`
    /// is the number of binders crossed from `id`. Used by `Within::carried`.
    fn abstract_const_under_j(&mut self, id: Self::Id, target: u32) -> Result<Self::Id>;
    /// Mark free de Bruijn variables `i < found.len()` mentioned in `id`.
    fn mentions(&self, id: Self::Id, found: &mut [bool]);
    /// Structural equality on terms in this arena.
    fn term_eq(&self, a: Self::Id, b: Self::Id) -> bool;

    #[inline]
    fn apps(&mut self, mut f: Self::Id, xs: impl IntoIterator<Item = Self::Id>) -> Result<Self::Id> {
        for x in xs {
            f = self.app(f, x)?;
        }
        Ok(f)
    }

    #[inline]
    fn eq_nat(&mut self, a: Self::Id, b: Self::Id) -> Result<Self::Id> {
        let nat = self.nat()?;
        self.id_ty(nat, a, b)
    }

    #[inline]
    fn refl_nat(&mut self, x: Self::Id) -> Result<Self::Id> {
        let nat = self.nat()?;
        self.refl(nat, x)
    }

    #[inline]
    fn rec_nat(&mut self, m: Self::Id, b: Self::Id, step: Self::Id, x: Self::Id) -> Result<Self::Id> {
        let nat = self.nat()?;
        let motive = self.lam(nat, m)?;
        let inner = self.lam(m, step)?;
        let step_fn = self.lam(nat, inner)?;
        self.elim_nat(motive, b, step_fn, x)
    }

    #[inline]
    fn nat_sub(&mut self, a: Self::Id, b: Self::Id) -> Result<Self::Id> {
        let nat = self.nat()?;
        let zero = self.zero()?;
        let v0 = self.var(0)?;
        let v1 = self.var(1)?;
        let v3 = self.var(3)?;
        let v3_v1 = self.app(v3, v1)?;
        let inner_rec = self.rec_nat(nat, zero, v3_v1, v0)?;
        let step = self.lam(nat, inner_rec)?;
        let pi_nn = self.pi(nat, nat)?;
        let id_fn = self.lam(nat, v0)?;
        let outer = self.rec_nat(pi_nn, id_fn, step, b)?;
        self.app(outer, a)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct FlatId(pub(crate) u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum FlatNode {
    Nat,
    Zero,
    Succ(FlatId),
    NatLit(u64),
    NatBig128(u64, u64),
    Var(u32),
    Const0(u32),
    Empty0,
    Id(FlatId, FlatId, FlatId),
    Refl(FlatId, FlatId),
    Pi(FlatId, FlatId),
    Lam(FlatId, FlatId),
    App(FlatId, FlatId),
    J(FlatId, FlatId, FlatId),
    Pair(FlatId, FlatId, FlatId),
    Fst(FlatId),
    Snd(FlatId),
    ElimNat(FlatId, FlatId, FlatId, FlatId),
    Raw(u32),
}

/// Compact hash-consed arena backing standalone `k1::Expr` `k1-omega` calls.
/// Eliminates intermediate `Arc<k1::Node>` allocations during lowering,
/// normalization, replay, and shifting, exporting the final DAG once.
#[derive(Default)]
pub(crate) struct FlatArena {
    nodes: Vec<FlatNode>,
    loose: Vec<u32>,
    intern: HashMap<FlatNode, FlatId>,
    raws: Vec<Expr>,
    raw_by_ptr: HashMap<usize, u32>,
    raw_by_expr: HashMap<Expr, u32>,
}

impl FlatArena {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    #[inline]
    fn push(&mut self, node: FlatNode) -> Result<FlatId> {
        if let Some(&id) = self.intern.get(&node) {
            return Ok(id);
        }
        let loose = match node {
            FlatNode::Var(i) => i.checked_add(1).ok_or(OmegaError::Overflow)?,
            FlatNode::Nat
            | FlatNode::Zero
            | FlatNode::NatLit(_)
            | FlatNode::NatBig128(..)
            | FlatNode::Const0(_)
            | FlatNode::Empty0 => 0,
            FlatNode::Succ(a) | FlatNode::Fst(a) | FlatNode::Snd(a) => self.loose[a.0 as usize],
            FlatNode::Refl(a, b) | FlatNode::App(a, b) => {
                self.loose[a.0 as usize].max(self.loose[b.0 as usize])
            }
            FlatNode::Pi(a, b) | FlatNode::Lam(a, b) => {
                self.loose[a.0 as usize].max(self.loose[b.0 as usize].saturating_sub(1))
            }
            FlatNode::Id(a, b, c) | FlatNode::J(a, b, c) | FlatNode::Pair(a, b, c) => self.loose
                [a.0 as usize]
                .max(self.loose[b.0 as usize])
                .max(self.loose[c.0 as usize]),
            FlatNode::ElimNat(a, b, c, d) => self.loose[a.0 as usize]
                .max(self.loose[b.0 as usize])
                .max(self.loose[c.0 as usize])
                .max(self.loose[d.0 as usize]),
            FlatNode::Raw(idx) => {
                let l = self.raws[idx as usize].loose_bvars();
                u32::try_from(l).unwrap_or(u32::MAX)
            }
        };
        let id = FlatId(u32::try_from(self.nodes.len()).map_err(|_| OmegaError::Overflow)?);
        self.nodes.push(node);
        self.loose.push(loose);
        self.intern.insert(node, id);
        Ok(id)
    }

    fn push_raw(&mut self, e: &Expr) -> Result<FlatId> {
        let key = dag::ptr(e);
        if let Some(&raw_idx) = self.raw_by_ptr.get(&key) {
            return self.push(FlatNode::Raw(raw_idx));
        }
        if let Some(&raw_idx) = self.raw_by_expr.get(e) {
            self.raw_by_ptr.insert(key, raw_idx);
            return self.push(FlatNode::Raw(raw_idx));
        }
        let raw_idx = u32::try_from(self.raws.len()).map_err(|_| OmegaError::Overflow)?;
        self.raws.push(e.clone());
        self.raw_by_ptr.insert(key, raw_idx);
        self.raw_by_expr.insert(e.clone(), raw_idx);
        self.push(FlatNode::Raw(raw_idx))
    }

    pub(crate) fn import(&mut self, root: &Expr, memo: &mut HashMap<usize, FlatId>) -> Result<FlatId> {
        let key = dag::ptr(root);
        if let Some(&id) = memo.get(&key) {
            return Ok(id);
        }
        let id = match &**root {
            Node::Nat => self.push(FlatNode::Nat)?,
            Node::Zero => self.push(FlatNode::Zero)?,
            Node::Succ(x) => {
                let x = self.import(x, memo)?;
                self.push(FlatNode::Succ(x))?
            }
            Node::NatLit(k) => self.push(FlatNode::NatLit(*k))?,
            Node::NatBig(words) if let [lo, hi] = words[..] => {
                self.push(FlatNode::NatBig128(lo, hi))?
            }
            Node::Var(i) => self.push(FlatNode::Var(*i))?,
            Node::Const(i, ls) if ls.is_empty() => self.push(FlatNode::Const0(*i))?,
            Node::Empty(l) if *l == LevelExpr::zero() => self.push(FlatNode::Empty0)?,
            Node::Id(a, b, c) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                let c = self.import(c, memo)?;
                self.push(FlatNode::Id(a, b, c))?
            }
            Node::Refl(a, b) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                self.push(FlatNode::Refl(a, b))?
            }
            Node::Pi(a, b) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                self.push(FlatNode::Pi(a, b))?
            }
            Node::Lam(a, b) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                self.push(FlatNode::Lam(a, b))?
            }
            Node::App(a, b) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                self.push(FlatNode::App(a, b))?
            }
            Node::J(a, b, c) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                let c = self.import(c, memo)?;
                self.push(FlatNode::J(a, b, c))?
            }
            Node::Pair(a, b, c) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                let c = self.import(c, memo)?;
                self.push(FlatNode::Pair(a, b, c))?
            }
            Node::Fst(a) => {
                let a = self.import(a, memo)?;
                self.push(FlatNode::Fst(a))?
            }
            Node::Snd(a) => {
                let a = self.import(a, memo)?;
                self.push(FlatNode::Snd(a))?
            }
            Node::ElimNat(a, b, c, d) => {
                let a = self.import(a, memo)?;
                let b = self.import(b, memo)?;
                let c = self.import(c, memo)?;
                let d = self.import(d, memo)?;
                self.push(FlatNode::ElimNat(a, b, c, d))?
            }
            _ => self.push_raw(root)?,
        };
        memo.insert(key, id);
        Ok(id)
    }

    pub(crate) fn export(&self, root: FlatId) -> Expr {
        let mut memo: Vec<Option<Expr>> = vec![None; self.nodes.len()];
        self.export_into(root, &mut memo)
    }

    fn export_into(&self, root: FlatId, memo: &mut [Option<Expr>]) -> Expr {
        if let Some(e) = &memo[root.0 as usize] {
            return e.clone();
        }
        let mut stack = vec![(root, false)];
        while let Some((id, ready)) = stack.pop() {
            if memo[id.0 as usize].is_some() {
                continue;
            }
            let node = self.nodes[id.0 as usize];
            if !ready {
                stack.push((id, true));
                match node {
                    FlatNode::Succ(a) | FlatNode::Fst(a) | FlatNode::Snd(a) => {
                        if memo[a.0 as usize].is_none() { stack.push((a, false)); }
                    }
                    FlatNode::Refl(a, b) | FlatNode::Pi(a, b) | FlatNode::Lam(a, b) | FlatNode::App(a, b) => {
                        if memo[a.0 as usize].is_none() { stack.push((a, false)); }
                        if memo[b.0 as usize].is_none() { stack.push((b, false)); }
                    }
                    FlatNode::Id(a, b, c) | FlatNode::J(a, b, c) | FlatNode::Pair(a, b, c) => {
                        if memo[a.0 as usize].is_none() { stack.push((a, false)); }
                        if memo[b.0 as usize].is_none() { stack.push((b, false)); }
                        if memo[c.0 as usize].is_none() { stack.push((c, false)); }
                    }
                    FlatNode::ElimNat(a, b, c, d) => {
                        for x in [a, b, c, d] {
                            if memo[x.0 as usize].is_none() { stack.push((x, false)); }
                        }
                    }
                    _ => {}
                }
                continue;
            }
            let get = |x: FlatId| memo[x.0 as usize].as_ref().unwrap().clone();
            let expr = match node {
                FlatNode::Nat => Node::Nat.expr(),
                FlatNode::Zero => Node::Zero.expr(),
                FlatNode::Succ(a) => Node::Succ(get(a)).expr(),
                FlatNode::NatLit(k) => Node::NatLit(k).expr(),
                FlatNode::NatBig128(lo, hi) => Node::NatBig(vec![lo, hi]).expr(),
                FlatNode::Var(i) => Node::Var(i).expr(),
                FlatNode::Const0(i) => Node::Const(i, vec![]).expr(),
                FlatNode::Empty0 => Node::Empty(LevelExpr::zero()).expr(),
                FlatNode::Id(a, b, c) => Node::Id(get(a), get(b), get(c)).expr(),
                FlatNode::Refl(a, b) => Node::Refl(get(a), get(b)).expr(),
                FlatNode::Pi(a, b) => Node::Pi(get(a), get(b)).expr(),
                FlatNode::Lam(a, b) => Node::Lam(get(a), get(b)).expr(),
                FlatNode::App(a, b) => Node::App(get(a), get(b)).expr(),
                FlatNode::J(a, b, c) => Node::J(get(a), get(b), get(c)).expr(),
                FlatNode::Pair(a, b, c) => Node::Pair(get(a), get(b), get(c)).expr(),
                FlatNode::Fst(a) => Node::Fst(get(a)).expr(),
                FlatNode::Snd(a) => Node::Snd(get(a)).expr(),
                FlatNode::ElimNat(a, b, c, d) => Node::ElimNat(get(a), get(b), get(c), get(d)).expr(),
                FlatNode::Raw(idx) => self.raws[idx as usize].clone(),
            };
            memo[id.0 as usize] = Some(expr);
        }
        memo[root.0 as usize].as_ref().unwrap().clone()
    }

    fn shift_inner(
        &mut self,
        id: FlatId,
        by: u32,
        cut: u32,
        fuel: &mut k1::Fuel,
        memo: &mut HashMap<(FlatId, u32), FlatId>,
    ) -> Result<FlatId> {
        if by == 0 || self.loose[id.0 as usize] <= cut {
            return Ok(id);
        }
        if let Some(&hit) = memo.get(&(id, cut)) {
            return Ok(hit);
        }
        fuel.tick()?;
        let out = match self.nodes[id.0 as usize] {
            FlatNode::Var(i) => {
                if i >= cut {
                    let next = i.checked_add(by).ok_or(OmegaError::Overflow)?;
                    self.push(FlatNode::Var(next))?
                } else {
                    id
                }
            }
            FlatNode::Succ(a) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                self.push(FlatNode::Succ(a))?
            }
            FlatNode::Fst(a) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                self.push(FlatNode::Fst(a))?
            }
            FlatNode::Snd(a) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                self.push(FlatNode::Snd(a))?
            }
            FlatNode::Refl(a, b) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                self.push(FlatNode::Refl(a, b))?
            }
            FlatNode::App(a, b) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                self.push(FlatNode::App(a, b))?
            }
            FlatNode::Pi(a, b) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut + 1, fuel, memo)?;
                self.push(FlatNode::Pi(a, b))?
            }
            FlatNode::Lam(a, b) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut + 1, fuel, memo)?;
                self.push(FlatNode::Lam(a, b))?
            }
            FlatNode::Id(a, b, c) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                let c = self.shift_inner(c, by, cut, fuel, memo)?;
                self.push(FlatNode::Id(a, b, c))?
            }
            FlatNode::J(a, b, c) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                let c = self.shift_inner(c, by, cut, fuel, memo)?;
                self.push(FlatNode::J(a, b, c))?
            }
            FlatNode::Pair(a, b, c) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                let c = self.shift_inner(c, by, cut, fuel, memo)?;
                self.push(FlatNode::Pair(a, b, c))?
            }
            FlatNode::ElimNat(a, b, c, d) => {
                let a = self.shift_inner(a, by, cut, fuel, memo)?;
                let b = self.shift_inner(b, by, cut, fuel, memo)?;
                let c = self.shift_inner(c, by, cut, fuel, memo)?;
                let d = self.shift_inner(d, by, cut, fuel, memo)?;
                self.push(FlatNode::ElimNat(a, b, c, d))?
            }
            FlatNode::Raw(idx) => {
                let raw = self.raws[idx as usize].clone();
                let shifted = dag::shift(fuel, &raw, by as usize, cut as usize)?;
                self.import(&shifted, &mut HashMap::default())?
            }
            _ => id,
        };
        memo.insert((id, cut), out);
        Ok(out)
    }

    fn replace_inner(
        &mut self,
        id: FlatId,
        args: &[FlatId],
        depth: u32,
        fuel: &mut k1::Fuel,
        memo: &mut HashMap<(FlatId, u32), FlatId>,
        shifted_args: &mut HashMap<(usize, u32), FlatId>,
    ) -> Result<FlatId> {
        if self.loose[id.0 as usize] <= depth {
            return Ok(id);
        }
        if let Some(&hit) = memo.get(&(id, depth)) {
            return Ok(hit);
        }
        fuel.tick()?;
        let n = args.len() as u32;
        let out = match self.nodes[id.0 as usize] {
            FlatNode::Var(i) => {
                let rel = i - depth;
                if rel < n {
                    let arg_idx = (n - 1 - rel) as usize;
                    if depth == 0 {
                        args[arg_idx]
                    } else if let Some(&s) = shifted_args.get(&(arg_idx, depth)) {
                        s
                    } else {
                        let s = self.shift(args[arg_idx], depth, 0, fuel)?;
                        shifted_args.insert((arg_idx, depth), s);
                        s
                    }
                } else {
                    self.push(FlatNode::Var(i - n))?
                }
            }
            FlatNode::Succ(a) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Succ(a))?
            }
            FlatNode::Fst(a) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Fst(a))?
            }
            FlatNode::Snd(a) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Snd(a))?
            }
            FlatNode::Refl(a, b) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Refl(a, b))?
            }
            FlatNode::App(a, b) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::App(a, b))?
            }
            FlatNode::Pi(a, b) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth + 1, fuel, memo, shifted_args)?;
                self.push(FlatNode::Pi(a, b))?
            }
            FlatNode::Lam(a, b) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth + 1, fuel, memo, shifted_args)?;
                self.push(FlatNode::Lam(a, b))?
            }
            FlatNode::Id(a, b, c) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                let c = self.replace_inner(c, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Id(a, b, c))?
            }
            FlatNode::J(a, b, c) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                let c = self.replace_inner(c, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::J(a, b, c))?
            }
            FlatNode::Pair(a, b, c) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                let c = self.replace_inner(c, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::Pair(a, b, c))?
            }
            FlatNode::ElimNat(a, b, c, d) => {
                let a = self.replace_inner(a, args, depth, fuel, memo, shifted_args)?;
                let b = self.replace_inner(b, args, depth, fuel, memo, shifted_args)?;
                let c = self.replace_inner(c, args, depth, fuel, memo, shifted_args)?;
                let d = self.replace_inner(d, args, depth, fuel, memo, shifted_args)?;
                self.push(FlatNode::ElimNat(a, b, c, d))?
            }
            FlatNode::Raw(idx) => {
                let raw = self.raws[idx as usize].clone();
                let exported_args: Vec<Expr> = args.iter().map(|&x| self.export(x)).collect();
                let replaced = dag::replace(fuel, &raw, &exported_args, depth as usize, 0)?;
                self.import(&replaced, &mut HashMap::default())?
            }
            _ => id,
        };
        memo.insert((id, depth), out);
        Ok(out)
    }

    fn replace_const_inner(
        &mut self,
        id: FlatId,
        target: u32,
        with: FlatId,
        memo: &mut HashMap<FlatId, FlatId>,
    ) -> Result<FlatId> {
        if let Some(&hit) = memo.get(&id) {
            return Ok(hit);
        }
        let out = match self.nodes[id.0 as usize] {
            FlatNode::Const0(i) if i == target => with,
            FlatNode::Succ(a) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                self.push(FlatNode::Succ(a))?
            }
            FlatNode::Fst(a) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                self.push(FlatNode::Fst(a))?
            }
            FlatNode::Snd(a) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                self.push(FlatNode::Snd(a))?
            }
            FlatNode::Refl(a, b) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                self.push(FlatNode::Refl(a, b))?
            }
            FlatNode::App(a, b) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                self.push(FlatNode::App(a, b))?
            }
            FlatNode::Pi(a, b) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                self.push(FlatNode::Pi(a, b))?
            }
            FlatNode::Lam(a, b) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                self.push(FlatNode::Lam(a, b))?
            }
            FlatNode::Id(a, b, c) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                let c = self.replace_const_inner(c, target, with, memo)?;
                self.push(FlatNode::Id(a, b, c))?
            }
            FlatNode::J(a, b, c) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                let c = self.replace_const_inner(c, target, with, memo)?;
                self.push(FlatNode::J(a, b, c))?
            }
            FlatNode::Pair(a, b, c) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                let c = self.replace_const_inner(c, target, with, memo)?;
                self.push(FlatNode::Pair(a, b, c))?
            }
            FlatNode::ElimNat(a, b, c, d) => {
                let a = self.replace_const_inner(a, target, with, memo)?;
                let b = self.replace_const_inner(b, target, with, memo)?;
                let c = self.replace_const_inner(c, target, with, memo)?;
                let d = self.replace_const_inner(d, target, with, memo)?;
                self.push(FlatNode::ElimNat(a, b, c, d))?
            }
            FlatNode::Raw(idx) => {
                let raw = self.raws[idx as usize].clone();
                let w = self.export(with);
                let out_e = dag::replace_const(&raw, target, &w, &mut HashMap::default());
                if dag::ptr_eq(&out_e, &raw) {
                    id
                } else {
                    self.import(&out_e, &mut HashMap::default())?
                }
            }
            _ => id,
        };
        memo.insert(id, out);
        Ok(out)
    }

    fn abstract_const_inner(
        &mut self,
        id: FlatId,
        target: u32,
        depth: u32,
        memo: &mut HashMap<(FlatId, u32), FlatId>,
    ) -> Result<FlatId> {
        if let Some(&hit) = memo.get(&(id, depth)) {
            return Ok(hit);
        }
        let out = match self.nodes[id.0 as usize] {
            FlatNode::Const0(i) if i == target => self.push(FlatNode::Var(depth + 1))?,
            FlatNode::Succ(a) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                self.push(FlatNode::Succ(a))?
            }
            FlatNode::Fst(a) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                self.push(FlatNode::Fst(a))?
            }
            FlatNode::Snd(a) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                self.push(FlatNode::Snd(a))?
            }
            FlatNode::Refl(a, b) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                self.push(FlatNode::Refl(a, b))?
            }
            FlatNode::App(a, b) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                self.push(FlatNode::App(a, b))?
            }
            FlatNode::Pi(a, b) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth + 1, memo)?;
                self.push(FlatNode::Pi(a, b))?
            }
            FlatNode::Lam(a, b) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth + 1, memo)?;
                self.push(FlatNode::Lam(a, b))?
            }
            FlatNode::Id(a, b, c) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                let c = self.abstract_const_inner(c, target, depth, memo)?;
                self.push(FlatNode::Id(a, b, c))?
            }
            FlatNode::J(a, b, c) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                let c = self.abstract_const_inner(c, target, depth, memo)?;
                self.push(FlatNode::J(a, b, c))?
            }
            FlatNode::Pair(a, b, c) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                let c = self.abstract_const_inner(c, target, depth, memo)?;
                self.push(FlatNode::Pair(a, b, c))?
            }
            FlatNode::ElimNat(a, b, c, d) => {
                let a = self.abstract_const_inner(a, target, depth, memo)?;
                let b = self.abstract_const_inner(b, target, depth, memo)?;
                let c = self.abstract_const_inner(c, target, depth, memo)?;
                let d = self.abstract_const_inner(d, target, depth, memo)?;
                self.push(FlatNode::ElimNat(a, b, c, d))?
            }
            FlatNode::Raw(idx) => {
                let raw = self.raws[idx as usize].clone();
                let out_e = k1_nat::replaced(&raw, target, &|d| Node::Var(d + 1).expr(), depth)?;
                if dag::ptr_eq(&out_e, &raw) {
                    id
                } else {
                    self.import(&out_e, &mut HashMap::default())?
                }
            }
            _ => id,
        };
        memo.insert((id, depth), out);
        Ok(out)
    }
}

impl TermArena for FlatArena {
    type Id = FlatId;

    #[inline]
    fn view(&self, id: FlatId) -> TermView<FlatId> {
        match self.nodes[id.0 as usize] {
            FlatNode::Nat => TermView::Nat,
            FlatNode::Zero => TermView::Zero,
            FlatNode::Succ(x) => TermView::Succ(x),
            FlatNode::NatLit(k) => TermView::NatLit(k),
            FlatNode::NatBig128(lo, hi) => TermView::NatBig128(u128::from(lo) | (u128::from(hi) << 64)),
            FlatNode::Var(i) => TermView::Var(i),
            FlatNode::Const0(i) => TermView::Const0(i),
            FlatNode::Empty0 => TermView::Empty0,
            FlatNode::Id(a, b, c) => TermView::Id(a, b, c),
            FlatNode::Refl(a, b) => TermView::Refl(a, b),
            FlatNode::Pi(a, b) => TermView::Pi(a, b),
            FlatNode::Lam(a, b) => TermView::Lam(a, b),
            FlatNode::App(a, b) => TermView::App(a, b),
            FlatNode::Pair(a, b, c) => TermView::Pair(a, b, c),
            FlatNode::Fst(a) => TermView::Fst(a),
            FlatNode::Snd(a) => TermView::Snd(a),
            FlatNode::ElimNat(a, b, c, d) => TermView::ElimNat(a, b, c, d),
            FlatNode::J(..) | FlatNode::Raw(_) => TermView::Other,
        }
    }

    #[inline] fn nat(&mut self) -> Result<FlatId> { self.push(FlatNode::Nat) }
    #[inline] fn zero(&mut self) -> Result<FlatId> { self.push(FlatNode::Zero) }
    #[inline] fn succ(&mut self, x: FlatId) -> Result<FlatId> { self.push(FlatNode::Succ(x)) }
    #[inline] fn nat_lit(&mut self, k: u64) -> Result<FlatId> { self.push(FlatNode::NatLit(k)) }
    #[inline] fn nat_big128(&mut self, k: u128) -> Result<FlatId> {
        self.push(FlatNode::NatBig128(k as u64, (k >> 64) as u64))
    }
    #[inline] fn var(&mut self, i: u32) -> Result<FlatId> { self.push(FlatNode::Var(i)) }
    #[inline] fn const0(&mut self, id: u32) -> Result<FlatId> { self.push(FlatNode::Const0(id)) }
    #[inline] fn empty0(&mut self) -> Result<FlatId> { self.push(FlatNode::Empty0) }
    #[inline] fn id_ty(&mut self, ty: FlatId, a: FlatId, b: FlatId) -> Result<FlatId> { self.push(FlatNode::Id(ty, a, b)) }
    #[inline] fn refl(&mut self, ty: FlatId, x: FlatId) -> Result<FlatId> { self.push(FlatNode::Refl(ty, x)) }
    #[inline] fn pi(&mut self, a: FlatId, b: FlatId) -> Result<FlatId> { self.push(FlatNode::Pi(a, b)) }
    #[inline] fn lam(&mut self, a: FlatId, b: FlatId) -> Result<FlatId> { self.push(FlatNode::Lam(a, b)) }
    #[inline] fn app(&mut self, f: FlatId, x: FlatId) -> Result<FlatId> { self.push(FlatNode::App(f, x)) }
    #[inline] fn j(&mut self, fam: FlatId, base: FlatId, eq: FlatId) -> Result<FlatId> { self.push(FlatNode::J(fam, base, eq)) }
    #[inline] fn elim_nat(&mut self, m: FlatId, base: FlatId, step: FlatId, x: FlatId) -> Result<FlatId> {
        self.push(FlatNode::ElimNat(m, base, step, x))
    }

    fn shift(&mut self, id: FlatId, by: u32, cut: u32, fuel: &mut k1::Fuel) -> Result<FlatId> {
        if by == 0 || self.loose[id.0 as usize] <= cut {
            return Ok(id);
        }
        self.shift_inner(id, by, cut, fuel, &mut HashMap::default())
    }

    fn subst(&mut self, id: FlatId, arg: FlatId, fuel: &mut k1::Fuel) -> Result<FlatId> {
        if self.loose[id.0 as usize] == 0 {
            return Ok(id);
        }
        self.replace_inner(id, &[arg], 0, fuel, &mut HashMap::default(), &mut HashMap::default())
    }

    fn replace(&mut self, id: FlatId, args: &[FlatId], depth: u32, fuel: &mut k1::Fuel) -> Result<FlatId> {
        if self.loose[id.0 as usize] <= depth {
            return Ok(id);
        }
        self.replace_inner(id, args, depth, fuel, &mut HashMap::default(), &mut HashMap::default())
    }

    fn replace_const(&mut self, id: FlatId, target: u32, with: FlatId) -> Result<FlatId> {
        self.replace_const_inner(id, target, with, &mut HashMap::default())
    }

    fn abstract_const_under_j(&mut self, id: FlatId, target: u32) -> Result<FlatId> {
        self.abstract_const_inner(id, target, 0, &mut HashMap::default())
    }

    fn mentions(&self, root: FlatId, found: &mut [bool]) {
        fn go(
            a: &FlatArena,
            id: FlatId,
            depth: u32,
            found: &mut [bool],
            seen: &mut HashSet<(FlatId, u32)>,
        ) {
            if a.loose[id.0 as usize] <= depth {
                return;
            }
            if !seen.insert((id, depth)) {
                return;
            }
            match a.nodes[id.0 as usize] {
                FlatNode::Var(i) => {
                    let rel = (i - depth) as usize;
                    if rel < found.len() {
                        found[rel] = true;
                    }
                }
                FlatNode::Succ(x) | FlatNode::Fst(x) | FlatNode::Snd(x) => go(a, x, depth, found, seen),
                FlatNode::Refl(x, y) | FlatNode::App(x, y) => {
                    go(a, x, depth, found, seen);
                    go(a, y, depth, found, seen);
                }
                FlatNode::Pi(x, y) | FlatNode::Lam(x, y) => {
                    go(a, x, depth, found, seen);
                    go(a, y, depth + 1, found, seen);
                }
                FlatNode::Id(x, y, z) | FlatNode::J(x, y, z) | FlatNode::Pair(x, y, z) => {
                    go(a, x, depth, found, seen);
                    go(a, y, depth, found, seen);
                    go(a, z, depth, found, seen);
                }
                FlatNode::ElimNat(w, x, y, z) => {
                    go(a, w, depth, found, seen);
                    go(a, x, depth, found, seen);
                    go(a, y, depth, found, seen);
                    go(a, z, depth, found, seen);
                }
                FlatNode::Raw(idx) => {
                    dag::mentions(&a.raws[idx as usize], depth, found);
                }
                _ => {}
            }
        }
        go(self, root, 0, found, &mut HashSet::default());
    }

    #[inline]
    fn term_eq(&self, a: FlatId, b: FlatId) -> bool {
        a == b
    }
}
