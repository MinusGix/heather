#![forbid(unsafe_code)]
//! Untrusted proof builders over core syntax. Builders support open terms.
//! Check standalone builders against the intended type with [k1::Env::add] or
//! [k1::Env::check_decl]. J infers its final endpoint from the supplied proof.
//! [Simp] checks goals under a local telescope against its borrowed [Draft] prefix.
//! Use [Simp::finite_cases] for truth tables, [Simp::frame] for register
//! preservation, [Simp::expose] for fold equations and [Simp::rewrite_exact]
//! for ordered local paths. Each checks its output before returning it.
//! [Simp::chain_eq] composes calculations, [Simp::congr_args] changes arguments,
//! and [Simp::nat_ring] proves small polynomial identities using [NatLemmas].
//! [Simp::abel] and [Simp::ring] prove identities over an arbitrary carrier
//! using [AlgebraLemmas]. [Simp::linarith] combines local bounds using [OrderLemmas].
//! [Simp::rw] selects occurrences across both endpoints. [Simp::rw_then]
//! transports a continuation through rewrites of a goal. [Simp::unfold_eq]
//! expands named heads. [Simp::ext_sigma] and [Simp::ext_pi] prove pair
//! and function equality respectively.

use k1::hash::HashMap;
#[cfg(test)]
use k1::Draft;
use k1::{Decl, Error, Expr, Fuel, Node::*, Result};

mod env;
pub use env::{EntryRef, KernelEnv};
mod abel;
pub use abel::{AlgebraLemmas, GroupLemmas, ProductLemmas, RelationLemmas};
mod decide;
mod grind;
mod expose;
mod order;
mod producers;
pub mod live;
mod names;
use names::Names;
mod ring;
mod ideal;
pub use ideal::{combination, Poly};
mod farkas;
pub use farkas::contradiction;
mod rat;
pub use rat::RatIds;
mod rw;
pub use order::OrderLemmas;
pub use producers::ProofError;
pub use ring::NatLemmas;
pub use rw::RwStep;

const FUEL: u64 = 1_000_000;
/// The steps for a check that the kernel repeats.
pub const CHECK: u64 = 50_000;

fn lift(e: &Expr, n: usize) -> Result<Expr> {
    Fuel::new(FUEL).shift(e, n, 0)
}

pub fn refl(ty: Expr, x: Expr) -> Expr {
    Refl(ty, x).expr()
}

// J abstracts over both the new endpoint and its path from the fixed endpoint.
// The conclusion is expressed under just the endpoint binder.
fn eliminate(ty: Expr, x: Expr, conclusion: Expr, base: Expr, eq: Expr) -> Result<Expr> {
    let path = Id(lift(&ty, 1)?, lift(&x, 1)?, Var(0).expr()).expr();
    let family = Lam(ty, Lam(path, lift(&conclusion, 1)?).expr()).expr();
    Ok(J(family, base, eq).expr())
}

/// Reverse an equality by path induction.
pub fn sym(ty: Expr, x: Expr, _y: Expr, eq: Expr) -> Result<Expr> {
    let end = Id(lift(&ty, 1)?, Var(0).expr(), lift(&x, 1)?).expr();
    eliminate(ty.clone(), x.clone(), end, refl(ty, x), eq)
}

pub fn trans(ty: Expr, x: Expr, y: Expr, _z: Expr, eq1: Expr, eq2: Expr) -> Result<Expr> {
    let end = Id(lift(&ty, 1)?, lift(&x, 1)?, Var(0).expr()).expr();
    eliminate(ty, y, end, eq1, eq2)
}

pub fn cong(dom: Expr, cod: Expr, f: Expr, x: Expr, _y: Expr, eq: Expr) -> Result<Expr> {
    let fx = f.app(x.clone());
    let end = Id(
        lift(&cod, 1)?,
        lift(&fx, 1)?,
        lift(&f, 1)?.app(Var(0).expr()),
    )
    .expr();
    eliminate(dom, x, end, refl(cod, fx), eq)
}

/// Transport along eq. For reverse transport swap endpoints and pass [sym].
pub fn rewrite_eq(
    ty: Expr,
    lhs: Expr,
    _rhs: Expr,
    eq: Expr,
    motive: Expr,
    body: Expr,
) -> Result<Expr> {
    eliminate(ty, lhs, lift(&motive, 1)?.app(Var(0).expr()), body, eq)
}

/// First-order pattern over applications, Succ, closed atoms and de Bruijn
/// variables. The proof takes params in telescope (outermost first) order.
pub struct Rule {
    pub head_const: u32,
    pub params: Vec<Expr>,
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof: Expr,
}

/// A check that reached one of its limits found nothing wrong.
pub fn settled<T>(checked: Result<T>) -> Result<()> {
    match checked {
        Ok(_) | Err(Error::Fuel | Error::Depth) => Ok(()),
        Err(e) => Err(e),
    }
}

fn head(e: &Expr) -> Option<u32> {
    let mut h = e;
    while let App(f, _) = &**h {
        h = f;
    }
    if let Const(i, _) = **h { Some(i) } else { None }
}

fn matches_term(names: Names<'_>, p: &Expr, e: &Expr, slots: &mut [Option<Expr>]) -> bool {
    // With no pattern parameters all local variables are rigid.
    if slots.is_empty() {
        return names.same(p, e);
    }
    if let Some((p, e)) = names.unfold(p, e) {
        return matches_term(names, &p, &e, slots);
    }
    match (&**p, &**e) {
        (Var(i), _) => slots
            .get_mut(*i as usize)
            .is_some_and(|s| names.same(s.get_or_insert_with(|| e.clone()), e)),
        (App(f, a), App(g, b)) => matches_term(names, f, g, slots) && matches_term(names, a, b, slots),
        (Succ(a), Succ(b)) => matches_term(names, a, b, slots),
        _ => p.loose_bvars() == 0 && names.same(p, e),
    }
}

fn bind(ctx: &[Expr], ctor: fn(Expr, Expr) -> k1::Node, body: Expr) -> Expr {
    ctx.iter()
        .rev()
        .fold(body, |b, t| ctor(t.clone(), b).expr())
}

/// Compacted view of a local telescope keeping only the bindings transitively
/// referenced by a set of terms, with DAG-memoized de Bruijn index remapping.
pub(crate) struct CompactCtx {
    pub(crate) ctx: Vec<Expr>,
    old_len: usize,
    old_levels: Vec<usize>,
    new_levels: Vec<Option<usize>>,
}

impl CompactCtx {
    pub(crate) fn for_terms(ctx: &[Expr], terms: &[&Expr]) -> Option<Self> {
        let n = ctx.len();
        if n == 0 {
            return None;
        }
        let mut live = vec![false; n];
        for t in terms {
            if !mark_free(t, n, &mut live) {
                return None;
            }
        }
        for lvl in (0..n).rev() {
            if live[lvl] && !mark_free(&ctx[lvl], lvl, &mut live) {
                return None;
            }
        }
        if live.iter().all(|&b| b) {
            return None;
        }
        let mut old_levels = Vec::new();
        let mut new_levels = vec![None; n];
        for (lvl, &keep) in live.iter().enumerate() {
            if keep {
                new_levels[lvl] = Some(old_levels.len());
                old_levels.push(lvl);
            }
        }
        let mut compact = Vec::with_capacity(old_levels.len());
        for (new_lvl, &old_lvl) in old_levels.iter().enumerate() {
            compact.push(remap_expr(&ctx[old_lvl], old_lvl, new_lvl, &new_levels));
        }
        Some(Self {
            ctx: compact,
            old_len: n,
            old_levels,
            new_levels,
        })
    }

    pub(crate) fn remap(&self, e: &Expr) -> Expr {
        remap_expr(e, self.old_len, self.ctx.len(), &self.new_levels)
    }

    pub(crate) fn unmap(&self, e: &Expr) -> Expr {
        unmap_expr(e, self.ctx.len(), self.old_len, &self.old_levels)
    }
}

/// Mark every context level free in `root` (with `base_len` enclosing bindings).
/// Returns `false` if any free variable index is out of range (`>= base_len`).
fn mark_free(root: &Expr, base_len: usize, live: &mut [bool]) -> bool {
    let mut stack = vec![(root, 0usize)];
    let mut seen: k1::hash::HashSet<(*const k1::Node, usize)> = Default::default();
    while let Some((e, depth)) = stack.pop() {
        if e.loose_bvars() <= depth as u64 {
            continue;
        }
        let key = (std::ptr::from_ref(&**e), depth);
        if !seen.insert(key) {
            continue;
        }
        match &**e {
            Var(i) => {
                if let Some(idx) = (*i as usize).checked_sub(depth) {
                    let Some(lvl) = base_len.checked_sub(1 + idx) else {
                        return false;
                    };
                    live[lvl] = true;
                }
            }
            Const(..) | Sort(_) | Unit(_) | Triv(_) | Empty(_) | SEmpty(_) | Nat | Zero
            | NatLit(_) | NatBig(_) => {}
            Fst(a) | Snd(a) | Squash(a) | UnsquashEmpty(a) | Succ(a) => {
                stack.push((a, depth));
            }
            Pi(a, b) | Lam(a, b) | Sigma(a, b) => {
                stack.push((a, depth));
                stack.push((b, depth + 1));
            }
            App(a, b)
            | Refl(a, b)
            | SRefl(a, b)
            | MkSquash(a, b)
            | ElimEmpty(a, b)
            | ElimSEmpty(a, b) => {
                stack.push((a, depth));
                stack.push((b, depth));
            }
            Pair(a, b, c) | Id(a, b, c) | SEq(a, b, c) | J(a, b, c) | ElimSquash(a, b, c) => {
                stack.push((a, depth));
                stack.push((b, depth));
                stack.push((c, depth));
            }
            ElimNat(a, b, c, d) => {
                stack.push((a, depth));
                stack.push((b, depth));
                stack.push((c, depth));
                stack.push((d, depth));
            }
        }
    }
    true
}

fn remap_expr(e: &Expr, old_base: usize, new_base: usize, new_levels: &[Option<usize>]) -> Expr {
    fn go(
        e: &Expr,
        depth: usize,
        old_base: usize,
        new_base: usize,
        new_levels: &[Option<usize>],
        memo: &mut HashMap<(*const k1::Node, usize), Expr>,
    ) -> Expr {
        if e.loose_bvars() <= depth as u64 {
            return e.clone();
        }
        let key = (std::ptr::from_ref(&**e), depth);
        if let Some(hit) = memo.get(&key) {
            return hit.clone();
        }
        let out = if let Var(i) = **e {
            if let Some(idx) = (i as usize).checked_sub(depth) {
                let old_lvl = old_base - 1 - idx;
                let new_lvl = new_levels[old_lvl].expect("live context level");
                let new_idx = new_base - 1 - new_lvl;
                Var((new_idx + depth) as u32).expr()
            } else {
                e.clone()
            }
        } else {
            e.map(
                &mut (),
                |_, child, by| Ok(go(child, depth + by as usize, old_base, new_base, new_levels, memo)),
                |_, l| Ok(l.clone()),
            )
            .expect("infallible remap")
            .expr()
        };
        memo.insert(key, out.clone());
        out
    }
    go(e, 0, old_base, new_base, new_levels, &mut HashMap::default())
}

fn unmap_expr(e: &Expr, new_base: usize, old_base: usize, old_levels: &[usize]) -> Expr {
    fn go(
        e: &Expr,
        depth: usize,
        new_base: usize,
        old_base: usize,
        old_levels: &[usize],
        memo: &mut HashMap<(*const k1::Node, usize), Expr>,
    ) -> Expr {
        if e.loose_bvars() <= depth as u64 {
            return e.clone();
        }
        let key = (std::ptr::from_ref(&**e), depth);
        if let Some(hit) = memo.get(&key) {
            return hit.clone();
        }
        let out = if let Var(i) = **e {
            if let Some(idx) = (i as usize).checked_sub(depth) {
                let new_lvl = new_base - 1 - idx;
                let old_lvl = old_levels[new_lvl];
                let old_idx = old_base - 1 - old_lvl;
                Var((old_idx + depth) as u32).expr()
            } else {
                e.clone()
            }
        } else {
            e.map(
                &mut (),
                |_, child, by| Ok(go(child, depth + by as usize, new_base, old_base, old_levels, memo)),
                |_, l| Ok(l.clone()),
            )
            .expect("infallible unmap")
            .expr()
        };
        memo.insert(key, out.clone());
        out
    }
    go(e, 0, new_base, old_base, old_levels, &mut HashMap::default())
}

pub struct Simp<'a> {
    env: &'a dyn KernelEnv,
    universes: u16,
    ctx: &'a [Expr],
    rules: HashMap<u32, Vec<Rule>>,
    attempts: usize,
    residual: Option<(Expr, Expr)>,
}

struct Exact {
    lhs: Expr,
    rhs: Expr,
    proof: Expr,
}

type Step = (Expr, Expr); // new endpoint and path to it

impl<'a> Simp<'a> {
    pub fn new(env: &'a dyn KernelEnv) -> Self {
        Self::in_context(env, 0, &[])
    }

    /// Local domains are outermost first, each scoped over its predecessors.
    pub fn in_context(env: &'a dyn KernelEnv, universes: u16, ctx: &'a [Expr]) -> Self {
        Self {
            env,
            universes,
            ctx,
            rules: HashMap::default(),
            attempts: 0,
            residual: None,
        }
    }

    pub fn insert(&mut self, rule: Rule) -> Result<()> {
        // Infer the carrier under the telescope without extending the environment.
        let inferred = self.infer(&bind(&rule.params, Lam, rule.lhs.clone()))?;
        let mut ty = &inferred;
        for _ in &rule.params {
            let Pi(_, rest) = &**ty else {
                return Err(Error::Expected("Pi"));
            };
            ty = rest;
        }
        let law = Id(ty.clone(), rule.lhs.clone(), rule.rhs.clone()).expr();
        self.check(bind(&rule.params, Pi, law), rule.proof.clone())?;
        self.register(rule)
    }

    /// Infer a rule from a core proof. An applied theorem or local equality
    /// with no remaining parameters matches its exact left endpoint.
    pub fn insert_proof(&mut self, proof: Expr) -> Result<()> {
        let inferred = self.infer_known(&proof)?;
        // A local IH may still have the induction motive applied to a child.
        let inferred = if matches!(*inferred, Id(..) | Pi(..)) {
            inferred
        } else {
            self.whnf(&inferred)?
        };
        let mut ty = &inferred;
        let mut params = vec![];
        while let Pi(domain, rest) = &**ty {
            params.push(domain.clone());
            ty = rest;
        }
        let Id(_, lhs, rhs) = &**ty else {
            return Err(Error::Expected("equality rewrite rule"));
        };
        self.register(Rule {
            head_const: head(lhs).ok_or(Error::Expected("constant-headed left side"))?,
            params,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            proof,
        })
    }

    fn register(&mut self, rule: Rule) -> Result<()> {
        let mut slots = vec![None; rule.params.len()];
        if head(&rule.lhs) != Some(rule.head_const)
            || !matches_term(Names(self.env), &rule.lhs, &rule.lhs, &mut slots)
            || slots.contains(&None)
        {
            return Err(Error::Expected("constant pattern binding every parameter"));
        }
        self.rules.entry(rule.head_const).or_default().push(rule);
        Ok(())
    }

    /// Endpoints left by a failed simp or expose conversion.
    pub fn residual(&self) -> Option<&(Expr, Expr)> {
        self.residual.as_ref()
    }

    /// Candidate patterns tried during the most recent call.
    pub fn attempts(&self) -> usize {
        self.attempts
    }

    /// Fast unchecked type lookup for terms already known to be well-typed in `self.ctx`.
    /// Avoids wrapping the full context in `Lam`s and re-checking every domain in the kernel.
    fn infer_fast(&self, e: &Expr) -> Option<Expr> {
        match &**e {
            Var(i) => {
                let idx = *i as usize;
                let lvl = self.ctx.len().checked_sub(1 + idx)?;
                lift(&self.ctx[lvl], idx + 1).ok()
            }
            Zero | NatLit(_) | NatBig(_) | Succ(_) => Some(Nat.expr()),
            Const(id, ls) => {
                let entry = self.env.decl(*id).ok()?;
                if ls.is_empty() {
                    Some(entry.ty.clone())
                } else {
                    Fuel::new(FUEL).levels(&entry.ty, ls).ok()
                }
            }
            App(f, a) => {
                let ft = self.infer_fast(f)?;
                let Pi(_, cod) = &*ft else { return None };
                if cod.loose_bvars() == 0 {
                    Some(cod.clone())
                } else {
                    Fuel::new(FUEL).sub(cod, a).ok()
                }
            }
            Refl(ty, x) => Some(Id(ty.clone(), x.clone(), x.clone()).expr()),
            SRefl(ty, x) => Some(SEq(ty.clone(), x.clone(), x.clone()).expr()),
            Pair(sig, _, _) => Some(sig.clone()),
            Triv(l) => Some(Unit(l.clone()).expr()),
            _ => None,
        }
    }

    /// Type of an already-well-typed subterm, using the O(1) structural fast path
    /// before falling back to kernel inference.
    pub(crate) fn infer_known(&self, e: &Expr) -> Result<Expr> {
        if let Some(ty) = self.infer_fast(e) {
            return Ok(ty);
        }
        self.infer(e)
    }

    fn infer(&self, e: &Expr) -> Result<Expr> {
        if let Some(compact) = CompactCtx::for_terms(self.ctx, &[e]) {
            let ce = compact.remap(e);
            let inferred = self
                .env
                .infer(self.universes, &bind(&compact.ctx, Lam, ce), FUEL)?;
            let mut ty = &inferred;
            for _ in &compact.ctx {
                let Pi(_, rest) = &**ty else {
                    return Err(Error::Expected("Pi"));
                };
                ty = rest;
            }
            return Ok(compact.unmap(ty));
        }
        let inferred = self
            .env
            .infer(self.universes, &bind(self.ctx, Lam, e.clone()), FUEL)?;
        let mut ty = &inferred;
        for _ in self.ctx {
            let Pi(_, rest) = &**ty else {
                return Err(Error::Expected("Pi"));
            };
            ty = rest;
        }
        Ok(ty.clone())
    }

    /// Refuse a proof that this checker finds wrong. It has no shortcut for
    /// equal terms, so two copies of one stuck loop can take all its steps.
    /// That says nothing about the proof, and the kernel checks it anyway.
    fn check(&self, ty: Expr, proof: Expr) -> Result<()> {
        if let Some(compact) = CompactCtx::for_terms(self.ctx, &[&ty, &proof]) {
            let ty = compact.remap(&ty);
            let proof = compact.remap(&proof);
            return settled(self.env.check_decl(
                &Decl::Def {
                    univ_params: self.universes,
                    ty: bind(&compact.ctx, Pi, ty),
                    body: bind(&compact.ctx, Lam, proof),
                    reducible: false,
                },
                CHECK,
            ));
        }
        settled(self.env.check_decl(
            &Decl::Def {
                univ_params: self.universes,
                ty: bind(self.ctx, Pi, ty),
                body: bind(self.ctx, Lam, proof),
                reducible: false,
            },
            CHECK,
        ))
    }

    fn step(&mut self, e: &Expr, work: &mut Fuel, exact: Option<&Exact>) -> Result<Option<Step>> {
        work.tick()?;
        work.enter()?;
        let result = self.step_inner(e, work, exact);
        work.leave();
        result
    }

    fn step_inner(
        &mut self,
        e: &Expr,
        work: &mut Fuel,
        exact: Option<&Exact>,
    ) -> Result<Option<Step>> {
        if let Some(rule) = exact {
            if Names(self.env).same(e, &rule.lhs) {
                return Ok(Some((rule.rhs.clone(), rule.proof.clone())));
            }
        } else if let Some(bucket) = head(e).and_then(|i| self.rules.get(&i)) {
            for rule in bucket {
                work.tick()?;
                self.attempts += 1;
                let mut slots = vec![None; rule.params.len()];
                if matches_term(Names(self.env), &rule.lhs, e, &mut slots) {
                    let args: Vec<_> = slots.into_iter().rev().flatten().collect();
                    let rhs = work.replace(&rule.rhs, &args, 0, 0)?;
                    return Ok(Some((rhs, rule.proof.apps(args))));
                }
            }
        }
        // Lift one step through a nondependent context, including partial applications.
        let (x, y, path, context, next) = match &**e {
            App(f, a) => {
                if let Some((g, p)) = self.step(f, work, exact)? {
                    let apply = Lam(self.infer_known(f)?, Var(0).expr().app(lift(a, 1)?)).expr();
                    (f, g.clone(), p, apply, g.app(a.clone()))
                } else if let Some((b, p)) = self.step(a, work, exact)? {
                    (a, b.clone(), p, f.clone(), f.app(b))
                } else {
                    return Ok(None);
                }
            }
            Succ(a) => {
                let Some((b, p)) = self.step(a, work, exact)? else {
                    return Ok(None);
                };
                (
                    a,
                    b.clone(),
                    p,
                    Lam(Nat.expr(), Succ(Var(0).expr()).expr()).expr(),
                    Succ(b).expr(),
                )
            }
            _ => return Ok(None),
        };
        let proof = cong(self.infer_known(x)?, self.infer_known(e)?, context, x.clone(), y, path)?;
        Ok(Some((next, proof)))
    }

    fn normalize(
        &mut self,
        ty: &Expr,
        start: &Expr,
        budget: &mut usize,
        work: &mut Fuel,
    ) -> Result<Step> {
        let mut x = start.clone();
        let mut path = refl(ty.clone(), x.clone());
        while let Some((y, p)) = self.step(&x, work, None)? {
            *budget = budget.checked_sub(1).ok_or(Error::Fuel)?;
            path = trans(ty.clone(), start.clone(), x, y.clone(), path, p)?;
            x = y;
        }
        Ok((x, path))
    }

    /// Rewrite outermost first, descending through nondependent applications
    /// and successors. Both sides share a step limit. Exhaustion returns
    /// [Error::Fuel], as does exhausting the kernel's own work limit.
    pub fn simp_eq(&mut self, goal: &Expr, mut budget: usize) -> Result<Expr> {
        self.residual = None;
        let Id(t, l, r) = &**goal else {
            return Err(Error::Expected("Id"));
        };
        self.attempts = 0;
        self.infer(goal)?;
        let mut work = Fuel::new(FUEL);
        let (a, p) = self.normalize(t, l, &mut budget, &mut work)?;
        let (b, q) = self.normalize(t, r, &mut budget, &mut work)?;
        if !self.convertible(&a, &b)? {
            self.residual = Some((a, b));
            return Err(Error::Mismatch);
        }
        let back = sym(t.clone(), r.clone(), b, q)?;
        let proof = trans(t.clone(), l.clone(), a, r.clone(), p, back)?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}
