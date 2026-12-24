#![forbid(unsafe_code)]
//! Untrusted proof builders over core syntax. Builders support open terms.
//! Check standalone builders against the intended type with [Env::add] or
//! [Env::check_decl]. J infers its final endpoint from the supplied proof.
//! [Simp] checks goals under a local telescope against its borrowed kernel prefix.
//! Use [Simp::finite_cases] for truth tables, [Simp::frame] for register
//! preservation, [Simp::expose] for fold equations and [Simp::rewrite_exact]
//! for ordered local paths. Each checks its output before returning it.
//! [Simp::calc] chains equality and Nat order. [Simp::linarith_chain]
//! combines weighted Nat bounds using [NatOrder].
//! [Simp::chain_eq] composes calculations, [Simp::congr_args] changes arguments,
//! and [Simp::nat_ring] proves small polynomial identities using [NatLemmas].
//! [Simp::abel] and [Simp::ring] prove identities over an arbitrary carrier
//! using [AlgebraLemmas]. [Simp::linarith] combines local bounds using [OrderLemmas].
//! [Simp::rw] selects occurrences across both endpoints. [Simp::rw_then]
//! transports a continuation through rewrites of a goal. [Simp::unfold_eq]
//! expands named heads. [Simp::ext_sigma] and [Simp::ext_pi] prove pair
//! and function equality respectively.

use k1::hash::HashMap;
use k1::{Decl, Env, Error, Expr, Fuel, Node::*, Result};

mod abel;
pub use abel::{AlgebraLemmas, GroupLemmas, ProductLemmas, RelationLemmas};
mod calc;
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
pub use calc::{CalcRel, CalcStep};
pub use order::{NatOrder, OrderLemmas};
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

pub struct Simp<'a> {
    env: &'a Env,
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
    pub fn new(env: &'a Env) -> Self {
        Self::in_context(env, 0, &[])
    }

    /// Local domains are outermost first, each scoped over its predecessors.
    pub fn in_context(env: &'a Env, universes: u16, ctx: &'a [Expr]) -> Self {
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
        let inferred = self.infer(&proof)?;
        // A local IH may still have the induction motive applied to a child.
        let inferred = if matches!(*inferred, Id(..) | Pi(..)) {
            inferred
        } else {
            self.env
                .whnf_in(self.universes, self.ctx, &inferred, FUEL)?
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

    fn infer(&self, e: &Expr) -> Result<Expr> {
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
                    let apply = Lam(self.infer(f)?, Var(0).expr().app(lift(a, 1)?)).expr();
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
        let proof = cong(self.infer(x)?, self.infer(e)?, context, x.clone(), y, path)?;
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
