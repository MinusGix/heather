//! Rewriting and congruence modulo `∥P∥` (`Type::Squash`).
//!
//! When an equation `h : a = b` is rewritten across a goal or hypothesis that
//! contains an application `f(…, a, …, p)` whose squashed argument `p : ∥P(a)∥`
//! depends on `a`, plain syntactic abstraction leaves `p` ill-typed at
//! `∥P(y)∥`. Because `Type::Squash` is definitionally proof-irrelevant in the
//! kernel (`TyView::Squash => Ok(())`), transporting `p` along the `J` equality
//! binder `q : a = y` produces a well-typed motive `M(y, q)` that reduces to
//! the original term at `q = refl` and converts to any other `p' : ∥P(b)∥` at
//! `q = h`.
//!
//! Everything here constructs ordinary kernel `Term::J` proofs and verifies
//! them with `typing::check_type` / `typing::check_term` before returning: zero
//! axioms, zero kernel changes, and zero cost when plain abstraction succeeds.

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::term::{LocalCtx, LocalSubst, LocalVar, Term, Type};
use heather_kernel::typing;
use heather_syntax::{Expr, Span};

use crate::{Cx, Elaborator};

use super::Rewrites;

/// Classification of each argument in an application spine for congruence
/// closure modulo `Type::Squash` (`blackboard.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SpineArgKind {
    /// Non-dependent, non-squash argument.
    Plain,
    /// Dependent argument whose only dependents in this spine are later `Squash` arguments.
    SquashDep,
    /// Non-dependent `Type::Squash` argument (proof-irrelevant once earlier args agree).
    Squash,
    /// Strictly dependent argument (type arg, or depended on by return type / non-squash arg).
    Rigid,
}

/// The motive `rewrite_motive` synthesized for rewriting `lhs` to `rhs`.
#[derive(Clone)]
pub(super) enum RewriteMotive {
    /// Ordinary motive scoped in `Γ, y : carrier` (independent of `q : lhs = y`).
    Plain(Type),
    /// Squash-transported motive scoped in `Γ, y : carrier, q : Id(carrier; lhs; y)`.
    Dependent(Type),
}

impl RewriteMotive {
    /// The goal or hypothesis type after rewriting `lhs` to `rhs` along `proof`.
    pub(super) fn next(&self, cx: &Cx, rhs: &Rc<Term>, proof: &Rc<Term>) -> Type {
        match self {
            RewriteMotive::Plain(m) => {
                m.apply_local(&LocalSubst::id(&cx.gamma).extended(Rc::clone(rhs)))
            }
            RewriteMotive::Dependent(m) => m.apply_local(
                &LocalSubst::id(&cx.gamma)
                    .extended(Rc::clone(rhs))
                    .extended(Rc::clone(proof)),
            ),
        }
    }

    /// Forward transport along `proof : lhs = rhs`: given `term : M[lhs, refl]`,
    /// returns a term of type `M[rhs, proof]`.
    pub(super) fn transport_forward(
        &self,
        level: Level,
        lvl: Level,
        ty: Rc<Type>,
        lhs: Rc<Term>,
        rhs: Rc<Term>,
        proof: Term,
        term: Term,
    ) -> Term {
        let motive = match self {
            RewriteMotive::Plain(m) => Rc::new(m.shift_local(1)),
            RewriteMotive::Dependent(m) => Rc::new(m.clone()),
        };
        Term::J {
            ty_level: level,
            motive_level: lvl,
            ty,
            lhs,
            motive,
            case: Rc::new(term),
            rhs,
            proof: Rc::new(proof),
        }
    }

    /// Backward transport along `proof : lhs = rhs`: given `case : M[rhs, proof]`,
    /// returns a term of type `goal` (`≡ M[lhs, refl]`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn transport_backward(
        &self,
        level: Level,
        lvl: Level,
        ty: Rc<Type>,
        lhs: Rc<Term>,
        rhs: Rc<Term>,
        proof: Term,
        goal: &Type,
        case: Term,
    ) -> Term {
        match self {
            RewriteMotive::Plain(m) => {
                // `J(sym h; y q. M; e) : M[a/y]`, unchanged from the non-dependent path.
                let symmetric = Term::J {
                    ty_level: level.clone(),
                    motive_level: level.clone(),
                    ty: Rc::clone(&ty),
                    lhs: Rc::clone(&lhs),
                    motive: Rc::new(Type::Id {
                        level: level.clone(),
                        ty: Rc::new(ty.shift_local(2)),
                        lhs: Rc::new(Term::Var(LocalVar(1))),
                        rhs: Rc::new(lhs.shift_local(2)),
                    }),
                    case: Rc::new(Term::Refl {
                        level: level.clone(),
                        ty: Rc::clone(&ty),
                        tm: Rc::clone(&lhs),
                    }),
                    rhs: Rc::clone(&rhs),
                    proof: Rc::new(proof),
                };
                Term::J {
                    ty_level: level,
                    motive_level: lvl,
                    ty,
                    lhs: rhs,
                    motive: Rc::new(m.shift_local(1)),
                    case: Rc::new(case),
                    rhs: lhs,
                    proof: Rc::new(symmetric),
                }
            }
            RewriteMotive::Dependent(m) => {
                // Direct `J` on `proof : lhs = rhs` with arrow motive
                // `λ y q => M(y, q) → goal`: at `refl`, `M(lhs, refl) ≡ goal` by
                // `J`-β so the case is `λ x : goal => x`; at `proof`, applying
                // to `case : M(rhs, proof)` yields `goal` with no `sym` and no
                // double transport.
                let goal_rc = Rc::new(goal.clone());
                let arrow_motive = Type::Pi {
                    dom_level: lvl.clone(),
                    cod_level: lvl.clone(),
                    dom: Rc::new(m.clone()),
                    cod: Rc::new(goal.shift_local(3)),
                };
                let id_fn = Term::Lam {
                    dom_level: lvl.clone(),
                    cod_level: lvl.clone(),
                    dom: Rc::clone(&goal_rc),
                    body: Rc::new(Term::Var(LocalVar(0))),
                };
                let transport_fn = Term::J {
                    ty_level: level,
                    motive_level: lvl.clone(),
                    ty,
                    lhs,
                    motive: Rc::new(arrow_motive),
                    case: Rc::new(id_fn),
                    rhs,
                    proof: Rc::new(proof),
                };
                Term::AppAt {
                    fun: Rc::new(transport_fn),
                    arg: Rc::new(case),
                }
            }
        }
    }
}

/// Does `ty` mention local variable `target` (at depth 0 relative to `ty`)?
fn mentions_local_var_ty(ty: &Type, target: u32) -> bool {
    // Check via `abstract_local`? No: `LocalVar(target)` is a tiny structural
    // check via `strengthen`? Even simpler: shift/subst isn't needed; check
    // whether replacing `Var(target)` changes `ty` is exact, or walk directly.
    // `Type::mentions_local` checks whether a term occurs free in `ty`!
    ty.mentions_local(&Term::Var(LocalVar(target)))
}

/// Build the `J`-motive for transporting a squashed argument of type `f_dom`
/// (scoped in `gamma = Γ, y, q, Δ_d`, where `y = LocalVar(d + 1)` and
/// `q = LocalVar(d)`) along `q : lhs = y`.
///
/// Returns a type scoped in `gamma, z : carrier[↑(d+2)], q' : lhs = z`
/// obtained by replacing `y` with `z = LocalVar(1)` and shifting everything
/// else by 2. Returns `None` if `f_dom` mentions `q = LocalVar(d)`.
fn squash_transport_motive(gamma: &LocalCtx, base_len: usize, depth: u32, f_dom: &Type) -> Option<Type> {
    if mentions_local_var_ty(f_dom, depth) {
        return None;
    }
    let mut subst = LocalSubst::id(gamma).shift_local(2);
    // In `LocalSubst::id(gamma)`, `terms` are ordered outermost-first:
    // position `base_len` corresponds to `y = LocalVar(depth + 1)`
    // (since `gamma.len() == base_len + 2 + depth`).
    debug_assert_eq!(gamma.len(), base_len + 2 + depth as usize);
    subst.terms[base_len] = Rc::new(Term::Var(LocalVar(1)));
    Some(f_dom.apply_local(&subst))
}

/// Parallel walker that lifts a syntactically abstracted motive (or two sides of
/// an equation for `cong`) into `Γ, y : carrier, q : Id(carrier; lhs; y)`,
/// transporting squashed arguments along `q`.
struct SquashRepairer<'a> {
    elab: &'a Elaborator,
    psi: heather_kernel::term::GlobalCtx,
    base_len: usize,
    carrier: Rc<Type>,
    carrier_level: Level,
    lhs: Rc<Term>,
    rhs: Option<Rc<Term>>,
    gamma: LocalCtx,
    repaired_any: bool,
    replaced_any: bool,
}

impl<'a> SquashRepairer<'a> {
    fn new(
        elab: &'a Elaborator,
        cx: &Cx,
        carrier: Rc<Type>,
        carrier_level: Level,
        lhs: Rc<Term>,
        rhs: Option<Rc<Term>>,
    ) -> Self {
        let gamma = cx.gamma.extended(Rc::clone(&carrier), carrier_level.clone());
        let eq_ty = Type::Id {
            level: carrier_level.clone(),
            ty: Rc::new(carrier.shift_local(1)),
            lhs: Rc::new(lhs.shift_local(1)),
            rhs: Rc::new(Term::Var(LocalVar(0))),
        };
        let gamma = gamma.extended(Rc::new(eq_ty), carrier_level.clone());
        Self {
            elab,
            psi: elab.goal_psi(),
            base_len: cx.gamma.len(),
            carrier,
            carrier_level,
            lhs,
            rhs,
            gamma,
            repaired_any: false,
            replaced_any: false,
        }
    }

    fn whnf_ty(&self, ty: &Type) -> Option<Type> {
        self.elab
            .goal_oracle()
            .bounded(256)
            .whnf_type(&self.gamma, ty)
            .ok()
    }

    fn infer_pi(&self, fun: &Term) -> Option<(Level, Level, Rc<Type>, Rc<Type>)> {
        let (fty, _) = typing::infer_term(
            &self.psi,
            0,
            Layer::Prog,
            &self.gamma,
            fun,
            self.elab.policy.fuel,
        )
        .ok()?;
        let pi = self.whnf_ty(&fty)?;
        match pi {
            Type::Pi {
                dom_level,
                cod_level,
                dom,
                cod,
            } => Some((dom_level, cod_level, dom, cod)),
            _ => None,
        }
    }

    fn is_squash_ty(&self, ty: &Type) -> bool {
        matches!(ty, Type::Squash { .. })
            || matches!(self.whnf_ty(ty), Some(Type::Squash { .. }))
    }

    /// Build `J(q; z, _. f_dom[z/y]; orig_arg[↑2_d]) : f_dom`.
    fn transport_squash_arg(
        &mut self,
        orig_arg: &Term,
        f_dom: &Type,
        f_dom_level: &Level,
        depth: u32,
    ) -> Option<Term> {
        let dom_motive = squash_transport_motive(&self.gamma, self.base_len, depth, f_dom)?;
        let shift = depth + 2;
        self.repaired_any = true;
        Some(Term::J {
            ty_level: self.carrier_level.clone(),
            motive_level: f_dom_level.clone(),
            ty: Rc::new(self.carrier.shift_local(shift)),
            lhs: Rc::new(self.lhs.shift_local(shift)),
            motive: Rc::new(dom_motive),
            case: Rc::new(orig_arg.shift_local_above(2, depth)),
            rhs: Rc::new(Term::Var(LocalVar(depth + 1))),
            proof: Rc::new(Term::Var(LocalVar(depth))),
        })
    }

    // -----------------------------------------------------------------------
    // Mode 1: Repairing an abstracted rewrite motive `(orig_ty, abs_ty)`.

    fn repair_ty(&mut self, orig: &Type, abs: &Type, depth: u32) -> Type {
        if *abs == orig.shift_local_above(1, depth) {
            return orig.shift_local_above(2, depth);
        }
        match (orig, abs) {
            (
                Type::Id {
                    level,
                    ty: o_ty,
                    lhs: o_l,
                    rhs: o_r,
                },
                Type::Id {
                    ty: a_ty,
                    lhs: a_l,
                    rhs: a_r,
                    ..
                },
            ) => {
                let ty = Rc::new(self.repair_ty(o_ty, a_ty, depth));
                let lhs = Rc::new(self.repair_tm(o_l, a_l, Some(&ty), depth));
                let rhs = Rc::new(self.repair_tm(o_r, a_r, Some(&ty), depth));
                Type::Id {
                    level: level.clone(),
                    ty,
                    lhs,
                    rhs,
                }
            }
            (
                Type::El { level, tm: o_tm },
                Type::El { tm: a_tm, .. },
            ) => Type::El {
                level: level.clone(),
                tm: Rc::new(self.repair_tm(o_tm, a_tm, None, depth)),
            },
            (
                Type::Pi {
                    dom_level,
                    cod_level,
                    dom: o_dom,
                    cod: o_cod,
                },
                Type::Pi {
                    dom: a_dom,
                    cod: a_cod,
                    ..
                },
            ) => {
                let dom = Rc::new(self.repair_ty(o_dom, a_dom, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&dom), dom_level.clone());
                let cod = Rc::new(self.repair_ty(o_cod, a_cod, depth + 1));
                self.gamma = saved;
                Type::Pi {
                    dom_level: dom_level.clone(),
                    cod_level: cod_level.clone(),
                    dom,
                    cod,
                }
            }
            (
                Type::Sigma {
                    fst_level,
                    snd_level,
                    fst: o_fst,
                    snd: o_snd,
                },
                Type::Sigma {
                    fst: a_fst,
                    snd: a_snd,
                    ..
                },
            ) => {
                let fst = Rc::new(self.repair_ty(o_fst, a_fst, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&fst), fst_level.clone());
                let snd = Rc::new(self.repair_ty(o_snd, a_snd, depth + 1));
                self.gamma = saved;
                Type::Sigma {
                    fst_level: fst_level.clone(),
                    snd_level: snd_level.clone(),
                    fst,
                    snd,
                }
            }
            (
                Type::Sum {
                    lhs_level,
                    rhs_level,
                    lhs: o_l,
                    rhs: o_r,
                },
                Type::Sum {
                    lhs: a_l,
                    rhs: a_r,
                    ..
                },
            ) => Type::Sum {
                lhs_level: lhs_level.clone(),
                rhs_level: rhs_level.clone(),
                lhs: Rc::new(self.repair_ty(o_l, a_l, depth)),
                rhs: Rc::new(self.repair_ty(o_r, a_r, depth)),
            },
            (
                Type::Squash { level, ty: o_ty },
                Type::Squash { ty: a_ty, .. },
            ) => Type::Squash {
                level: level.clone(),
                ty: Rc::new(self.repair_ty(o_ty, a_ty, depth)),
            },
            _ => abs.shift_local_above(1, depth),
        }
    }

    fn repair_tm(
        &mut self,
        orig: &Term,
        abs: &Term,
        expected: Option<&Type>,
        depth: u32,
    ) -> Term {
        if *abs == orig.shift_local_above(1, depth) {
            return orig.shift_local_above(2, depth);
        }
        // Abstracted occurrence of `lhs`: `abs` is `Var(depth)` (`y` in `Γ, y, Δ_d`).
        if *abs == Term::Var(LocalVar(depth)) && *orig != Term::Var(LocalVar(depth)) {
            return Term::Var(LocalVar(depth + 1));
        }
        match (orig, abs) {
            (
                Term::App {
                    fun: o_fun,
                    arg: o_arg,
                    dom_level,
                    cod_level,
                    dom: o_dom,
                    cod: o_cod,
                },
                Term::App {
                    fun: a_fun,
                    arg: a_arg,
                    dom: a_dom,
                    cod: a_cod,
                    ..
                },
            ) => {
                let fun_rep = Rc::new(self.repair_tm(o_fun, a_fun, None, depth));
                if let Some((f_dl, f_cl, f_dom, f_cod)) = self.infer_pi(&fun_rep) {
                    if self.is_squash_ty(&f_dom) && mentions_local_var_ty(&f_dom, depth + 1) {
                        if let Some(transported) =
                            self.transport_squash_arg(o_arg, &f_dom, &f_dl, depth)
                        {
                            return Term::App {
                                fun: fun_rep,
                                dom_level: f_dl,
                                cod_level: f_cl,
                                dom: f_dom,
                                cod: f_cod,
                                arg: Rc::new(transported),
                            };
                        }
                    }
                    let arg_rep = Rc::new(self.repair_tm(o_arg, a_arg, Some(&f_dom), depth));
                    if *f_dom != a_dom.shift_local_above(1, depth)
                        || *f_cod != a_cod.shift_local_above(1, depth + 1)
                    {
                        self.repaired_any = true;
                    }
                    return Term::App {
                        fun: fun_rep,
                        dom_level: f_dl,
                        cod_level: f_cl,
                        dom: f_dom,
                        cod: f_cod,
                        arg: arg_rep,
                    };
                }
                let dom_rep = Rc::new(self.repair_ty(o_dom, a_dom, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&dom_rep), dom_level.clone());
                let cod_rep = Rc::new(self.repair_ty(o_cod, a_cod, depth + 1));
                self.gamma = saved;
                let arg_rep = Rc::new(self.repair_tm(o_arg, a_arg, Some(&dom_rep), depth));
                Term::App {
                    fun: fun_rep,
                    dom_level: dom_level.clone(),
                    cod_level: cod_level.clone(),
                    dom: dom_rep,
                    cod: cod_rep,
                    arg: arg_rep,
                }
            }
            (
                Term::AppAt {
                    fun: o_fun,
                    arg: o_arg,
                },
                Term::AppAt {
                    fun: a_fun,
                    arg: a_arg,
                },
            ) => {
                let fun_rep = Rc::new(self.repair_tm(o_fun, a_fun, None, depth));
                if let Some((f_dl, _, f_dom, _)) = self.infer_pi(&fun_rep) {
                    if self.is_squash_ty(&f_dom) && mentions_local_var_ty(&f_dom, depth + 1) {
                        if let Some(transported) =
                            self.transport_squash_arg(o_arg, &f_dom, &f_dl, depth)
                        {
                            return Term::AppAt {
                                fun: fun_rep,
                                arg: Rc::new(transported),
                            };
                        }
                    }
                    let arg_rep = Rc::new(self.repair_tm(o_arg, a_arg, Some(&f_dom), depth));
                    return Term::AppAt {
                        fun: fun_rep,
                        arg: arg_rep,
                    };
                }
                let arg_rep = Rc::new(self.repair_tm(o_arg, a_arg, None, depth));
                Term::AppAt {
                    fun: fun_rep,
                    arg: arg_rep,
                }
            }
            (
                Term::Pair {
                    fst_level,
                    snd_level,
                    fst_ty: o_ft,
                    snd_ty: o_st,
                    fst: o_f,
                    snd: o_s,
                },
                Term::Pair {
                    fst_ty: a_ft,
                    snd_ty: a_st,
                    fst: a_f,
                    snd: a_s,
                    ..
                },
            ) => {
                let fst_ty = Rc::new(self.repair_ty(o_ft, a_ft, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&fst_ty), fst_level.clone());
                let snd_ty = Rc::new(self.repair_ty(o_st, a_st, depth + 1));
                self.gamma = saved;
                let fst = Rc::new(self.repair_tm(o_f, a_f, Some(&fst_ty), depth));
                let snd_exp =
                    snd_ty.apply_local(&LocalSubst::id(&self.gamma).extended(Rc::clone(&fst)));
                let snd = if self.is_squash_ty(&snd_exp)
                    && mentions_local_var_ty(&snd_exp, depth + 1)
                {
                    if let Some(t) = self.transport_squash_arg(o_s, &snd_exp, snd_level, depth) {
                        Rc::new(t)
                    } else {
                        Rc::new(self.repair_tm(o_s, a_s, Some(&snd_exp), depth))
                    }
                } else {
                    Rc::new(self.repair_tm(o_s, a_s, Some(&snd_exp), depth))
                };
                Term::Pair {
                    fst_level: fst_level.clone(),
                    snd_level: snd_level.clone(),
                    fst_ty,
                    snd_ty,
                    fst,
                    snd,
                }
            }
            (
                Term::PairAt {
                    ty: o_ty,
                    fst: o_f,
                    snd: o_s,
                },
                Term::PairAt {
                    ty: a_ty,
                    fst: a_f,
                    snd: a_s,
                },
            ) => {
                let rep_ty = match (o_ty, a_ty) {
                    (Some(ot), Some(at)) => Some(Rc::new(self.repair_ty(ot, at, depth))),
                    _ => None,
                };
                let sigma = rep_ty
                    .as_deref()
                    .or(expected)
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sigma {
                            snd_level,
                            fst,
                            snd,
                            ..
                        } => Some((snd_level, fst, snd)),
                        _ => None,
                    });
                let fst = Rc::new(self.repair_tm(
                    o_f,
                    a_f,
                    sigma.as_ref().map(|(_, f, _)| &**f),
                    depth,
                ));
                let snd = if let Some((snd_level, _, snd_ty)) = sigma {
                    let snd_exp =
                        snd_ty.apply_local(&LocalSubst::id(&self.gamma).extended(Rc::clone(&fst)));
                    if self.is_squash_ty(&snd_exp)
                        && mentions_local_var_ty(&snd_exp, depth + 1)
                    {
                        if let Some(t) =
                            self.transport_squash_arg(o_s, &snd_exp, &snd_level, depth)
                        {
                            Rc::new(t)
                        } else {
                            Rc::new(self.repair_tm(o_s, a_s, Some(&snd_exp), depth))
                        }
                    } else {
                        Rc::new(self.repair_tm(o_s, a_s, Some(&snd_exp), depth))
                    }
                } else {
                    Rc::new(self.repair_tm(o_s, a_s, None, depth))
                };
                Term::PairAt {
                    ty: rep_ty,
                    fst,
                    snd,
                }
            }
            (Term::FstAt { pair: o_p }, Term::FstAt { pair: a_p }) => Term::FstAt {
                pair: Rc::new(self.repair_tm(o_p, a_p, None, depth)),
            },
            (Term::SndAt { pair: o_p }, Term::SndAt { pair: a_p }) => Term::SndAt {
                pair: Rc::new(self.repair_tm(o_p, a_p, None, depth)),
            },
            (Term::Succ(o_n), Term::Succ(a_n)) => {
                Term::Succ(Rc::new(self.repair_tm(o_n, a_n, Some(&Type::Nat), depth)))
            }
            (
                Term::Lam {
                    dom_level,
                    cod_level,
                    dom: o_dom,
                    body: o_body,
                },
                Term::Lam {
                    dom: a_dom,
                    body: a_body,
                    ..
                },
            ) => {
                let dom = Rc::new(self.repair_ty(o_dom, a_dom, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&dom), dom_level.clone());
                let body = Rc::new(self.repair_tm(o_body, a_body, None, depth + 1));
                self.gamma = saved;
                Term::Lam {
                    dom_level: dom_level.clone(),
                    cod_level: cod_level.clone(),
                    dom,
                    body,
                }
            }
            (
                Term::InlAt {
                    ty: o_ty,
                    val: o_v,
                },
                Term::InlAt {
                    ty: a_ty,
                    val: a_v,
                },
            ) => {
                let rep_ty = match (o_ty, a_ty) {
                    (Some(ot), Some(at)) => Some(Rc::new(self.repair_ty(ot, at, depth))),
                    _ => None,
                };
                let inner = rep_ty
                    .as_deref()
                    .or(expected)
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sum { lhs, .. } => Some(lhs),
                        _ => None,
                    });
                Term::InlAt {
                    ty: rep_ty,
                    val: Rc::new(self.repair_tm(o_v, a_v, inner.as_deref(), depth)),
                }
            }
            (
                Term::InrAt {
                    ty: o_ty,
                    val: o_v,
                },
                Term::InrAt {
                    ty: a_ty,
                    val: a_v,
                },
            ) => {
                let rep_ty = match (o_ty, a_ty) {
                    (Some(ot), Some(at)) => Some(Rc::new(self.repair_ty(ot, at, depth))),
                    _ => None,
                };
                let inner = rep_ty
                    .as_deref()
                    .or(expected)
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sum { rhs, .. } => Some(rhs),
                        _ => None,
                    });
                Term::InrAt {
                    ty: rep_ty,
                    val: Rc::new(self.repair_tm(o_v, a_v, inner.as_deref(), depth)),
                }
            }
            (
                Term::Supf {
                    level,
                    shape: o_st,
                    arity: o_ar,
                    label: o_l,
                    children: o_c,
                },
                Term::Supf {
                    shape: a_st,
                    arity: a_ar,
                    label: a_l,
                    children: a_c,
                    ..
                },
            ) => {
                let shape = Rc::new(self.repair_ty(o_st, a_st, depth));
                let saved = self.gamma.clone();
                self.gamma = saved.extended(Rc::clone(&shape), level.clone());
                let arity = Rc::new(self.repair_tm(o_ar, a_ar, Some(&Type::Nat), depth + 1));
                self.gamma = saved;
                let label = Rc::new(self.repair_tm(o_l, a_l, Some(&shape), depth));
                let children = Rc::new(self.repair_tm(o_c, a_c, None, depth));
                Term::Supf {
                    level: level.clone(),
                    shape,
                    arity,
                    label,
                    children,
                }
            }
            _ => abs.shift_local_above(1, depth),
        }
    }

    // -----------------------------------------------------------------------
    // Mode 2: Parallel walk of `(x, y)` for `cong(p)` modulo `∥P∥`.

    fn cong_tm(
        &mut self,
        x: &Term,
        y: &Term,
        expected: Option<(&Type, &Level)>,
        depth: u32,
    ) -> Option<Term> {
        if x == y {
            return Some(x.shift_local_above(2, depth));
        }
        let rhs = self.rhs.as_ref()?;
        let lhs_d = self.lhs.shift_local(depth);
        let rhs_d = rhs.shift_local(depth);
        if *x == lhs_d && *y == rhs_d {
            self.replaced_any = true;
            return Some(Term::Var(LocalVar(depth + 1)));
        }
        // Conversion fallback at depth 0 (mirrors `lgg_body_up_to_conversion`):
        // either `(x, y)` convert to `(lhs, rhs)`, or `x` and `y` are already
        // convertible to each other (e.g. `pop_front(r).buf ≡ r.buf`).
        if depth == 0 {
            let oracle = self.elab.goal_oracle();
            let base_ctx = self.gamma.prefix(self.base_len);
            if oracle
                .convert_term(
                    &base_ctx,
                    Layer::Prog,
                    x,
                    &self.lhs,
                    &self.carrier,
                    &self.carrier_level,
                )
                .is_ok()
                && oracle
                    .convert_term(
                        &base_ctx,
                        Layer::Prog,
                        y,
                        rhs,
                        &self.carrier,
                        &self.carrier_level,
                    )
                    .is_ok()
            {
                self.replaced_any = true;
                return Some(Term::Var(LocalVar(depth + 1)));
            }
            let conv_same = match expected {
                Some((ty, lvl)) => oracle
                    .convert_term(&base_ctx, Layer::Prog, x, y, ty, lvl)
                    .is_ok(),
                None => typing::infer_term(
                    &self.psi,
                    0,
                    Layer::Prog,
                    &base_ctx,
                    x,
                    self.elab.policy.fuel,
                )
                .is_ok_and(|(ty, lvl)| {
                    oracle
                        .convert_term(&base_ctx, Layer::Prog, x, y, &ty, &lvl)
                        .is_ok()
                }),
            };
            if conv_same {
                return Some(x.shift_local_above(2, depth));
            }
        }
        fn as_app(t: &Term) -> Option<(&Rc<Term>, &Rc<Term>)> {
            match t {
                Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => Some((fun, arg)),
                _ => None,
            }
        }
        if let (Some((x_fun, x_arg)), Some((y_fun, y_arg))) = (as_app(x), as_app(y)) {
            let fun_rep = Rc::new(self.cong_tm(x_fun, y_fun, None, depth)?);
            let (f_dl, _, f_dom, _) = self.infer_pi(&fun_rep)?;
            let arg_rep = if self.is_squash_ty(&f_dom) {
                if mentions_local_var_ty(&f_dom, depth + 1) {
                    Rc::new(self.transport_squash_arg(x_arg, &f_dom, &f_dl, depth)?)
                } else {
                    self.repaired_any = true;
                    Rc::new(x_arg.shift_local_above(2, depth))
                }
            } else {
                let dom_base = (depth == 0).then(|| f_dom.unshift_local(2)).flatten();
                Rc::new(self.cong_tm(
                    x_arg,
                    y_arg,
                    dom_base.as_ref().map(|t| (t, &f_dl)),
                    depth,
                )?)
            };
            return Some(Term::AppAt {
                fun: fun_rep,
                arg: arg_rep,
            });
        }
        match (x, y) {
            (
                Term::PairAt {
                    ty: x_ty,
                    fst: x_f,
                    snd: x_s,
                },
                Term::PairAt {
                    ty: y_ty,
                    fst: y_f,
                    snd: y_s,
                },
            ) if x_ty == y_ty => {
                let rep_ty = x_ty.as_ref().map(|t| Rc::new(t.shift_local_above(2, depth)));
                let sigma = rep_ty
                    .as_deref()
                    .or_else(|| expected.map(|(t, _)| t))
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sigma {
                            fst_level,
                            snd_level,
                            fst,
                            snd,
                        } => Some((fst_level, snd_level, fst, snd)),
                        _ => None,
                    });
                let fst_base = (depth == 0)
                    .then(|| sigma.as_ref().and_then(|(_, _, f, _)| f.unshift_local(2)))
                    .flatten();
                let fst = Rc::new(self.cong_tm(
                    x_f,
                    y_f,
                    fst_base
                        .as_ref()
                        .zip(sigma.as_ref().map(|(fl, ..)| fl)),
                    depth,
                )?);
                let snd = if let Some((_, snd_level, _, snd_ty)) = sigma {
                    let snd_exp =
                        snd_ty.apply_local(&LocalSubst::id(&self.gamma).extended(Rc::clone(&fst)));
                    if self.is_squash_ty(&snd_exp) {
                        if mentions_local_var_ty(&snd_exp, depth + 1) {
                            Rc::new(self.transport_squash_arg(x_s, &snd_exp, &snd_level, depth)?)
                        } else {
                            self.repaired_any = true;
                            Rc::new(x_s.shift_local_above(2, depth))
                        }
                    } else {
                        let snd_base = (depth == 0).then(|| snd_exp.unshift_local(2)).flatten();
                        Rc::new(self.cong_tm(
                            x_s,
                            y_s,
                            snd_base.as_ref().map(|t| (t, &snd_level)),
                            depth,
                        )?)
                    }
                } else {
                    Rc::new(self.cong_tm(x_s, y_s, None, depth)?)
                };
                Some(Term::PairAt {
                    ty: rep_ty,
                    fst,
                    snd,
                })
            }
            (Term::FstAt { pair: x_p }, Term::FstAt { pair: y_p }) => Some(Term::FstAt {
                pair: Rc::new(self.cong_tm(x_p, y_p, None, depth)?),
            }),
            (Term::SndAt { pair: x_p }, Term::SndAt { pair: y_p }) => Some(Term::SndAt {
                pair: Rc::new(self.cong_tm(x_p, y_p, None, depth)?),
            }),
            (Term::Succ(x_n), Term::Succ(y_n)) => Some(Term::Succ(Rc::new(self.cong_tm(
                x_n,
                y_n,
                Some((&Type::Nat, &Level::Zero)),
                depth,
            )?))),
            (
                Term::InlAt {
                    ty: x_ty,
                    val: x_v,
                },
                Term::InlAt {
                    ty: y_ty,
                    val: y_v,
                },
            ) if x_ty == y_ty => {
                let rep_ty = x_ty.as_ref().map(|t| Rc::new(t.shift_local_above(2, depth)));
                let inner = rep_ty
                    .as_deref()
                    .or_else(|| expected.map(|(t, _)| t))
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sum { lhs_level, lhs, .. } => Some((lhs_level, lhs)),
                        _ => None,
                    });
                let inner_base = (depth == 0)
                    .then(|| inner.as_ref().and_then(|(_, t)| t.unshift_local(2)))
                    .flatten();
                Some(Term::InlAt {
                    ty: rep_ty,
                    val: Rc::new(self.cong_tm(
                        x_v,
                        y_v,
                        inner_base.as_ref().zip(inner.as_ref().map(|(l, _)| l)),
                        depth,
                    )?),
                })
            }
            (
                Term::InrAt {
                    ty: x_ty,
                    val: x_v,
                },
                Term::InrAt {
                    ty: y_ty,
                    val: y_v,
                },
            ) if x_ty == y_ty => {
                let rep_ty = x_ty.as_ref().map(|t| Rc::new(t.shift_local_above(2, depth)));
                let inner = rep_ty
                    .as_deref()
                    .or_else(|| expected.map(|(t, _)| t))
                    .and_then(|t| self.whnf_ty(t))
                    .and_then(|w| match w {
                        Type::Sum { rhs_level, rhs, .. } => Some((rhs_level, rhs)),
                        _ => None,
                    });
                let inner_base = (depth == 0)
                    .then(|| inner.as_ref().and_then(|(_, t)| t.unshift_local(2)))
                    .flatten();
                Some(Term::InrAt {
                    ty: rep_ty,
                    val: Rc::new(self.cong_tm(
                        x_v,
                        y_v,
                        inner_base.as_ref().zip(inner.as_ref().map(|(l, _)| l)),
                        depth,
                    )?),
                })
            }
            _ => None,
        }
    }
}

impl Rewrites<'_> {
    /// Attempt to repair an ill-typed abstracted rewrite motive by transporting
    /// `Type::Squash` arguments that depend on the abstracted variable `y` along
    /// `q : lhs = y`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn repair_squashed_motive(
        &self,
        cx: &Cx,
        orig_goal: &Type,
        abs_motive: &Type,
        carrier: &Rc<Type>,
        carrier_level: &Level,
        lhs: &Rc<Term>,
        lvl: &Level,
    ) -> Option<Type> {
        let mut repairer = SquashRepairer::new(
            self.0,
            cx,
            Rc::clone(carrier),
            carrier_level.clone(),
            Rc::clone(lhs),
            None,
        );
        let repaired = repairer.repair_ty(orig_goal, abs_motive, 0);
        if !repairer.repaired_any {
            return None;
        }
        typing::check_type(
            &repairer.psi,
            0,
            Layer::Prog,
            &repairer.gamma,
            &repaired,
            lvl,
            self.policy.fuel,
        )
        .ok()?;
        Some(repaired)
    }

    /// Build a kernel-checked proof of `x = y` from `proof : s = t` when `x` and
    /// `y` agree everywhere except at `(s, t)` positions and `Type::Squash`
    /// proof arguments (which may depend on `(s, t)`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn cong_modulo_squash_terms(
        &self,
        cx: &Cx,
        x: &Rc<Term>,
        y: &Rc<Term>,
        eq_ty: &Rc<Type>,
        eq_lvl: &Level,
        s: &Rc<Term>,
        t: &Rc<Term>,
        p_ty: &Rc<Type>,
        p_lvl: &Level,
        proof: &Term,
        expected: &Type,
        lvl: &Level,
    ) -> Option<Term> {
        let try_pair = |lhs_tm: &Rc<Term>, rhs_tm: &Rc<Term>| -> Option<Term> {
            let mut repairer = SquashRepairer::new(
                self.0,
                cx,
                Rc::clone(p_ty),
                p_lvl.clone(),
                Rc::clone(s),
                Some(Rc::clone(t)),
            );
            let x_rep = repairer.cong_tm(lhs_tm, rhs_tm, Some((eq_ty, eq_lvl)), 0)?;
            if !repairer.repaired_any {
                return None;
            }
            let motive = Type::Id {
                level: eq_lvl.clone(),
                ty: Rc::new(eq_ty.shift_local(2)),
                lhs: Rc::new(lhs_tm.shift_local(2)),
                rhs: Rc::new(x_rep),
            };
            let j_term = Term::J {
                ty_level: p_lvl.clone(),
                motive_level: eq_lvl.clone(),
                ty: Rc::clone(p_ty),
                lhs: Rc::clone(s),
                motive: Rc::new(motive),
                case: Rc::new(Term::Refl {
                    level: eq_lvl.clone(),
                    ty: Rc::clone(eq_ty),
                    tm: Rc::clone(lhs_tm),
                }),
                rhs: Rc::clone(t),
                proof: Rc::new(proof.clone()),
            };
            typing::check_term(
                &repairer.psi,
                0,
                Layer::Prog,
                &cx.gamma,
                &j_term,
                expected,
                lvl,
                self.policy.fuel,
            )
            .ok()?;
            Some(j_term)
        };
        if let Some(pf) = try_pair(x, y) {
            return Some(pf);
        }
        // Try step-by-step head unfoldings of `x` and `y` (e.g. `r.pop_front().at(i, h1)` ->
        // `List::at_squashed(r.buf, idx1, p1)`), stopping before full whnf breaks `List::at_squashed`.
        let oracle = self.goal_oracle();
        let x_steps: Vec<Rc<Term>> = std::iter::once(Rc::clone(x))
            .chain(
                oracle
                    .unfold(&cx.gamma, x, crate::oracle::Unfold::Proposition)
                    .take(12)
                    .map(Rc::new),
            )
            .collect();
        let y_steps: Vec<Rc<Term>> = std::iter::once(Rc::clone(y))
            .chain(
                oracle
                    .unfold(&cx.gamma, y, crate::oracle::Unfold::Proposition)
                    .take(12)
                    .map(Rc::new),
            )
            .collect();
        // Try matching step depths first (`RingBuffer::at` unfolds symmetrically on both sides).
        let common = x_steps.len().min(y_steps.len());
        for k in 1..common {
            if let Some(pf) = try_pair(&x_steps[k], &y_steps[k]) {
                return Some(pf);
            }
        }
        for (xi, xs) in x_steps.iter().take(6).enumerate() {
            for (yi, ys) in y_steps.iter().take(6).enumerate() {
                if xi == yi {
                    continue;
                }
                if let Some(pf) = try_pair(xs, ys) {
                    return Some(pf);
                }
            }
        }
        // Finally try full WHNF of both endpoints.
        let rx = self.whnf_tm(cx, x, Span { start: 0, end: 0 }).ok()?;
        let ry = self.whnf_tm(cx, y, Span { start: 0, end: 0 }).ok()?;
        if *rx != **x || *ry != **y {
            return try_pair(&rx, &ry);
        }
        None
    }

    /// Fallback for `cong(p)` in checking position when normal non-dependent LGG
    /// fails because a `Type::Squash` argument depends on the rewritten term.
    pub(crate) fn elab_cong_modulo_squash(
        &self,
        cx: &Cx,
        proof_expr: &Expr,
        expected: &Type,
        lvl: &Level,
        span: Span,
    ) -> Option<Term> {
        let Type::Id {
            level: eq_lvl,
            ty: eq_ty,
            lhs: x,
            rhs: y,
        } = self.whnf(cx, expected, span).ok()?
        else {
            return None;
        };
        self.probe_unless(|| {
            let Some((proof, proof_ty, _)) = self.elab_infer(cx, proof_expr).ok() else {
                return (None, false);
            };
            let Ok(Type::Id {
                level: p_lvl,
                ty: p_ty,
                lhs: s,
                rhs: t,
            }) = self.whnf(cx, &proof_ty, proof_expr.span)
            else {
                return (None, false);
            };
            let out = self.cong_modulo_squash_terms(
                cx, &x, &y, &eq_ty, &eq_lvl, &s, &t, &p_ty, &p_lvl, &proof, expected, lvl,
            );
            let keep = out.is_some();
            (out, keep)
        })
    }

    /// Classify the arguments of an application spine `term` for congruence
    /// modulo `Type::Squash`. Returns `Some(kinds)` only when at least one
    /// dependent argument is solely depended on by later `Type::Squash`
    /// arguments (`SpineArgKind::SquashDep`).
    pub(crate) fn classify_squash_spine(
        &self,
        cx: &Cx,
        term: &Term,
        arg_deps: &[(Rc<Term>, Type, bool)],
    ) -> Option<Vec<SpineArgKind>> {
        let k = arg_deps.len();
        if k == 0 || !arg_deps.iter().any(|(_, _, dep)| *dep) {
            return None;
        }
        let oracle = self.goal_oracle().bounded(256);
        let mut kinds = Vec::with_capacity(k);
        let mut has_squash = false;
        for (_, ty, dep) in arg_deps {
            if !dep && (matches!(ty, Type::Squash { .. }) || matches!(oracle.whnf_type(&cx.gamma, ty), Ok(Type::Squash { .. }))) {
                kinds.push(SpineArgKind::Squash);
                has_squash = true;
            } else if *dep {
                kinds.push(SpineArgKind::Rigid);
            } else {
                kinds.push(SpineArgKind::Plain);
            }
        }
        if !has_squash {
            return None;
        }
        // Unroll the spine head + prefix functions so we can inspect each
        // dependent argument's Pi codomain.
        let t = Rc::new(crate::spelling::beta_head(term).unwrap_or_else(|| term.clone()));
        let mut prefix_funs: Vec<Rc<Term>> = Vec::with_capacity(k);
        let mut cur = &t;
        loop {
            match &**cur {
                Term::App { fun, .. } | Term::AppAt { fun, .. } => {
                    prefix_funs.push(Rc::clone(fun));
                    cur = fun;
                }
                _ => break,
            }
        }
        if prefix_funs.len() != k {
            return None;
        }
        prefix_funs.reverse();
        let psi = self.goal_psi();
        let mut has_squash_dep = false;
        for i in 0..k {
            if kinds[i] != SpineArgKind::Rigid {
                continue;
            }
            let Ok((fty, _)) = typing::infer_term(&psi, 0, Layer::Prog, &cx.gamma, &prefix_funs[i], self.policy.fuel.min(8192)) else {
                continue;
            };
            let Ok(Type::Pi { dom_level, dom, cod, .. }) = oracle.whnf_type(&cx.gamma, &fty) else {
                continue;
            };
            let ext_gamma = cx.gamma.extended(dom, dom_level);
            let mut cur_ty = (*cod).clone();
            let mut only_squash = true;
            for j in (i + 1)..k {
                let Ok(Type::Pi { dom: d_j, cod: c_j, .. }) = oracle.whnf_type(&ext_gamma, &cur_ty) else {
                    only_squash = false;
                    break;
                };
                if kinds[j] != SpineArgKind::Squash && mentions_local_var_ty(&d_j, 0) {
                    only_squash = false;
                    break;
                }
                let a_j_shifted = Rc::new(arg_deps[j].0.shift_local(1));
                cur_ty = c_j.apply_local(&LocalSubst::id(&ext_gamma).extended(a_j_shifted));
            }
            if only_squash && !mentions_local_var_ty(&cur_ty, 0) {
                kinds[i] = SpineArgKind::SquashDep;
                has_squash_dep = true;
            }
        }
        has_squash_dep.then_some(kinds)
    }

    /// Build a kernel-checked equality proof `term_a = term_b` (at `ty_a : Ty lvl_a`)
    /// from per-argument equality proofs `(arg_idx, eq_tm, eq_ty)` where `term_a`
    /// and `term_b` share a head and differ only at those arguments and at
    /// `Type::Squash` arguments.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn build_squash_cong_proof(
        &self,
        cx: &Cx,
        term_a: &Term,
        term_b: &Term,
        ty_a: &Type,
        lvl_a: &Level,
        steps: &[(usize, Term, Type)],
    ) -> Option<Term> {
        let t_a = Rc::new(crate::spelling::beta_head(term_a).unwrap_or_else(|| term_a.clone()));
        let mut spine_args: Vec<Rc<Term>> = Vec::new();
        let mut head = &t_a;
        loop {
            match &**head {
                Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => {
                    spine_args.push(Rc::clone(arg));
                    head = fun;
                }
                _ => break,
            }
        }
        spine_args.reverse();
        let head = Rc::clone(head);
        let k = spine_args.len();
        let psi = self.goal_psi();
        let oracle = self.goal_oracle().bounded(256);

        let mut cur_tm = (*t_a).clone();
        let mut cur_args = spine_args;
        let mut acc_pf: Option<Term> = None;

        for (pos, eq_tm, eq_ty) in steps {
            if *pos >= k {
                return None;
            }
            let Type::Id { level: p_lvl, ty: p_ty, lhs: s, rhs: t } =
                oracle.whnf_type(&cx.gamma, eq_ty).ok()?
            else {
                return None;
            };
            // Build `Γ, y : p_ty, q : s = y` and replay the spine with `y` at
            // `pos` and `J(q; ...)` at any later squashed argument mentioning `y`.
            let gamma = cx.gamma.extended(Rc::clone(&p_ty), p_lvl.clone());
            let q_ty = Type::Id {
                level: p_lvl.clone(),
                ty: Rc::new(p_ty.shift_local(1)),
                lhs: Rc::new(s.shift_local(1)),
                rhs: Rc::new(Term::Var(LocalVar(0))),
            };
            let gamma = gamma.extended(Rc::new(q_ty), p_lvl.clone());

            let mut motive_tm = head.shift_local(2);
            let mut next_args = cur_args.clone();
            next_args[*pos] = Rc::clone(&t);
            for j in 0..k {
                let arg_yq = if j == *pos {
                    Term::Var(LocalVar(1))
                } else if j < *pos {
                    cur_args[j].shift_local(2)
                } else {
                    let (fty, _) = typing::infer_term(&psi, 0, Layer::Prog, &gamma, &motive_tm, self.policy.fuel.min(8192)).ok()?;
                    let Type::Pi { dom_level: f_dl, dom: f_dom, .. } = oracle.whnf_type(&gamma, &fty).ok()? else {
                        return None;
                    };
                    let is_sq = matches!(&*f_dom, Type::Squash { .. })
                        || matches!(oracle.whnf_type(&gamma, &f_dom), Ok(Type::Squash { .. }));
                    if is_sq && mentions_local_var_ty(&f_dom, 1) {
                        let dom_motive = squash_transport_motive(&gamma, cx.gamma.len(), 0, &f_dom)?;
                        let j_arg = Term::J {
                            ty_level: p_lvl.clone(),
                            motive_level: f_dl,
                            ty: Rc::new(p_ty.shift_local(2)),
                            lhs: Rc::new(s.shift_local(2)),
                            motive: Rc::new(dom_motive),
                            case: Rc::new(cur_args[j].shift_local(2)),
                            rhs: Rc::new(Term::Var(LocalVar(1))),
                            proof: Rc::new(Term::Var(LocalVar(0))),
                        };
                        next_args[j] = Rc::new(j_arg.apply_local(
                            &LocalSubst::id(&cx.gamma)
                                .extended(Rc::clone(&t))
                                .extended(Rc::new(eq_tm.clone())),
                        ));
                        j_arg
                    } else {
                        cur_args[j].shift_local(2)
                    }
                };
                motive_tm = Term::AppAt {
                    fun: Rc::new(motive_tm),
                    arg: Rc::new(arg_yq),
                };
            }
            let step_motive = Type::Id {
                level: lvl_a.clone(),
                ty: Rc::new(ty_a.shift_local(2)),
                lhs: Rc::new(cur_tm.shift_local(2)),
                rhs: Rc::new(motive_tm.clone()),
            };
            let step_pf = Term::J {
                ty_level: p_lvl,
                motive_level: lvl_a.clone(),
                ty: p_ty,
                lhs: s,
                motive: Rc::new(step_motive),
                case: Rc::new(Term::Refl {
                    level: lvl_a.clone(),
                    ty: Rc::new(ty_a.clone()),
                    tm: Rc::new(cur_tm.clone()),
                }),
                rhs: Rc::clone(&t),
                proof: Rc::new(eq_tm.clone()),
            };
            let next_tm = motive_tm.apply_local(
                &LocalSubst::id(&cx.gamma)
                    .extended(t)
                    .extended(Rc::new(eq_tm.clone())),
            );
            acc_pf = Some(match acc_pf {
                None => step_pf,
                Some(prev) => Term::J {
                    ty_level: lvl_a.clone(),
                    motive_level: lvl_a.clone(),
                    ty: Rc::new(ty_a.clone()),
                    lhs: Rc::new(cur_tm),
                    motive: Rc::new(Type::Id {
                        level: lvl_a.clone(),
                        ty: Rc::new(ty_a.shift_local(2)),
                        lhs: Rc::new(t_a.shift_local(2)),
                        rhs: Rc::new(Term::Var(LocalVar(1))),
                    }),
                    case: Rc::new(prev),
                    rhs: Rc::new(next_tm.clone()),
                    proof: Rc::new(step_pf),
                },
            });
            cur_tm = next_tm;
            cur_args = next_args;
        }
        let pf = acc_pf?;
        let goal_ty = Type::Id {
            level: lvl_a.clone(),
            ty: Rc::new(ty_a.clone()),
            lhs: Rc::new(term_a.clone()),
            rhs: Rc::new(term_b.clone()),
        };
        typing::check_term(&psi, 0, Layer::Prog, &cx.gamma, &pf, &goal_ty, lvl_a, self.policy.fuel).ok()?;
        Some(pf)
    }
}
