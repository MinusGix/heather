//! The head layer of a weak head value, read back as syntax
//! (issues/elab-whnf-copies-straight-continuations.md).
//!
//! [`crate::oracle::SemanticOracle::whnf_type`] decides a probe's answer in
//! the value domain. When the answer is a former *with* sub-structure (a Π,
//! a Σ, an `Id` …) the elaborator still needs it as syntax, and the
//! small-step reducer used to spell it by redoing the whole computation by
//! substitution — copying every continuation and every branch bundle at each
//! β and each `case` (on a straight stretch, an encoded `match` whose every
//! arm spells the inductive's whole encoding, copied once per step).
//!
//! This module reads the former off the value instead. Only the **top
//! layer** is a value; every child is a closure — an environment plus the
//! syntax the machine has not evaluated — and reads back as that syntax
//! with the environment substituted in, which is exactly the term the
//! reducer's weak head reduct carries there: weak head reduction never
//! enters an argument, so the reducer's children are the same syntax under
//! the same substitution. Nothing here forces, evaluates or normalises, so
//! the result is no larger than the reducer's, and it is built in one
//! substitution per closure instead of one per reduction step.
//!
//! The few values the machine computes rather than captures (a literal's
//! predecessor, an eliminator's induction hypothesis) are spelled as the
//! reducer's β spells them. Every form the readback does not know (any other
//! computed value, a binder over globals or universes) declines with `None`, and the caller spells the reduct with the reducer as
//! before. The kernel's own invariant (docs/kernel/nbe-conversion-design.md §7: no
//! value is converted back into syntax that the kernel then evaluates) is a
//! statement about the kernel, which still has no readback; this is the
//! elaborator's, and what it produces is the reducer's spelling.

use std::collections::HashMap;
use heather_kernel::rc::Rc;

use heather_kernel::level::Level;
#[cfg(debug_assertions)]
use heather_kernel::reduce::Defs;
use heather_kernel::subst::{local_bound, local_bound_ty};
use heather_kernel::term::{iwf_ih, nth, GlobalCtx, IWfSig, MSig, LocalCtx, LocalSubst, LocalVar, Numeral, SubstTail, Term, Type};

use crate::refold::{self, Layout, WfElim};
use heather_kernel::value::program::ContextProgram;
use heather_kernel::value::{Elim, Env, Head, PairAnn, SumAnnRef, TmClo, TyClo, VTail, VTy, Val};

/// One readback, at one Γ. Memoizes environment entries by identity, so a
/// captured value shared by many closures (a stretch's continuation, the
/// identity prefix) is read back once and its syntax shared.
pub(crate) struct Readback<'v, 'g> {
    gamma: &'g LocalCtx,
    len: u32,
    entries: HashMap<*const TmClo<'v>, Rc<Term>>,
    /// The world the read value was computed in, when the reader may spell
    /// an `elim_Wf` hypothesis as calls of the definition it came from
    /// ([`Self::in_world`]).
    world: Option<&'g GlobalCtx>,
    /// Allow convertible (rather than exact reducer-spelling) readback for
    /// fast-path synthesized values (`PairOrigin::Synthesized`, `BitRun`,
    /// `NatRun`) in probing callers that only inspect head shape
    /// (`SemanticOracle::whnf_term_probing`).
    convertible: bool,
}

impl<'v, 'g> Readback<'v, 'g> {
    pub(crate) fn new(gamma: &'g LocalCtx) -> Self {
        Self { gamma, len: gamma.entries.len() as u32, entries: HashMap::new(), world: None, convertible: false }
    }

    /// This reader over `world`, the value's: an `elim_Wf` induction
    /// hypothesis whose eliminator is a definition's structural recursion is
    /// read back as calls of that definition ([`crate::refold`]) rather than
    /// as the reducer spells it, a copy of the definition's whole step.
    pub(crate) fn in_world(self, world: &'g GlobalCtx) -> Self {
        Self { world: Some(world), ..self }
    }

    /// Relax the spelling contract from "exact reducer reduct" to "a syntax
    /// convertible to the value", allowing fast-path synthesized pairs,
    /// injections, `BitRun`s, and `NatRun`s to read back without invoking the
    /// substitution reducer.
    pub(crate) fn convertible(self) -> Self {
        Self { convertible: true, ..self }
    }

    /// The type former at the head of `v`, its children as syntax; `None`
    /// when any child is not a form read back here.
    pub(crate) fn head(&mut self, v: &VTy<'v>) -> Option<Type> {
        Some(match v {
            VTy::Nat => Type::Nat,
            VTy::Ty(l) => Type::Ty(l.clone()),
            VTy::Unit { level } => Type::Unit { level: level.clone() },
            VTy::Empty { level } => Type::Empty { level: level.clone() },
            VTy::SEmpty { level } => Type::SEmpty { level: level.clone() },
            VTy::Squash { level, ty } => Type::Squash { level: level.clone(), ty: self.ty(ty, 0)? },
            VTy::Pi { dom_level, cod_level, dom, cod } => Type::Pi {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: self.ty(dom, 0)?,
                cod: self.ty(cod, 1)?,
            },
            VTy::Sigma { fst_level, snd_level, fst, snd } => Type::Sigma {
                fst_level: fst_level.clone(),
                snd_level: snd_level.clone(),
                fst: self.ty(fst, 0)?,
                snd: self.ty(snd, 1)?,
            },
            VTy::W { shape_level, pos_level, shape, pos } => Type::W {
                shape_level: shape_level.clone(),
                pos_level: pos_level.clone(),
                shape: self.ty(shape, 0)?,
                pos: self.ty(pos, 1)?,
            },
            VTy::Wf { level, shape, arity } => Type::Wf {
                level: level.clone(),
                shape: self.ty(shape, 0)?,
                arity: self.tm(arity, 1)?,
            },
            VTy::Sum { lhs_level, rhs_level, lhs, rhs } => Type::Sum {
                lhs_level: lhs_level.clone(),
                rhs_level: rhs_level.clone(),
                lhs: self.ty(lhs, 0)?,
                rhs: self.ty(rhs, 0)?,
            },
            VTy::Id { level, ty, lhs, rhs } => Type::Id {
                level: level.clone(),
                ty: self.ty(ty, 0)?,
                lhs: self.tm(lhs, 0)?,
                rhs: self.tm(rhs, 0)?,
            },
            VTy::SEq { level, ty, lhs, rhs } => Type::SEq {
                level: level.clone(),
                ty: self.ty(ty, 0)?,
                lhs: self.tm(lhs, 0)?,
                rhs: self.tm(rhs, 0)?,
            },
            VTy::Vec { level, elem, len } => Type::Vec {
                level: level.clone(),
                elem: self.ty(elem, 0)?,
                len: Rc::new(self.val(len)?),
            },
            VTy::Fin { len } => Type::Fin { len: Rc::new(self.val(len)?) },
            VTy::DVec { level, len, fam } => Type::DVec {
                level: level.clone(),
                len: Rc::new(self.val(len)?),
                fam: self.ty(fam, 1)?,
            },
            VTy::IWf { sig, index } => Type::IWf {
                sig: Rc::new(IWfSig {
                    level: sig.level.clone(),
                    idx_level: sig.idx_level.clone(),
                    idx: self.ty(&sig.idx, 0)?,
                    shape: self.ty(&sig.shape, 0)?,
                    arity: self.tm(&sig.arity, 1)?,
                    out: self.tm(&sig.out, 1)?,
                    child: self.tm(&sig.child, 2)?,
                }),
                index: self.tm(index, 0)?,
            },
            VTy::M { sig, index } => Type::M {
                sig: Rc::new(MSig {
                    level: sig.level.clone(),
                    pos_level: sig.pos_level.clone(),
                    idx_level: sig.idx_level.clone(),
                    idx: self.ty(&sig.idx, 0)?,
                    shape: self.ty(&sig.shape, 1)?,
                    pos: self.ty(&sig.pos, 2)?,
                    next: self.tm(&sig.next, 3)?,
                }),
                index: self.tm(index, 0)?,
            },
            VTy::UPi { .. }
            | VTy::CtxPi { .. }
            | VTy::TyPi { .. }
            | VTy::CodeTy { .. }
            | VTy::CodeTm { .. }
            | VTy::Neutral(_) => return None,
        })
    }

    /// The constructor at the head of the term value `v`, its fields as
    /// syntax ([`Self::head`] for terms: `SemanticOracle::whnf_term`).
    /// `None` for anything that is not a constructor read back here.
    ///
    /// Annotated pairs and injections carry their [`PairOrigin`] / [`SumOrigin`]
    /// so readback reproduces the exact spelling (`pair` vs `pair@(T; ..)`,
    /// `inl`/`inr` vs `inl@`/`inr@(T; ..)`) that the reducer would return;
    /// values synthesized by fast paths (`Origin::Synthesized`) still decline.
    /// A literal declines too: a run at the head stands for both `n` and
    /// `Succ(…)`, and the reducer keeps whichever it met.
    pub(crate) fn term_head(&mut self, v: &Val<'v>) -> Option<Term> {
        Some(match v {
            Val::TmNat => Term::TmNat,
            Val::TmTy(l) => Term::TmTy(l.clone()),
            Val::TmUnit { level } => Term::TmUnit { level: level.clone() },
            Val::TmEmpty { level } => Term::TmEmpty { level: level.clone() },
            Val::TmSEmpty { level } => Term::TmSEmpty { level: level.clone() },
            Val::TmSquash { level, ty } => Term::TmSquash {
                level: level.clone(),
                ty: self.tm(ty, 0)?,
            },
            Val::TmPi { dom_level, cod_level, dom, cod } => Term::TmPi {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: self.tm(dom, 0)?,
                cod: self.tm(cod, 1)?,
            },
            Val::TmSigma { fst_level, snd_level, fst, snd } => Term::TmSigma {
                fst_level: fst_level.clone(),
                snd_level: snd_level.clone(),
                fst: self.tm(fst, 0)?,
                snd: self.tm(snd, 1)?,
            },
            Val::TmW { shape_level, pos_level, shape, pos } => Term::TmW {
                shape_level: shape_level.clone(),
                pos_level: pos_level.clone(),
                shape: self.tm(shape, 0)?,
                pos: self.tm(pos, 1)?,
            },
            Val::TmWf { level, shape, arity } => Term::TmWf {
                level: level.clone(),
                shape: self.tm(shape, 0)?,
                arity: self.tm(arity, 1)?,
            },
            Val::TmDVec { level, len, fam } => Term::TmDVec {
                level: level.clone(),
                len: self.tm(len, 0)?,
                fam: self.tm(fam, 1)?,
            },
            Val::TmIWf(w) => Term::TmIWf {
                level: w.level.clone(),
                idx_level: w.idx_level.clone(),
                idx: self.tm(w.idx, 0)?,
                shape: self.tm(w.shape, 0)?,
                arity: self.tm(w.arity, 1)?,
                out: self.tm(w.out, 1)?,
                child: self.tm(w.child, 2)?,
                index: self.tm(w.index, 0)?,
            },
            Val::TmM(m) => Term::TmM {
                level: m.level.clone(),
                pos_level: m.pos_level.clone(),
                idx_level: m.idx_level.clone(),
                idx: self.tm(m.idx, 0)?,
                shape: self.tm(m.shape, 1)?,
                pos: self.tm(m.pos, 2)?,
                next: self.tm(m.next, 3)?,
                index: self.tm(m.index, 0)?,
            },
            Val::TmId { level, ty, lhs, rhs } => Term::TmId {
                level: level.clone(),
                ty: self.tm(ty, 0)?,
                lhs: self.tm(lhs, 0)?,
                rhs: self.tm(rhs, 0)?,
            },
            Val::TmSEq { level, ty, lhs, rhs } => Term::TmSEq {
                level: level.clone(),
                ty: self.tm(ty, 0)?,
                lhs: self.tm(lhs, 0)?,
                rhs: self.tm(rhs, 0)?,
            },
            Val::TmSum { lhs_level, rhs_level, lhs, rhs } => Term::TmSum {
                lhs_level: lhs_level.clone(),
                rhs_level: rhs_level.clone(),
                lhs: self.tm(lhs, 0)?,
                rhs: self.tm(rhs, 0)?,
            },
            Val::TmVec { level, elem, len } => Term::TmVec {
                level: level.clone(),
                elem: self.tm(elem, 0)?,
                len: self.tm(len, 0)?,
            },
            Val::TmFin { len } => Term::TmFin { len: self.tm(len, 0)? },
            Val::Zero => Term::Zero,
            Val::Triv { level } => Term::Triv { level: level.clone() },
            Val::Succ(p) => Term::Succ(self.tm(p, 0)?),
            Val::Refl { level, ty, tm } => Term::Refl { level: level.clone(), ty: self.ty(ty, 0)?, tm: self.tm(tm, 0)? },
            Val::SRefl { level, ty, tm } => Term::SRefl { level: level.clone(), ty: self.ty(ty, 0)?, tm: self.tm(tm, 0)? },
            Val::Squash { level, ty, tm } => Term::Squash { level: level.clone(), ty: self.ty(ty, 0)?, tm: self.tm(tm, 0)? },
            Val::Pair { ann, fst, snd } => match ann {
                None => Term::PairAt { ty: None, fst: self.tm(fst, 0)?, snd: self.tm(snd, 0)? },
                Some(PairAnn::Components(ann)) => Term::Pair {
                    fst_level: ann.fst_level.clone(),
                    snd_level: ann.snd_level.clone(),
                    fst_ty: self.ty(ann.fst_ty, 0)?,
                    snd_ty: self.ty(ann.snd_ty, 1)?,
                    fst: self.tm(fst, 0)?,
                    snd: self.tm(snd, 0)?,
                },
                Some(PairAnn::Checked(ty)) => Term::PairAt {
                    ty: Some(self.ty(ty, 0)?),
                    fst: self.tm(fst, 0)?,
                    snd: self.tm(snd, 0)?,
                },
                Some(PairAnn::Synthesized(ann)) if self.convertible => Term::Pair {
                    fst_level: ann.fst_level.clone(),
                    snd_level: ann.snd_level.clone(),
                    fst_ty: self.ty(ann.fst_ty, 0)?,
                    snd_ty: self.ty(ann.snd_ty, 1)?,
                    fst: self.tm(fst, 0)?,
                    snd: self.tm(snd, 0)?,
                },
                Some(PairAnn::Synthesized(_)) => return None,
            },
            Val::Inl { ann, val } => match ann {
                SumAnnRef::None => Term::InlAt { ty: None, val: self.tm(val, 0)? },
                SumAnnRef::Components(ann) => Term::Inl {
                    lhs_level: ann.lhs_level.clone(),
                    rhs_level: ann.rhs_level.clone(),
                    lhs: self.ty(ann.lhs, 0)?,
                    rhs: self.ty(ann.rhs, 0)?,
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Checked(ty) => Term::InlAt {
                    ty: Some(self.ty(ty, 0)?),
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Synthesized(ann) if self.convertible => Term::Inl {
                    lhs_level: ann.lhs_level.clone(),
                    rhs_level: ann.rhs_level.clone(),
                    lhs: self.ty(ann.lhs, 0)?,
                    rhs: self.ty(ann.rhs, 0)?,
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Synthesized(_) => return None,
            },
            Val::Inr { ann, val } => match ann {
                SumAnnRef::None => Term::InrAt { ty: None, val: self.tm(val, 0)? },
                SumAnnRef::Components(ann) => Term::Inr {
                    lhs_level: ann.lhs_level.clone(),
                    rhs_level: ann.rhs_level.clone(),
                    lhs: self.ty(ann.lhs, 0)?,
                    rhs: self.ty(ann.rhs, 0)?,
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Checked(ty) => Term::InrAt {
                    ty: Some(self.ty(ty, 0)?),
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Synthesized(ann) if self.convertible => Term::Inr {
                    lhs_level: ann.lhs_level.clone(),
                    rhs_level: ann.rhs_level.clone(),
                    lhs: self.ty(ann.lhs, 0)?,
                    rhs: self.ty(ann.rhs, 0)?,
                    val: self.tm(val, 0)?,
                },
                SumAnnRef::Synthesized(_) => return None,
            },
            Val::NatRun { program, tail } if self.convertible => {
                let count = ContextProgram::repetition_count_up_to(program, u64::MAX)?;
                match &*self.tm(tail, 0)? {
                    Term::Zero => Term::NatLit(Numeral::from_u64(count)),
                    _ => return None,
                }
            }
            Val::BitRun(br) if self.convertible => {
                // When the residual length is zero (`Vec(T, 0) ≡ Unit`), any
                // tail — forced `Triv` or an unforced thunk of type `Unit` —
                // converts to `Triv` by `Unit`-η, so the whole run is `VecLit`.
                let empty_tail = match self.tm(br.tail_len, 0).as_deref() {
                    Some(Term::Zero) => true,
                    Some(Term::NatLit(n)) if n.is_zero() => true,
                    _ => matches!(self.tm(br.tail, 0).as_deref(), Some(Term::Triv { .. })),
                };
                if empty_tail {
                    Term::VecLit {
                        level: br.level.clone(),
                        elem: self.ty(br.ty.elem, 0)?,
                        zero: self.tm(br.ty.zero, 0)?,
                        one: self.tm(br.ty.one, 0)?,
                        width: br.width,
                        bits: br.bits,
                    }
                } else {
                    return None;
                }
            }
            Val::Sup(s) => Term::Sup {
                shape_level: s.shape_level.clone(),
                pos_level: s.pos_level.clone(),
                shape_ty: self.ty(s.shape_ty, 0)?,
                pos_ty: self.ty(s.pos_ty, 1)?,
                label: self.tm(s.label, 0)?,
                children: self.tm(s.children, 0)?,
            },
            Val::Supf(s) => Term::Supf {
                level: s.level.clone(),
                shape: self.ty(s.shape, 0)?,
                arity: self.tm(s.arity, 1)?,
                label: self.tm(s.label, 0)?,
                children: self.tm(s.children, 0)?,
            },
            Val::Supi { sig, label, children } => Term::Supi {
                sig: Rc::new(IWfSig {
                    level: sig.level.clone(),
                    idx_level: sig.idx_level.clone(),
                    idx: self.ty(&sig.idx, 0)?,
                    shape: self.ty(&sig.shape, 0)?,
                    arity: self.tm(&sig.arity, 1)?,
                    out: self.tm(&sig.out, 1)?,
                    child: self.tm(&sig.child, 2)?,
                }),
                label: self.tm(label, 0)?,
                children: self.tm(children, 0)?,
            },
            Val::Lam { dom_level, cod_level, dom, body } => Term::Lam {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: self.ty(dom, 0)?,
                body: self.tm(body, 1)?,
            },
            _ => return None,
        })
    }

    /// A type closure under `k` pending local binders, as syntax over
    /// `Γ, k binders`.
    fn ty(&mut self, c: &'v TyClo<'v>, k: u32) -> Option<Rc<Type>> {
        match c.view() {
            heather_kernel::value::TyCloView::Syn { env, body } => {
                let used = local_bound_ty(body).saturating_sub(k);
                let sigma = self.subst(env, used)?;
                let body = shifted_ty(body, env);
                if self.identity(&sigma, used) {
                    return Some(body);
                }
                Some(Rc::new(under_ty(&body, k, &sigma)))
            }
            heather_kernel::value::TyCloView::El { level, tm } => {
                Some(Rc::new(Type::El { level: level.clone(), tm: self.tm(tm, k)? }))
            }
            heather_kernel::value::TyCloView::Val(v) => {
                let t = self.head(v)?;
                Some(Rc::new(if k == 0 { t } else { t.shift_local(k) }))
            }
            heather_kernel::value::TyCloView::Vec { level, elem, len } => {
                let t = Type::Vec {
                    level: level.clone(),
                    elem: self.ty(elem, 0)?,
                    len: self.tm(len, 0)?,
                };
                Some(Rc::new(if k == 0 { t } else { t.shift_local(k) }))
            }
        }
    }

    /// A term closure under `k` pending local binders.
    fn tm(&mut self, c: &'v TmClo<'v>, k: u32) -> Option<Rc<Term>> {
        match c.view() {
            heather_kernel::value::TmCloView::Syn { env, body } => {
                let used = local_bound(body).saturating_sub(k);
                let sigma = self.subst(env, used)?;
                let body = shifted_tm(body, env);
                if self.identity(&sigma, used) {
                    return Some(body);
                }
                Some(Rc::new(under_tm(&body, k, &sigma)))
            }
            heather_kernel::value::TmCloView::Val(v) => {
                let t = self.val(v)?;
                Some(Rc::new(if k == 0 { t } else { t.shift_local(k) }))
            }
            heather_kernel::value::TmCloView::Elim { head, elim } => {
                let head = self.tm(head, 0)?;
                let t = self.elim(head, elim)?;
                Some(Rc::new(if k == 0 { t } else { t.shift_local(k) }))
            }
        }
    }

    /// A captured environment entry, read back once per readback.
    fn entry(&mut self, c: &'v TmClo<'v>) -> Option<Rc<Term>> {
        let key = c as *const TmClo<'v>;
        if let Some(hit) = self.entries.get(&key) {
            return Some(Rc::clone(hit));
        }
        let out = self.tm(c, 0)?;
        self.entries.insert(key, Rc::clone(&out));
        Some(out)
    }

    /// Entry `p` of an environment, counted from its outer end, given as
    /// [`Env::held`] gives it: one of the identity prefix is the variable
    /// at level `p`, read as [`Self::val`] reads it, and the rest are the
    /// closures the environment holds.
    fn entry_at(&mut self, identity: u32, held: &[&'v TmClo<'v>], p: usize) -> Option<Rc<Term>> {
        match p.checked_sub(identity as usize) {
            Some(q) => self.entry(held[q]),
            None => {
                let level = p as u32;
                (level < self.len).then(|| Rc::new(Term::Var(LocalVar(self.len - 1 - level))))
            }
        }
    }

    /// A value the machine computed rather than captured: a local of Γ (the
    /// identity environment every query starts from), a literal's
    /// predecessor, an eliminator's induction hypothesis, and a neutral
    /// spine over those. Anything else declines.
    fn val(&mut self, v: &Val<'v>) -> Option<Term> {
        match v {
            Val::Neutral(n) if n.spine.is_empty() => match n.head {
                Head::Var(level) if level.0 < self.len => level.to_index(self.len).map(Term::Var),
                _ => None,
            },
            Val::Zero => Some(Term::Zero),
            // A literal's predecessor: the run over `0` is the literal the
            // reducer's `nat_lit_pred` spells.
            Val::NatRun { program, tail } => {
                let count = ContextProgram::repetition_count_up_to(program, u64::MAX)?;
                match &*self.tm(tail, 0)? {
                    Term::Zero => Some(Term::NatLit(Numeral::from_u64(count))),
                    _ => None,
                }
            }
            Val::WfIh { elim, label, children } => self.wf_ih(elim, label, children),
            Val::WIh { elim, label, children } => self.w_ih(elim, label, children),
            Val::IWfIh { elim, label, children } => self.iwf_ih(elim, label, children),
            // An `elim_W` β's induction hypothesis, when the machine built it
            // as a λ over the step's environment (`Eval::w_ih_lam`): its two
            // closures are the syntax the reducer's β substitutes, so it reads
            // back as that λ.
            Val::Lam { dom_level, cod_level, dom, body } => Some(Term::Lam {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: self.ty(dom, 0)?,
                body: self.tm(body, 1)?,
            }),
            Val::Neutral(n) => {
                let mut out = match &n.head {
                    Head::Var(level) if level.0 < self.len => Term::Var(LocalVar(self.len - 1 - level.0)),
                    Head::Global { var, subst } => {
                        let mut terms = Vec::with_capacity(subst.terms().len());
                        for t in subst.terms() {
                            terms.push(Rc::new(self.val(t)?));
                        }
                        let tail = match subst.tail() {
                            VTail::Empty => SubstTail::Empty,
                            VTail::Wk(ctx_var) => SubstTail::Wk { len: self.len, ctx_var },
                        };
                        Term::GlobalTm { var: *var, subst: LocalSubst { tail, terms } }
                    }
                    _ => return None,
                };
                let mut spine: Vec<_> = n.spine.iter_rev().collect();
                spine.reverse();
                for e in spine {
                    out = self.elim(Rc::new(out), e)?;
                }
                Some(out)
            }
            other if self.convertible => self.term_head(other),
            _ => None,
        }
    }

    /// A pending elimination of `head`, spelled as the reducer spells the
    /// redex it would leave there (an eliminator's induction hypothesis).
    fn elim(&mut self, head: Rc<Term>, e: &Elim<'v>) -> Option<Term> {
        Some(match e {
            Elim::App { ann: None, arg } => Term::AppAt { fun: head, arg: self.tm(arg, 0)? },
            Elim::App { ann: Some(a), arg } => Term::App {
                fun: head,
                dom_level: a.dom_level.clone(),
                cod_level: a.cod_level.clone(),
                dom: self.ty(a.dom, 0)?,
                cod: self.ty(a.cod, 1)?,
                arg: self.tm(arg, 0)?,
            },
            Elim::Fst { ann: None } => Term::FstAt { pair: head },
            Elim::Snd { ann: None } => Term::SndAt { pair: head },
            Elim::Fst { ann: Some(a) } => Term::Fst {
                fst_level: a.fst_level.clone(),
                snd_level: a.snd_level.clone(),
                fst_ty: self.ty(a.fst_ty, 0)?,
                snd_ty: self.ty(a.snd_ty, 1)?,
                pair: head,
            },
            Elim::Snd { ann: Some(a) } => Term::Snd {
                fst_level: a.fst_level.clone(),
                snd_level: a.snd_level.clone(),
                fst_ty: self.ty(a.fst_ty, 0)?,
                snd_ty: self.ty(a.snd_ty, 1)?,
                pair: head,
            },
            Elim::ElimNat(en) => Term::ElimNat {
                level: en.level.clone(),
                motive: self.ty(en.motive, 1)?,
                base: self.tm(en.base, 0)?,
                step: self.tm(en.step, 2)?,
                scrut: head,
            },
            Elim::Case(c) => Term::Case {
                lhs_level: c.lhs_level.clone(),
                rhs_level: c.rhs_level.clone(),
                motive_level: c.motive_level.clone(),
                lhs: self.ty(c.lhs, 0)?,
                rhs: self.ty(c.rhs, 0)?,
                motive: self.ty(c.motive, 1)?,
                case_l: self.tm(c.case_l, 1)?,
                case_r: self.tm(c.case_r, 1)?,
                scrut: head,
            },
            _ => return None,
        })
    }

    /// `elim_W`'s induction hypothesis, which the machine holds as a value
    /// ([`Val::WIh`]): the λ the reducer's β builds around the recursive call
    /// (`reduce.rs`, `elim_W (sup(…; a; f))`), `λ y. elim_W(…; f y)`, built
    /// here the same way from the eliminator's and the scrutinee's syntax.
    fn w_ih(&mut self, e: &Elim<'v>, label: &'v TmClo<'v>, children: &'v TmClo<'v>) -> Option<Term> {
        let Elim::ElimW(ew) = e else {
            return None;
        };
        let (shape_level, pos_level, motive_level) =
            (&ew.shape_level, &ew.pos_level, &ew.motive_level);
        let shape = self.ty(ew.shape, 0)?;
        let pos = self.ty(ew.pos, 1)?;
        let motive = self.ty(ew.motive, 1)?;
        let step = self.tm(ew.step, 3)?;
        let label = self.tm(label, 0)?;
        let children = self.tm(children, 0)?;
        let pos_at = pos.apply_local(&LocalSubst::id(self.gamma).extended(label));
        let w = Type::W {
            shape_level: shape_level.clone(),
            pos_level: pos_level.clone(),
            shape: Rc::clone(&shape),
            pos: Rc::clone(&pos),
        };
        let template = Term::ElimW {
            shape_level: shape_level.clone(),
            pos_level: pos_level.clone(),
            motive_level: motive_level.clone(),
            shape,
            pos,
            motive,
            step,
            scrut: Rc::new(Term::Zero),
        }
        .shift_local(1);
        let Term::ElimW { shape: s1, pos: p1, motive: m1, step: st1, .. } = template else {
            unreachable!("shifting an elim_W yields an elim_W")
        };
        // `f y` in `(Γ, y)`; the App's codomain annotation binds one more.
        let f_y = Term::App {
            fun: Rc::new(children.shift_local(1)),
            dom_level: pos_level.clone(),
            cod_level: Level::max(shape_level.clone(), pos_level.clone()),
            dom: Rc::new(pos_at.shift_local(1)),
            cod: Rc::new(w.shift_local(2)),
            arg: Rc::new(Term::Var(LocalVar(0))),
        };
        let rec = Term::ElimW {
            shape_level: shape_level.clone(),
            pos_level: pos_level.clone(),
            motive_level: motive_level.clone(),
            shape: s1,
            pos: p1,
            motive: m1,
            step: st1,
            scrut: Rc::new(f_y),
        };
        Some(Term::Lam {
            dom_level: pos_level.clone(),
            cod_level: motive_level.clone(),
            dom: Rc::new(pos_at),
            body: Rc::new(rec),
        })
    }

    /// `elim_Wf`'s induction hypothesis, which the machine holds as a value
    /// ([`Val::WfIh`]): the λ the reducer's β builds around the recursive
    /// call (`reduce.rs`, `elim_Wf (sup_f(…; a; cs))`), built here the same
    /// way from the eliminator's and the scrutinee's syntax.
    fn wf_ih(&mut self, e: &Elim<'v>, label: &'v TmClo<'v>, children: &'v TmClo<'v>) -> Option<Term> {
        let Elim::ElimWf(ewf) = e else {
            return None;
        };
        let (level, motive_level) = (&ewf.level, &ewf.motive_level);
        let shape = self.ty(ewf.shape, 0)?;
        let arity = self.tm(ewf.arity, 1)?;
        let motive = self.ty(ewf.motive, 1)?;
        let label = self.tm(label, 0)?;
        let children = self.tm(children, 0)?;
        if let Some(ih) = self.refolded_ih(e, &shape, &arity, &motive, &label, &children) {
            return Some(ih);
        }
        let step = self.tm(ewf.step, 3)?;
        let arity_at = arity.apply_local(&LocalSubst::id(self.gamma).extended(label));
        let wf = Type::Wf { level: level.clone(), shape: Rc::clone(&shape), arity: Rc::clone(&arity) };
        let template = Term::ElimWf {
            level: level.clone(),
            motive_level: motive_level.clone(),
            shape,
            arity,
            motive,
            step,
            scrut: Rc::new(Term::Zero),
        }
        .shift_local(1);
        let Term::ElimWf { shape: s1, arity: n1, motive: m1, step: st1, .. } = template else {
            unreachable!("shifting an elim_Wf yields an elim_Wf")
        };
        let child = nth(
            level,
            &Rc::new(wf.shift_local(1)),
            &Rc::new(arity_at.shift_local(1)),
            Rc::new(children.shift_local(1)),
            Rc::new(Term::Var(LocalVar(0))),
        );
        let rec = Term::ElimWf {
            level: level.clone(),
            motive_level: motive_level.clone(),
            shape: s1,
            arity: n1,
            motive: m1,
            step: st1,
            scrut: Rc::new(child),
        };
        Some(Term::Lam {
            dom_level: Level::Zero,
            cod_level: motive_level.clone(),
            dom: Rc::new(Type::Fin { len: Rc::new(arity_at) }),
            body: Rc::new(rec),
        })
    }

    /// [`Self::wf_ih`] as calls of the definition whose recursion `e` is
    /// ([`crate::refold`]), when this reader has the world and `e`'s step is
    /// that definition's stored node. The step closure names the definition:
    /// the value machine reads a definition's body in the environment made
    /// for it (`Env::of_binding`: a variable's offset `v + 1`,
    /// `docs/kernel/lazy-global-offset-design.md`, or a constant's position), and
    /// the call's arguments are the closure's innermost entries, the body's
    /// λs. The step itself is read back, and compared with the body's
    /// eliminator at those arguments, only the first time a body is met
    /// ([`refold::verdict`]): it is the definition's whole case tree.
    fn refolded_ih(
        &mut self,
        e: &Elim<'v>,
        shape: &Rc<Type>,
        arity: &Rc<Term>,
        motive: &Rc<Type>,
        label: &Rc<Term>,
        children: &Rc<Term>,
    ) -> Option<Term> {
        let world = self.world?;
        let Elim::ElimWf(ewf) = e else {
            return None;
        };
        let (level, motive_level, step_clo) = (&ewf.level, &ewf.motive_level, ewf.step);
        let Some((env, step)) = step_clo.as_syn() else {
            return None;
        };
        let var = env.binding()?;
        let stored = refold::stored_body(world, var, 0)?;
        if !refold::holds_step(stored, step) {
            return None;
        }
        let (layout, _) = Layout::of_body(stored)?;
        let (identity, held) = env.held();
        let first = (env.len() as usize).checked_sub(layout.params())?;
        let mut args = Vec::with_capacity(layout.params());
        for p in 0..layout.params() {
            args.push(if layout.fixed(p) { self.entry_at(identity, &held, first + p)? } else { Rc::new(Term::Zero) });
        }
        let subst = LocalSubst {
            tail: SubstTail::Empty,
            terms: vec![],
        };
        let ok = match refold::verdict(stored) {
            Some(ok) => ok,
            None => {
                let step = self.tm(step_clo, 3)?;
                let body = stored.shift_global(var.rescope()).apply_local(&subst);
                let (layout, elim) = Layout::of_body(&body)?;
                let fields = WfElim { level, motive_level, shape, arity, motive, step: &step };
                let ok = layout.matches(self.gamma, elim, &args, &fields);
                refold::record_verdict(stored, ok);
                ok
            }
        };
        if !ok {
            return None;
        }
        let head = Term::GlobalTm { var, subst };
        let arity_at = arity.apply_local(&LocalSubst::id(self.gamma).extended(Rc::clone(label)));
        layout.refolded_ih(&head, &args, level, motive_level, shape, arity_at, arity, motive, children)
    }

    /// `elim_IWf`'s induction hypothesis, which the machine holds as a value
    /// ([`Val::IWfIh`]): the λ the reducer's β builds around the recursive
    /// call, from the kernel's one schema ([`iwf_ih`]) over the eliminator's
    /// and the scrutinee's syntax.
    fn iwf_ih(&mut self, e: &Elim<'v>, label: &'v TmClo<'v>, children: &'v TmClo<'v>) -> Option<Term> {
        let Elim::ElimIWf(eiwf) = e else {
            return None;
        };
        let (sig, motive_level) = (&eiwf.sig, &eiwf.motive_level);
        let sig = Rc::new(IWfSig {
            level: sig.level.clone(),
            idx_level: sig.idx_level.clone(),
            idx: self.ty(&sig.idx, 0)?,
            shape: self.ty(&sig.shape, 0)?,
            arity: self.tm(&sig.arity, 1)?,
            out: self.tm(&sig.out, 1)?,
            child: self.tm(&sig.child, 2)?,
        });
        let motive = self.ty(eiwf.motive, 2)?;
        let step = self.tm(eiwf.step, 3)?;
        let label = self.tm(label, 0)?;
        let children = self.tm(children, 0)?;
        Some(iwf_ih(&sig, motive_level, &motive, &step, &label, &children))
    }

    /// The substitution an environment stands for: its entries, outermost
    /// first, as terms over Γ. Only the `used` innermost entries are read
    /// back — the body's free indices reach no further (`local_bound`) —
    /// and the rest hold a placeholder the substitution never inserts: an
    /// outer entry can be a closure over most of the evaluation so far.
    fn subst(&mut self, env: &Env<'v>, used: u32) -> Option<LocalSubst> {
        let (identity, held) = env.held();
        let len = env.len() as usize;
        let unused = Rc::new(Term::Zero);
        let mut terms = Vec::with_capacity(len);
        for p in 0..len {
            let index = (len - 1 - p) as u32;
            terms.push(if index < used { self.entry_at(identity, &held, p)? } else { Rc::clone(&unused) });
        }
        Some(LocalSubst { tail: LocalSubst::id(self.gamma).tail, terms })
    }

    /// Whether `sigma`, built by [`Self::subst`] for a body whose free
    /// variables are below `used`, sends that body to itself: the closure was
    /// captured over Γ's own identity environment (one entry per entry of Γ,
    /// so the body's global tails already have Γ's length) and every entry
    /// the body can see reads back as its own variable. Applying it anyway
    /// is the identity at the cost of a walk of the whole body: a closed
    /// subtree that mentions a global is never skipped by its bounds (its
    /// `u^δ` tail is rewritten unconditionally, `heather_kernel::bounds`), so
    /// a collection literal's spine, whose children each hold the rest of
    /// the literal's vector, read back in time quadratic in its length.
    fn identity(&self, sigma: &LocalSubst, used: u32) -> bool {
        let len = sigma.terms.len();
        len == self.len as usize
            && sigma.terms.iter().enumerate().all(|(p, t)| {
                let index = (len - 1 - p) as u32;
                index >= used || matches!(&**t, Term::Var(LocalVar(i)) if *i == index)
            })
    }
}

/// A closure body's globals, at the ambient offset (`Env::gshift`).
fn shifted_ty(body: &Rc<Type>, env: &Env<'_>) -> Rc<Type> {
    match env.gshift() {
        0 => Rc::clone(body),
        by => Rc::new(body.shift_global(by)),
    }
}

fn shifted_tm(body: &Rc<Term>, env: &Env<'_>) -> Rc<Term> {
    match env.gshift() {
        0 => Rc::clone(body),
        by => Rc::new(body.shift_global(by)),
    }
}

/// `body[σ]` with its `k` innermost variables left bound: the substitution is
/// applied through `k` placeholder binders, so the kernel's own lifting (and
/// its payload shifting) is the one used.
fn under_ty(body: &Rc<Type>, k: u32, sigma: &LocalSubst) -> Type {
    let mut wrapped = (**body).clone();
    for _ in 0..k {
        wrapped = Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::Nat),
            cod: Rc::new(wrapped),
        };
    }
    let mut out = wrapped.apply_local(sigma);
    for _ in 0..k {
        let Type::Pi { cod, .. } = out else { unreachable!("a placeholder binder survives substitution") };
        out = Rc::unwrap_or_clone(cod);
    }
    out
}

fn under_tm(body: &Rc<Term>, k: u32, sigma: &LocalSubst) -> Term {
    let mut wrapped = (**body).clone();
    for _ in 0..k {
        wrapped = Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::new(Type::Nat),
            body: Rc::new(wrapped),
        };
    }
    let mut out = wrapped.apply_local(sigma);
    for _ in 0..k {
        let Term::Lam { body, .. } = out else { unreachable!("a placeholder binder survives substitution") };
        out = Rc::unwrap_or_clone(body);
    }
    out
}

/// The debug-build check that a readback is the reducer's spelling, sampled
/// at the kernel's slow-check rate (`heather_kernel::checks`: one in
/// [`SAMPLE_EVERY`] by default, every one under `Full`). A disagreement is
/// not unsound — the kernel re-checks every term — but the elaborator
/// anchors on spellings in places (docs/kernel/nbe-conversion-design.md §7), so a
/// readback that respells is a defect here and fails loudly.
#[cfg(debug_assertions)]
pub(crate) fn verify(ty: &Type, gamma: &LocalCtx, defs: Defs<'_>, fuel: u64, read: impl FnOnce() -> Option<Type>) {
    if !sampled() {
        return;
    }
    let Some(read) = read() else { return };
    if let Ok(spelled) = heather_kernel::reduce::whnf_type_delta(ty, gamma, defs, fuel) {
        assert!(
            spelled == read,
            "readback respelled a weak head reduct\n  reducer: {spelled:?}\n  readback: {read:?}"
        );
    }
}

/// [`verify`] for a term's constructor ([`Readback::term_head`]).
#[cfg(debug_assertions)]
pub(crate) fn verify_term(tm: &Term, gamma: &LocalCtx, defs: Defs<'_>, fuel: u64, read: impl FnOnce() -> Option<Term>) {
    if !sampled() {
        return;
    }
    let Some(read) = read() else { return };
    if let Ok(spelled) = heather_kernel::reduce::whnf_term_delta(tm, gamma, defs, fuel) {
        assert!(
            spelled == read,
            "readback respelled a weak head reduct\n  reducer: {spelled:?}\n  readback: {read:?}"
        );
    }
}

/// Whether this readback is one the debug check compares, at the kernel's
/// slow-check rate; the two readbacks share one counter.
#[cfg(debug_assertions)]
pub(crate) fn sampled() -> bool {
    use std::cell::Cell;
    use heather_kernel::checks::{skip_verification, SkipVerification, SAMPLE_EVERY};
    thread_local! {
        static SAMPLE: Cell<u32> = const { Cell::new(0) };
    }
    match skip_verification() {
        SkipVerification::Off => false,
        SkipVerification::Full => true,
        SkipVerification::Sampled => SAMPLE.with(|n| {
            let k = n.get().wrapping_add(1);
            n.set(k);
            k % SAMPLE_EVERY == 0
        }),
    }
}

#[cfg(test)]
mod tests {
    use heather_kernel::eval;
    use heather_kernel::layer::Layer;
    use heather_kernel::reduce::{self, Defs};
    use heather_kernel::term::{GlobalBinding, GlobalCtx, GlobalVar};
    use heather_kernel::value::ValueArena;

    use super::*;

    /// `Q : Π(Nat). Ty 0 := λ n. elim_Nat(n; «Nat»; λ m ih. «Π(Nat). El ih»)`:
    /// a family computed by a `match` whose arm is a former over the arm's
    /// own binders — the induction hypothesis under the Π's binder, which
    /// the reducer spells as a pending `elim_Nat` at the predecessor.
    fn pi_world() -> GlobalCtx {
        let body = Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::constant(1),
            dom: Rc::new(Type::Nat),
            body: Rc::new(Term::ElimNat {
                level: Level::constant(1),
                motive: Rc::new(Type::Ty(Level::Zero)),
                base: Rc::new(Term::TmNat),
                step: Rc::new(Term::TmPi {
                    dom_level: Level::Zero,
                    cod_level: Level::Zero,
                    dom: Rc::new(Term::TmNat),
                    // Under the Π's binder: `ih` is one further out.
                    cod: Rc::new(Term::Var(LocalVar(1))),
                }),
                scrut: Rc::new(Term::Var(LocalVar(0))),
            }),
        };
        GlobalCtx::new(vec![GlobalBinding::Tm {
            ctx: LocalCtx::nil(),
            layer: Layer::Code,
            ty: Rc::new(Type::Pi {
                dom_level: Level::Zero,
                cod_level: Level::constant(1),
                dom: Rc::new(Type::Nat),
                cod: Rc::new(Type::Ty(Level::Zero)),
            }),
            level: Level::constant(1),
            body: Some(Rc::new(body)),
        }])
    }

    /// `Γ = x : Nat`.
    fn one_nat() -> LocalCtx {
        LocalCtx::nil().extended(Rc::new(Type::Nat), Level::Zero)
    }

    /// `El^0 (Q arg)` in `Γ = x : Nat`.
    fn q_of(arg: Term) -> Type {
        Type::El {
            level: Level::Zero,
            tm: Rc::new(Term::App {
                // `Q` is declared in the empty context, so its occurrence in
                // `x : Nat` is `P^{·^1}`: no payloads (an identity would
                // supply one too many, which δ refuses to unfold).
                fun: Rc::new(Term::GlobalTm {
                    var: GlobalVar::index(0),
                    subst: LocalSubst {
                        tail: heather_kernel::term::SubstTail::Empty,
                        terms: vec![],
                    },
                }),
                dom_level: Level::Zero,
                cod_level: Level::constant(1),
                dom: Rc::new(Type::Nat),
                cod: Rc::new(Type::Ty(Level::Zero)),
                arg: Rc::new(arg),
            }),
        }
    }

    const FUEL: u64 = 1 << 20;

    /// The readback of a computed former is the reducer's reduct, node for
    /// node, over each kind of predecessor the machine holds differently: a
    /// literal's (a run), a local's (an identity entry) and a constructor's
    /// (captured syntax).
    #[test]
    fn a_computed_former_reads_back_as_the_reducers_reduct() {
        let world = pi_world();
        let defs = Defs::transparent(&world);
        let x = || Rc::new(Term::Var(LocalVar(0)));
        for arg in [
            Term::NatLit(3u64.into()),
            Term::Succ(x()),
            Term::Succ(Rc::new(Term::Succ(x()))),
        ] {
            let ty = q_of(arg);
            let arena = ValueArena::new();
            let value = eval::whnf_value_ty(&arena, &Rc::new(ty.clone()), &one_nat(), defs, FUEL).unwrap();
            let read = Readback::new(&one_nat()).head(&value).expect("every child is a form read back here");
            let reducer = reduce::whnf_type_delta(&ty, &one_nat(), defs, FUEL).unwrap();
            assert!(matches!(read, Type::Pi { .. }));
            assert_eq!(read, reducer);
        }
    }

    /// A family computed by recursion over a tier-2 (W-lowered) inductive:
    /// the arm's former sits in the step's environment, which holds the
    /// `elim_W` β's induction hypothesis — a λ the machine builds over that
    /// environment (`Eval::fire_elim_w`) — so the readback reads that λ back
    /// rather than declining to the reducer, and spells what the reducer
    /// spells.
    #[test]
    fn an_elim_w_induction_hypothesis_reads_back_as_the_reducers_lambda() {
        let mut el = crate::Elaborator::with_prelude().expect("prelude");
        el.elab_source(
            "inductive Tree { Leaf, Node(k: Nat -> Tree) }
             fn F(t: Tree) -> Type { match t { Leaf => Nat, Node(k) => Nat -> F(k(0)) } }
             fn probe() -> F(Node(λ n => Node(λ m => Leaf))) { λ a b => 0 }",
        )
        .expect("the declarations elaborate");
        let GlobalBinding::Tm { ty, .. } = el.psi.bindings.last().expect("a binding") else {
            panic!("a `fn` is a term binding")
        };
        // Minted against the Ψ before its own binding; re-key it into today's.
        let ty = ty.shift_global(1);
        let gamma = LocalCtx::nil();
        let defs = Defs::transparent(&el.psi);
        let arena = ValueArena::new();
        let value = eval::whnf_value_ty(&arena, &Rc::new(ty.clone()), &gamma, defs, FUEL).unwrap();
        let read = Readback::new(&gamma).head(&value).expect("the ih is a form read back here");
        let reducer = reduce::whnf_type_delta(&ty, &gamma, defs, FUEL).unwrap();
        assert!(matches!(read, Type::Pi { .. }));
        assert_eq!(read, reducer);
    }

    /// `elim_Nat(scrut; Nat; 0; m ih. Succ(ih))` in `Γ = x : Nat`.
    fn nat_fold(scrut: Term) -> Term {
        Term::ElimNat {
            level: Level::Zero,
            motive: Rc::new(Type::Nat),
            base: Rc::new(Term::Zero),
            step: Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(0))))),
            scrut: Rc::new(scrut),
        }
    }

    /// A computed constructor reads back as the reducer's reduct, its field
    /// the step's syntax with the step's environment substituted: the
    /// pending fold at a local's and a constructor's predecessor. (Over a
    /// literal the machine folds the whole run into a run, which declines.)
    #[test]
    fn a_computed_constructor_reads_back_as_the_reducers_reduct() {
        let world = GlobalCtx::new(Vec::new());
        let defs = Defs::transparent(&world);
        let x = || Rc::new(Term::Var(LocalVar(0)));
        for scrut in [Term::Succ(x()), Term::Succ(Rc::new(Term::Succ(x())))] {
            let tm = nat_fold(scrut);
            let arena = ValueArena::new();
            let value = eval::whnf_value(&arena, &Rc::new(tm.clone()), &one_nat(), defs, FUEL).unwrap();
            let read = Readback::new(&one_nat()).term_head(&value).expect("the field is a form read back here");
            let reducer = reduce::whnf_term_delta(&tm, &one_nat(), defs, FUEL).unwrap();
            assert!(matches!(read, Term::Succ(_)));
            assert_eq!(read, reducer);
        }
    }

    /// A tier-2 (W-lowered) recursion's constructor result, whose field holds
    /// the `elim_W` β's induction hypothesis applied: the readback spells it
    /// as the reducer does.
    #[test]
    fn a_constructor_over_an_elim_w_induction_hypothesis_reads_back_as_the_reducers() {
        let mut el = crate::Elaborator::with_prelude().expect("prelude");
        el.elab_source(
            "inductive Tree { Leaf, Node(k: Nat -> Tree) }
             fn sz(t: Tree) -> Nat { match t { Leaf => 0, Node(k) => Succ(sz(k(0))) } }
             fn probe() -> Nat { sz(Node(λ n => Node(λ m => Leaf))) }",
        )
        .expect("the declarations elaborate");
        let GlobalBinding::Tm { body: Some(body), .. } = el.psi.bindings.last().expect("a binding") else {
            panic!("a `fn` is a term binding with a body")
        };
        let tm = body.shift_global(1);
        let gamma = LocalCtx::nil();
        let defs = Defs::transparent(&el.psi);
        let arena = ValueArena::new();
        let value = eval::whnf_value(&arena, &Rc::new(tm.clone()), &gamma, defs, FUEL).unwrap();
        let read = Readback::new(&gamma).term_head(&value).expect("the ih is a form read back here");
        let reducer = reduce::whnf_term_delta(&tm, &gamma, defs, FUEL).unwrap();
        assert!(matches!(read, Term::Succ(_)));
        assert_eq!(read, reducer);
    }

    /// Annotated pairs and injections carry their origin (`Components` vs
    /// `Checked`) and read back identically to the reducer's spelling; a
    /// `Synthesized` annotation (e.g. from a bit-run fast path) still declines.
    #[test]
    fn annotated_pairs_and_injections_read_back_with_exact_spelling() {
        let nat = || Rc::new(Type::Nat);
        let sigma = || Rc::new(Type::Sigma { fst_level: Level::Zero, snd_level: Level::Zero, fst: nat(), snd: nat() });
        let sum = || Rc::new(Type::Sum { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: nat(), rhs: nat() });
        let v0 = || Rc::new(Term::Var(LocalVar(0)));
        let wrap_app = |body: Term, cod: Rc<Type>| Term::App {
            fun: Rc::new(Term::Lam { dom_level: Level::Zero, cod_level: Level::Zero, dom: nat(), body: Rc::new(body) }),
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: nat(),
            cod,
            arg: Rc::new(Term::Zero),
        };
        let cases = [
            wrap_app(
                Term::Pair {
                    fst_level: Level::Zero,
                    snd_level: Level::Zero,
                    fst_ty: nat(),
                    snd_ty: nat(),
                    fst: v0(),
                    snd: v0(),
                },
                sigma(),
            ),
            wrap_app(Term::PairAt { ty: Some(sigma()), fst: v0(), snd: v0() }, sigma()),
            wrap_app(
                Term::Inl { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: nat(), rhs: nat(), val: v0() },
                sum(),
            ),
            wrap_app(Term::InlAt { ty: Some(sum()), val: v0() }, sum()),
            wrap_app(
                Term::Inr { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: nat(), rhs: nat(), val: v0() },
                sum(),
            ),
            wrap_app(Term::InrAt { ty: Some(sum()), val: v0() }, sum()),
        ];
        let world = GlobalCtx::new(Vec::new());
        let defs = Defs::transparent(&world);
        for redex in cases {
            let arena = ValueArena::new();
            let value = eval::whnf_value(&arena, &Rc::new(redex.clone()), &one_nat(), defs, FUEL).unwrap();
            let read = Readback::new(&one_nat())
                .term_head(&value)
                .expect("component and checked annotations read back");
            let reducer = reduce::whnf_term_delta(&redex, &one_nat(), defs, FUEL).unwrap();
            assert_eq!(read, reducer);
        }
        // A synthesized annotation (not produced by evaluating Pair/PairAt) declines.
        let arena = ValueArena::new();
        let nat_clo = arena.ty(TyClo::new(Env::empty(), nat()));
        let zero_clo = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let synth = Val::Pair {
            ann: Some(arena.pair_ann(PairAnn::Synthesized(heather_kernel::value::SigAnn {
                fst_level: Level::Zero,
                snd_level: Level::Zero,
                fst_ty: nat_clo,
                snd_ty: nat_clo,
            }))),
            fst: zero_clo,
            snd: zero_clo,
        };
        // Exact readback declines a synthesized annotation; convertible probing
        // readback spells it as `Term::Pair` without invoking the reducer.
        assert!(Readback::new(&one_nat()).term_head(&synth).is_none());
        assert!(matches!(
            Readback::new(&one_nat()).convertible().term_head(&synth),
            Some(Term::Pair { .. })
        ));
    }

    /// Child-bearing type-code constructors (`TmPi`, `TmSigma`, `TmSum`,
    /// `TmVec`, `TmWf`, etc.) read back identically to the reducer's spelling.
    #[test]
    fn type_code_constructors_read_back_as_the_reducers_reduct() {
        let nat = || Rc::new(Type::Nat);
        let tm_nat = || Rc::new(Term::TmNat);
        let v0 = || Rc::new(Term::Var(LocalVar(0)));
        let wrap_app = |body: Term| Term::App {
            fun: Rc::new(Term::Lam { dom_level: Level::Zero, cod_level: Level::constant(1), dom: nat(), body: Rc::new(body) }),
            dom_level: Level::Zero,
            cod_level: Level::constant(1),
            dom: nat(),
            cod: Rc::new(Type::Ty(Level::Zero)),
            arg: Rc::new(Term::Zero),
        };
        let cases = [
            wrap_app(Term::TmPi { dom_level: Level::Zero, cod_level: Level::Zero, dom: tm_nat(), cod: tm_nat() }),
            wrap_app(Term::TmSigma { fst_level: Level::Zero, snd_level: Level::Zero, fst: tm_nat(), snd: tm_nat() }),
            wrap_app(Term::TmSum { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: tm_nat(), rhs: tm_nat() }),
            wrap_app(Term::TmVec { level: Level::Zero, elem: tm_nat(), len: v0() }),
            wrap_app(Term::TmWf { level: Level::Zero, shape: tm_nat(), arity: v0() }),
            wrap_app(Term::TmFin { len: v0() }),
        ];
        let world = GlobalCtx::new(Vec::new());
        let defs = Defs::transparent(&world);
        for redex in cases {
            let arena = ValueArena::new();
            let value = eval::whnf_value(&arena, &Rc::new(redex.clone()), &one_nat(), defs, FUEL).unwrap();
            let read = Readback::new(&one_nat()).term_head(&value).expect("type code reads back");
            let reducer = reduce::whnf_term_delta(&redex, &one_nat(), defs, FUEL).unwrap();
            assert_eq!(read, reducer);
        }
    }

    /// A stuck head has no former to read: the caller keeps the reducer.
    #[test]
    fn a_neutral_head_declines() {
        let world = pi_world();
        let ty = q_of(Term::Var(LocalVar(0)));
        let arena = ValueArena::new();
        let value =
            eval::whnf_value_ty(&arena, &Rc::new(ty), &one_nat(), Defs::transparent(&world), FUEL).unwrap();
        assert!(Readback::new(&one_nat()).head(&value).is_none());
    }
}
