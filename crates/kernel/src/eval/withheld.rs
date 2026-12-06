//! Gluing a withheld definition at a saturated closed call
//! (`docs/language/interface-definitions-design.md` §3).
//!
//! In a world with an interface boundary ([`crate::term::GlobalCtx::withheld`])
//! a withheld global evaluates to an *unglued* neutral, as a sealed theorem
//! does: it compares by head and spine and never unfolds. When an
//! application makes its spine reach the declaration's arity, and every
//! argument reads no free local variable, it is glued to its body exactly as
//! [`Eval::global_tm`] glues a definition, and from there it computes as one.
//!
//! Closedness is decided by **forcing**: an argument is forced to its weak
//! head and its parts are walked, forced in turn, from a work list under a
//! node budget. A lazy argument is usually a computation in flight (an
//! induction hypothesis, a call of another definition), which only forcing
//! can classify; a call at closed arguments computes once it reads them
//! anyway. A binder's body cannot be forced: its syntax is read, and the
//! environment entries it uses are forced like arguments ([`binder`]). Anything the walk does
//! not open, a spent budget and an evaluation error all answer "open":
//! unknown means atom.
//!
//! The syntax reducer's rule is `reduce::withheld_call`, which asks only
//! that the argument terms be syntactically closed. The two can differ on an
//! argument that names a variable and does not read it (`K(0, x)`): the
//! value machine glues there and the reducer does not. Both only ever
//! unfold the body ordinary δ would, so either is sound.

use super::Eval;
use crate::value::{Elim, Head, Lookup, TmClo, VNeutral, Val, ValueArena};

/// Value nodes the closedness walk visits per call before it answers
/// "open". Generous next to the literals a verdict is stated over.
const CLOSED_NODES: u32 = 1 << 14;

/// One step of the closedness walk.
enum Item<'v> {
    Clo(&'v TmClo<'v>),
    Val(&'v Val<'v>),
}

impl<'a, 'v> Eval<'a, 'v> {
    /// `n` glued to its withheld body, when `n` is a call of a withheld
    /// global whose spine has just reached its arity at closed arguments.
    /// `None` in every other case, including a call already glued.
    pub(super) fn glue_withheld(&mut self, n: &'v VNeutral<'v>) -> Option<&'v Val<'v>> {
        if n.unfold.is_some() {
            return None;
        }
        let Head::Global { var, subst } = &n.head else { return None };
        let arity = self.defs.withheld(*var)? as usize;
        let mut elims: Vec<&'v Elim<'v>> = n.spine.iter_rev().collect();
        elims.reverse();
        if !elims.iter().all(|e| e.is_application()) {
            return None;
        }
        let args: Vec<&'v TmClo<'v>> = elims
            .iter()
            .filter_map(|e| match e {
                Elim::App { arg, .. } => Some(*arg),
                _ => None,
            })
            .collect();
        // Only at the application that saturates the call: past it the
        // arguments are what they were, so an open call stays open.
        if arity == 0 || args.len() != arity {
            return None;
        }
        let mut work: Vec<Item<'v>> = subst.terms().iter().map(|v| Item::Val(*v)).collect();
        work.extend(args.iter().map(|a| Item::Clo(*a)));
        if !self.closed(work) {
            return None;
        }
        if !self.defs.fits(*var, subst.terms().len()) {
            return None;
        }
        let body = crate::rc::Rc::clone(self.defs.withheld_body_unshifted(*var)?);
        crate::withheld::note(self.defs, *var);
        let mut unfold = self.glue(*var, subst, body);
        for e in elims {
            unfold = self.arena.tm(TmClo::elim(unfold, e));
        }
        let glued = self.arena.neutral(VNeutral { head: n.head.clone(), spine: n.spine, unfold: Some(unfold) });
        Some(self.arena.val(Val::Neutral(glued)))
    }

    /// Whether every item reads no free local variable, forcing what it
    /// visits (module docs). Iterative, so a long closed list costs no
    /// native depth.
    ///
    /// The forcing is δ-transparent whatever the run's mode: the verdict
    /// is kept, as a glued or an unglued call, in values the memo shares
    /// between δ-lazy and δ-transparent readers, so it must not depend on
    /// which of them asked first (issues/value-memo-evaluation-mode.md).
    /// A δ-lazy force stops at an eliminator stuck on a glued closed
    /// computation, which the walk cannot open, and the call stayed
    /// withheld for the transparent run that read it next.
    fn closed(&mut self, work: Vec<Item<'v>>) -> bool {
        let saved = std::mem::replace(&mut self.transparent, true);
        let out = self.closed_0(work);
        self.transparent = saved;
        out
    }

    fn closed_0(&mut self, mut work: Vec<Item<'v>>) -> bool {
        let mut budget = CLOSED_NODES;
        // Values are shared graphs (a real number's closures capture the
        // same computations many times over), so each node is visited once.
        let mut seen: std::collections::HashSet<*const ()> = std::collections::HashSet::new();
        while let Some(item) = work.pop() {
            let at = match &item {
                Item::Clo(c) => *c as *const TmClo<'v> as *const (),
                Item::Val(v) => *v as *const Val<'v> as *const (),
            };
            if !seen.insert(at) {
                continue;
            }
            if budget == 0 {
                return false;
            }
            budget -= 1;
            let v = match item {
                Item::Val(v) => v,
                Item::Clo(c) => match self.force(c) {
                    Ok(v) => v,
                    Err(_) => return false,
                },
            };
            if !parts(self.arena, v, &mut work) {
                return false;
            }
        }
        true
    }
}

/// Push `v`'s parts onto the walk; `false` when `v` is open or of a form the
/// walk does not open.
fn parts<'v>(arena: &'v ValueArena<'v>, v: &'v Val<'v>, work: &mut Vec<Item<'v>>) -> bool {
    macro_rules! push {
        ($($c:expr),*) => {{ $(work.push(Item::Clo($c));)* }};
    }
    match v {
        Val::TmNat
        | Val::TmTy(_)
        | Val::TmUnit { .. }
        | Val::TmEmpty { .. }
        | Val::TmSEmpty { .. }
        | Val::Zero
        | Val::Triv { .. }
        | Val::BoxTy(_)
        | Val::BoxTm(_) => {}
        Val::TmSquash { ty, .. } => push!(ty),
        Val::TmSum { lhs, rhs, .. } => push!(lhs, rhs),
        Val::TmVec { elem, len, .. } => push!(elem, len),
        Val::TmFin { len } => push!(len),
        Val::TmId { ty, lhs, rhs, .. } | Val::TmSEq { ty, lhs, rhs, .. } => push!(ty, lhs, rhs),
        Val::Succ(p) => push!(p),
        Val::NatRun { tail, .. } => push!(tail),
        Val::BitRun(b) => push!(b.tail, b.tail_len),
        Val::Refl { tm, .. } | Val::SRefl { tm, .. } | Val::Squash { tm, .. } => push!(tm),
        Val::Pair { fst, snd, .. } => push!(fst, snd),
        Val::Inl { val, .. } | Val::Inr { val, .. } => push!(val),
        Val::Sup(s) => push!(s.label, s.children),
        Val::Supi { label, children, .. } => push!(label, children),
        Val::Supf(s) => push!(s.arity, s.label, s.children),
        // Universe and context binders bind no local variable.
        Val::ULam { body, .. } | Val::CtxLam { body, .. } | Val::TyLam { body, .. } => push!(body),
        // A term binder's body cannot be forced: its syntax decides.
        Val::Lam { body, .. } => return binder(arena, body, 1, work),
        Val::TmPi { dom, cod, .. } => return { push!(dom); binder(arena, cod, 1, work) },
        Val::TmSigma { fst, snd, .. } => return { push!(fst); binder(arena, snd, 1, work) },
        Val::TmW { shape, pos, .. } => return { push!(shape); binder(arena, pos, 1, work) },
        // An eliminator stuck on a glued scrutinee is where a δ-lazy force
        // stopped and a δ-transparent one goes on (`Eval::step_neutral`).
        // [`Eval::closed`] forces transparently, but the memo can still
        // hand it a value a lazy run forced, so the walk goes on as the
        // transparent force would: into the unfolding. Else the verdict
        // would depend on how the argument was first forced, and a call
        // judged open stays unglued in the memo for every later reader.
        Val::Neutral(VNeutral { unfold: Some(u), spine, .. }) if !spine.iter_rev().all(|e| e.is_application()) => push!(u),
        Val::Neutral(n) => match &n.head {
            Head::Var(_) | Head::BaseVar(_) | Head::Stuck(_) => return false,
            Head::BoxedGlobalTy(_) | Head::BoxedGlobalTm(_) => {}
            // A global the force left neutral: opaque, sealed, or a
            // withheld call that stayed withheld. Closed when its universe
            // substitution and its arguments are.
            Head::Global { subst, .. } => {
                work.extend(subst.terms().iter().map(|t| Item::Val(*t)));
                for e in n.spine.iter_rev() {
                    match e {
                        Elim::App { arg, .. } => work.push(Item::Clo(*arg)),
                        Elim::UApp { .. } | Elim::Fst { .. } | Elim::Snd { .. } => {}
                        _ => return false,
                    }
                }
            }
        },
        // Folds, codata and the rarer type codes are not opened: unknown
        // is open.
        _ => return false,
    }
    true
}

/// Classify a binder's body `c`, under `pending` binders of its own,
/// without forcing it: its syntax reads its own binders and the entries of
/// its environment, and those entries, which sit under no binder, go on the
/// work list to be forced like any argument. `false` when it reads a base
/// variable or is of a form the walk does not open.
fn binder<'v>(arena: &'v ValueArena<'v>, c: &'v TmClo<'v>, pending: u32, work: &mut Vec<Item<'v>>) -> bool {
    match c.view() {
        crate::value::TmCloView::Syn { env, body } => {
            // Every `u^δ` carries a substitution tail, so a tail is no sign
            // of a variable: an empty tail reads none. A `wk_g` tail
            // reads a context variable's prefix, which an elaborator's Γ
            // (based at `·`) does not have.
            let used = crate::bounds::term_local_use(body);
            (pending..used.bound).all(|i| {
                // Only a proof that the index does not occur leaves its entry
                // unforced: past the mask, or under a mask that is not exact,
                // an index is counted by the bound alone and read as used.
                if crate::bounds::provably_unused(used, i) {
                    return true;
                }
                match env.lookup(arena, i - pending) {
                    Lookup::Bound(entry) => {
                        work.push(Item::Clo(entry));
                        true
                    }
                    Lookup::Base(_) => false,
                }
            })
        }
        // A value under a binder ignores it: values are ambient.
        crate::value::TmCloView::Val(v) => {
            work.push(Item::Val(v));
            true
        }
        crate::value::TmCloView::Elim { .. } => false,
    }
}

