//! Indexed dictionary-goal construction for dispatch.
//!
//! Value indices are filled from the nearest compatible dictionary binder or
//! an explicit designation. This module owns that ladder and its refusal.

use heather_kernel::rc::Rc;

use heather_kernel::level::Level;
use heather_kernel::term::{Term, Type};
use heather_syntax::{Expr, ExprKind, OpFixity, Span, Ty, TyKind};

use super::Carrier;
use crate::inductive::Inductive;
use crate::{Cx, ElabError, Elaborator, ParamMeta, Sol, traits, zonked};
use crate::app_unify::AppUnify;
use crate::dispatch::Carriers;
use crate::traits::Classes;
use crate::inductive::Inductives;

/// A dot sugar's goal arguments: the type arguments and the value arguments.
pub(crate) type GoalArgs = (Vec<(Type, Level)>, Vec<(Term, Type, Level)>);

/// Dictionary dispatch's part of the elaborator.
pub(crate) struct Dictionaries<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for Dictionaries<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl Dictionaries<'_> {
    /// The value-slot ladder's **step 2** at a goal the dot sugars are
    /// building (`docs/language/classes/operation-indexed-classes-design.md` §5, §5.1): a
    /// binder in scope of the goal's class — or of a descendant, whose
    /// `extends` chain passes the index up unchanged — answers what the index
    /// is. Innermost first, exactly as the resolver's own scope pass.
    ///
    /// The index comes back as **surface** expressions at the goal's class, so
    /// the goal is built by the ordinary value-argument path and nothing here
    /// has to re-scope a kernel term. `None` is "no scope binder pins the
    /// slot", and its consumer refuses by name.
    pub(crate) fn scope_index(
        &self,
        cx: &Cx,
        target: &str,
        carrier: &Type,
        clvl: &Level,
    ) -> Option<Vec<Expr>> {
        // `target` is a written name or, for a class the dot sugars reached
        // through a binder's ancestors and not by name, its key.
        let tkey = self
            .key_of(target)
            .or_else(|| self.traits.class(target).map(|_| target.to_string()))?;
        for d in cx.dicts.iter_inner() {
            let Some(dkey) = self.key_of(&d.class) else {
                continue;
            };
            let Some(dinfo) = self.traits.class(&dkey) else {
                continue;
            };
            let index = if dkey == tkey {
                d.index.clone()
            } else {
                // Not this binder's class and not one of its ancestors: try the
                // next binder out rather than giving up on the scope.
                // A descendant containing two tagged fibers does not
                // determine an unqualified index. The caller will issue the
                // ordinary value-slot ambiguity diagnostic; an explicit tagged
                // projection remains available.
                let Some(anc) = self.unqualified_ancestor(dinfo, &tkey) else {
                    continue;
                };
                // The ancestor's index is written in the child's names, and
                // may be computed from them (`RelId<A>` under `Monoid<A>(op)`):
                // instantiated at this binder's carrier and index.
                traits::ancestor_index_at(dinfo, std::slice::from_ref(&d.carrier), &d.index, anc)
            };
            // The carrier has to be *this* one: a second class binder at an
            // unrelated type is not an answer.
            let Ok((dc, dlvl)) = self.elab_ty(cx, &d.carrier) else {
                continue;
            };
            if !self.conv_types(cx, &dc, carrier, clvl) || dlvl != *clvl {
                continue;
            }
            return Some(index);
        }
        None
    }

    /// The value arguments of a dot sugar's goal
    /// (`docs/language/classes/operation-indexed-classes-design.md` §5.1): empty at an
    /// unindexed class (every goal that predates this design), the scope
    /// binder's index at an indexed one, and the value-slot refusal where
    /// scope has no answer. `Ok(None)` is "this candidate cannot be built at
    /// all", which the caller skips as it always did.
    ///
    /// Answers the goal's type arguments too, because a class whose carrier
    /// is declared at a universe (`class Frame<A: Type<1>>`) takes that
    /// carrier as its record's leading *value* parameter, the way a kinded
    /// carrier is taken ([`ClassesMut::elab_class`](crate::traits::ClassesMut::elab_class)). There the carrier, a type at
    /// the declared universe, is passed as its code and the goal has no type
    /// arguments (docs/library/frame-locale-design.md §3).
    pub(crate) fn index_vargs(
        &self,
        cx: &Cx,
        key: &str,
        info: &traits::ClassInfo,
        ind: &Inductive,
        targs: &[(Type, Level)],
        subject: &str,
        span: Span,
    ) -> Result<Option<GoalArgs>, ElabError> {
        let lead = match self.universe_carrier(cx, info, targs) {
            Ok(lead) => lead,
            Err(()) => return Ok(None),
        };
        let gargs: Vec<(Type, Level)> = if lead.is_some() { Vec::new() } else { targs.to_vec() };
        if info.valparams.is_empty() {
            return Ok(Some((gargs, lead.into_iter().collect())));
        }
        let (carrier, clvl) = &targs[0];
        let Some(index) = self.scope_index(cx, key, carrier, clvl) else {
            // The carrier's head where it has one: at `Bool` the refusal lists
            // the two Bool structures and not every instance of the class.
            let head = Carriers(self).carrier_of_ty(cx, carrier, span);
            return Err(self.value_slot_refusal(info, Some(key), subject, head.as_ref(), span));
        };
        match Inductives(self).valparam_args_after(cx, ind, &gargs, lead.into_iter().collect(), &index, span) {
            Ok(v) => Ok(Some((gargs, v))),
            Err(_) => Ok(None),
        }
    }

    /// A one-parameter class declared at a universe (`<A: Type<1>>`): its
    /// carrier as the record's leading value argument, `Ok(None)` when the
    /// class's carrier is an ordinary type parameter, and `Err` when the
    /// carrier is not a type at the declared universe (no cumulativity, so
    /// that candidate cannot be built). A class over a type constructor
    /// (`Bind<M: Type → Type>`) never reaches here with a type subject.
    pub(crate) fn universe_carrier(
        &self,
        cx: &Cx,
        info: &traits::ClassInfo,
        targs: &[(Type, Level)],
    ) -> Result<Option<(Term, Type, Level)>, ()> {
        let Some(Some(kind)) = info.kinds.first() else {
            return Ok(None);
        };
        if info.kinds.len() != 1 || targs.len() != 1 {
            return Err(());
        }
        let Ok((Type::Ty(want), _)) = self.elab_ty(cx, kind) else {
            return Err(());
        };
        let (carrier, clvl) = &targs[0];
        if !want.equiv(clvl) {
            return Err(());
        }
        // A carrier read off an expression is already a code (`El ⌜T⌝`); a
        // lowered one (`Omega::Frame(…)`, a receiver's type) is quoted.
        let Some(tm) = crate::code::code_of(carrier) else {
            return Err(());
        };
        Ok(Some((tm, Type::Ty(clvl.clone()), clvl.plus(1))))
    }

    /// Fill a blocked goal's **index slots** from a dictionary in scope
    /// (`docs/language/classes/operation-indexed-classes-design.md` §5, ladder step 2).
    ///
    /// The goal's carrier is itself a scratch-world meta here, so the scope
    /// binder is chosen by class alone — innermost first, the goal's class or
    /// a descendant. That is a *proposal* and not a decision: the filled goal
    /// still has to resolve, and the answer still passes the kernel gate, so a
    /// wrong guess costs a refusal and never a wrong term.
    ///
    /// `true` when it filled at least one slot.
    /// The class a callee's written solver goal names, and its key. The
    /// goal is the callee's own spelling (`CommRingOfInt<A>(≈, +, *)` in
    /// `ring::RingExpr::eval_rel`), so where the caller's scope does not
    /// name that class it is read in the callee's module, which wrote it: a
    /// caller reaching the callee by a qualified name need not import the
    /// modules the callee's signature names
    /// (issues/linarith-rat-without-ordered-field-import.md). The caller's
    /// reading is tried first, so no call that resolved before reads
    /// differently.
    fn solver_class_ref(&self, callee: &str, goal: &Ty) -> Option<(heather_syntax::ClassRef, String)> {
        let read = |me: &Elaborator| Classes(me).class_ref_of_ty(goal).and_then(|r| me.key_of(&r.name).map(|key| (r, key)));
        if let Some(found) = read(self) {
            return Some(found);
        }
        let module = self
            .key_of(callee)
            .and_then(|k| crate::names::split_qual(&k).map(|(m, _)| m.to_string()))
            .or_else(|| crate::names::split_qual(callee).map(|(m, _)| m.to_string()))?;
        self.with_module_scope(&module, read).ok().flatten()
    }

    pub(crate) fn fill_index_from_scope(
        &self,
        cx: &Cx,
        callee: &str,
        goal: Option<&Ty>,
        params: &[ParamMeta],
        slot_param: &[usize],
        sols: &mut [Sol],
    ) -> bool {
        let Some((r, tkey)) = goal.and_then(|t| self.solver_class_ref(callee, t)) else {
            return false;
        };
        if r.index.is_empty() {
            return false;
        }
        let mut filled = false;
        for a in &r.index {
            let ExprKind::Var(nm) = &a.kind else { continue };
            let Some(pi) = params.iter().position(|p| p.name == *nm) else {
                continue;
            };
            let Some(slot) = slot_param.iter().position(|&s| s == pi) else {
                continue;
            };
            if sols[slot].solved().is_some() || matches!(sols[slot], Sol::Withheld) {
                continue;
            }
            let Some(e) = self.scope_dict_index(cx, &tkey) else {
                continue;
            };
            let Some(idx) = r.index.iter().position(|x| std::ptr::eq(x, a)) else {
                continue;
            };
            let Some(Some(e)) = e.get(idx).cloned() else {
                continue;
            };
            let Ok((t, _, _)) = self.elab_infer(cx, &e) else {
                continue;
            };
            sols[slot] = Sol::Solved(Rc::new(t));
            filled = true;
        }
        filled
    }

    /// Fill a blocked class goal's **`out` arguments**
    /// (issues/class-out-parameters.md): once every input — every parameter
    /// the class does not mark `out` — is solved, the goal's class selects at
    /// most one answer, and its `out` arguments are read off that answer by
    /// unifying the goal against its type. Scope first, as resolution orders
    /// it (a dictionary binder of the class whose inputs are these); then the
    /// registry, each instance's conclusion unified against the partially
    /// known goal ([`AppUnify::conclusion_against_partial`]) and kept when
    /// that fixes all of the instance's parameters. Two registry answers that differ
    /// fill nothing: coherence keeps that from happening at a key, and a
    /// guess would be a priority.
    ///
    /// Only the `out` slots are learned here; the obligation itself is still
    /// solved by ordinary resolution at the now-closed goal, so the answer
    /// passes the same search and kernel check every other goal does.
    /// `true` when a slot was filled.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fill_out_params(
        &self,
        cx: &Cx,
        callee: &str,
        goal: Option<&Ty>,
        params: &[ParamMeta],
        slot_param: &[usize],
        dom: &Type,
        dom_level: &Level,
        sols: &mut [Sol],
        meta_doms: &[Type],
        n: u32,
        span: Span,
    ) -> bool {
        let Some((r, key)) = goal.and_then(|t| self.solver_class_ref(callee, t)) else {
            return false;
        };
        let Some(info) = self.traits.class(&key).cloned() else {
            return false;
        };
        if !info.has_outs() || r.args.len() != info.params.len() {
            return false;
        }
        let Some(ind) = self.types.inductive(&key).cloned() else {
            return false;
        };
        // The inputs, read off the goal as the callee wrote it: each is one of
        // the callee's own type parameters, and this call must have solved
        // its slot. (A written input that is not a bare parameter is not
        // read here: the goal waits, as it did before `out` existed.)
        for (i, a) in r.args.iter().enumerate() {
            if !info.is_input(i) {
                continue;
            }
            let TyKind::Named { name, args } = &a.kind else {
                return false;
            };
            if !args.is_empty() {
                return false;
            }
            let Some(pi) = params.iter().position(|p| p.name == *name) else {
                return false;
            };
            let Some(slot) = slot_param.iter().position(|&s| s == pi) else {
                return false;
            };
            if sols[slot].solved().is_none() {
                return false;
            }
        }
        // The goal against one candidate answer's type: the trial's slots
        // when it closes and converts. Inputs are solved already, so what
        // the unifier can learn here is the `out` arguments.
        let fits = |answer: &Type, sols: &[Sol]| -> Option<Vec<Sol>> {
            let mut trial = sols.to_vec();
            if AppUnify(self).unify_root(cx, dom, answer, n, &mut trial, meta_doms, span) {
                return None;
            }
            let got = zonked(dom, n, &trial)?;
            self.conv_types(cx, &got, answer, dom_level).then_some(trial)
        };
        let changed = |trial: &[Sol], sols: &[Sol]| {
            trial.iter().zip(sols).any(|(t, s)| t.solved().is_some() && s.solved().is_none())
        };
        // 1. Scope, innermost first.
        for pos in (0..cx.names.len()).rev() {
            let (_, ty, l) = self.local(cx, pos);
            if l != *dom_level {
                continue;
            }
            if !self.tag_of(&ty).is_some_and(|t| t.tag == ind.tag) {
                continue;
            }
            if let Some(trial) = fits(&ty, sols) {
                if !changed(&trial, sols) {
                    return false;
                }
                sols.clone_from_slice(&trial);
                return true;
            }
        }
        // 2. The registry: the instances whose conclusion the inputs select.
        let mut found: Option<(String, Type, Vec<Sol>)> = None;
        for (_, g, _, _) in self.visible_candidates(&key, None) {
            let Some(answer) = AppUnify(self).conclusion_against_partial(cx, &g, dom, n, sols, span) else {
                continue;
            };
            let Some(trial) = fits(&answer, sols) else {
                continue;
            };
            match &found {
                None => found = Some((g, answer, trial)),
                Some((_, prev, _)) if self.conv_types(cx, prev, &answer, dom_level) => {}
                Some(_) => return false,
            }
        }
        match found {
            Some((g, _, trial)) if changed(&trial, sols) => {
                self.record_import_instance(&g, &key);
                sols.clone_from_slice(&trial);
                true
            }
            _ => false,
        }
    }

    /// The goal `C<…>` of a class at `args`, where a `None` argument is a
    /// fresh slot: a type in a scratch world of `m` slots (the number of
    /// `None`s, numbered left to right and innermost, as an application's
    /// implicits are), with its class level. Built by lowering the class at
    /// fresh locals and turning those locals into the slots, so the goal has
    /// the spelling an ordinary lowering gives it. A plain class parameter
    /// lives at `Type<0>` (a kinded class is refused before this is asked),
    /// so each slot is a code of that universe.
    ///
    /// What a class's **`out` parameters** are matched through
    /// (issues/class-out-parameters.md): receiver dispatch fills the carrier
    /// alone, and the coherence check an instance's inputs.
    pub(crate) fn partial_class_goal(
        &self,
        cx: &Cx,
        ind: &Inductive,
        args: &[Option<(Type, Level)>],
        span: Span,
    ) -> Option<(Type, u32, Level)> {
        use heather_kernel::term::{GlobalVar, LocalSubst, LocalVar};
        let m = args.iter().filter(|a| a.is_none()).count() as u32;
        let mut open = cx.clone();
        for j in 0..m {
            open.push(format!("#out{j}"), Type::Ty(Level::Zero), Level::constant(1));
        }
        let mut j = 0u32;
        let targs: Vec<(Type, Level)> = args
            .iter()
            .map(|a| match a {
                Some((t, l)) => (t.shift_local(m), l.clone()),
                None => {
                    j += 1;
                    (Type::El { level: Level::Zero, tm: Rc::new(Term::Var(LocalVar(m - j))) }, Level::Zero)
                }
            })
            .collect();
        let (goal, glvl) = self.lower_instance(&open, ind, &targs, &[], span).ok()?;
        let mut subst = LocalSubst::id(&cx.gamma);
        for j in 0..m {
            subst = subst.extended(Rc::new(Term::GlobalTm { var: GlobalVar::index(j), subst: LocalSubst::id(&cx.gamma) }));
        }
        Some((goal.shift_global(m).apply_local(&subst), m, glvl))
    }

    /// Fill a blocked goal's **index slots** from the designation table —
    /// the value-slot ladder's step 3
    /// (`docs/language/classes/operation-indexed-classes-design.md` §5, built in
    /// `docs/language/classes/operators-onto-classes-design.md` §5).
    ///
    /// This is what makes `sum_all(ns)` work at a caller who names no
    /// operation: `sum_all`'s constraint was written `<A: Monoid(+)>`, so its
    /// index binder carries the symbol `+`, the carrier is already pinned to
    /// `Nat` by the argument, and the table says `+` at `Nat` is `add`. The
    /// source is **named in the callee's signature** — this is not a search
    /// over instances and not a default: with no `(+)` written there is
    /// nothing here to consult.
    ///
    /// `true` when it filled at least one slot.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fill_index_from_designation(
        &self,
        cx: &Cx,
        callee: &str,
        goal: Option<&Ty>,
        params: &[ParamMeta],
        slot_param: &[usize],
        sols: &mut [Sol],
        meta_doms: &[Type],
        n: u32,
        applied: Option<&Term>,
        span: Span,
    ) -> bool {
        let Some((r, _)) = goal.and_then(|t| self.solver_class_ref(callee, t)) else {
            return false;
        };
        if r.index.is_empty() {
            return false;
        }
        // Only a slot the callee designated is fillable, so decide that before
        // paying for the carrier.
        if !r.index.iter().any(|a| match &a.kind {
            ExprKind::Var(n) => traits::op_index_symbol(n).is_some(),
            _ => false,
        }) {
            return false;
        }
        let Some(head) = self.goal_carrier_head(cx, r.args.first(), params, slot_param, sols, n, applied, span)
        else {
            return false;
        };
        let mut filled = false;
        for a in &r.index {
            let ExprKind::Var(nm) = &a.kind else { continue };
            let Some(sym) = traits::op_index_symbol(nm) else {
                continue;
            };
            let Some(pi) = params.iter().position(|p| p.name == *nm) else {
                continue;
            };
            let Some(slot) = slot_param.iter().position(|&s| s == pi) else {
                continue;
            };
            if sols[slot].solved().is_some() || matches!(sols[slot], Sol::Withheld) {
                continue;
            }
            let Some(op) = self.designated_for_use(sym, OpFixity::Infix, &head.key) else {
                continue;
            };
            // **Checked** against the slot's own domain, not inferred: the
            // designated operation is emitted bare (§3.2), so a generic one
            // — `append` at `List<B>` — has an element type that only the
            // domain can pin. The domain is the index binder's declared type
            // at the carrier this call solved, which is meta-free exactly
            // when the carrier is, and a failure here is a rung that did not
            // fire rather than an error.
            let Some(dom) = meta_doms.get(slot).and_then(|d| zonked(d, n, sols)) else {
                continue;
            };
            let e = Expr {
                kind: ExprKind::Var(op),
                span,
            };
            let Ok(t) = self.elab_check(cx, &e, &dom, &Level::Zero) else {
                continue;
            };
            sols[slot] = Sol::Solved(Rc::new(t));
            filled = true;
        }
        filled
    }

    /// The head of a blocked goal's carrier, where the goal's *written* carrier
    /// is one of the callee's own type parameters and that parameter has
    /// already been solved. The one thing step 3 needs that scope's step 2 did
    /// not: a designation is keyed on the carrier, so the carrier has to be
    /// known before the table can be asked.
    ///
    /// A solved type-parameter slot holds the carrier's **code**, so `El` of it
    /// is the type and the kernel's own `El ⌜T⌝ ⇝ T` does the decoding — no
    /// second decoder, and nothing to drift. A carrier given as an explicit
    /// type argument (`le_of_lt<Rat>(…)`) has no slot: its code is read off
    /// `applied`, the call's spine up to the goal, in the scratch world.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn goal_carrier_head(
        &self,
        cx: &Cx,
        carrier: Option<&Ty>,
        params: &[ParamMeta],
        slot_param: &[usize],
        sols: &[Sol],
        n: u32,
        applied: Option<&Term>,
        span: Span,
    ) -> Option<Carrier> {
        let TyKind::Named { name, args } = &carrier?.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        // A carrier written concretely in the signature needs no lookup — but
        // it does need resolving, since the name is a *spelling* the callee's
        // module wrote and the table is keyed on declarations.
        if !params.iter().any(|p| p.name == *name) {
            return Carriers(self).names_a_type(name).then(|| Carrier {
                written: name.clone(),
                key: self.carrier_key(name),
            });
        }
        let pi = params.iter().position(|p| p.name == *name)?;
        let code = match slot_param.iter().position(|&s| s == pi) {
            Some(slot) => Rc::clone(sols[slot].solved()?),
            None => {
                let mut spine = Vec::new();
                let mut head = applied?;
                while let Some((fun, arg)) = crate::spelling::app_of(head) {
                    spine.push(&**arg);
                    head = fun;
                }
                spine.reverse();
                Rc::new(crate::unification::zonked_tm(spine.get(pi)?, n, sols)?)
            }
        };
        let ty = Type::El {
            level: Level::Zero,
            tm: code,
        };
        Carriers(self).carrier_of_ty(cx, &ty, span)
    }

    /// The ancestor of `dinfo` at class `tkey` that an **unqualified**
    /// request means: the only one, or, where the class has several fibers
    /// of it, the one inherited untagged — its fields are the dictionary's
    /// own flat fields, and a tagged fiber is reached through its tag.
    /// `None` where there is none, or only tagged fibers to choose among.
    fn unqualified_ancestor<'a>(
        &self,
        dinfo: &'a traits::ClassInfo,
        tkey: &str,
    ) -> Option<&'a heather_syntax::ClassRef> {
        let matching: Vec<&heather_syntax::ClassRef> = dinfo
            .ancestors
            .iter()
            .filter(|r| self.key_of(&r.name).as_deref() == Some(tkey))
            .collect();
        if let [one] = matching.as_slice() {
            return Some(one);
        }
        let mut flat = matching.into_iter().filter(|r| r.path.is_empty());
        match (flat.next(), flat.next()) {
            (Some(one), None) => Some(one),
            _ => None,
        }
    }

    /// The innermost dictionary in scope whose class is `tkey` or a descendant
    /// of it, with its index expressed **at that class**.
    ///
    /// A **merged** class (constraints sharing symbols at one carrier,
    /// issues/constraints-sharing-indices.md) has no dictionary of its own in
    /// a scope that holds its parents' — a section's `K: OrderedField(…)`
    /// beside the `CommRingOfInt` a tactic put in scope — so its index is
    /// read off theirs, each slot from the first parent that fills it.
    pub(crate) fn scope_dict_index(&self, cx: &Cx, tkey: &str) -> Option<Vec<Option<Expr>>> {
        let own = self.scope_dict_index_own(cx, tkey);
        if own.is_some() {
            return own;
        }
        let class = self.traits.class(tkey)?;
        if !class.name.contains('+') {
            return None;
        }
        let parts: Vec<&str> = class.name.split('+').collect();
        let bare = |n: &str| n.rsplit("::").next().unwrap_or(n).to_string();
        let mut out: Vec<Option<Expr>> = vec![None; class.valparams.len()];
        for a in class.ancestors.iter().filter(|a| a.path.is_empty() && parts.contains(&bare(&a.name).as_str())) {
            let Some(akey) = self.key_of(&a.name) else { continue };
            let Some(got) = self.scope_dict_index_own(cx, &akey) else { continue };
            for (e, g) in a.index.iter().zip(got) {
                let ExprKind::Var(nm) = &e.kind else { continue };
                let Some(at) = class.valparams.iter().position(|v| v.name == *nm) else { continue };
                if out[at].is_none() {
                    out[at] = g;
                }
            }
        }
        out.iter().any(Option::is_some).then_some(out)
    }

    fn scope_dict_index_own(&self, cx: &Cx, tkey: &str) -> Option<Vec<Option<Expr>>> {
        for d in cx.dicts.iter_inner() {
            let Some(dkey) = self.key_of(&d.class) else {
                continue;
            };
            let Some(dinfo) = self.traits.class(&dkey) else {
                continue;
            };
            if dkey == tkey {
                return Some(d.index.iter().cloned().map(Some).collect());
            }
            let at_binder = |anc: &heather_syntax::ClassRef| -> Vec<Expr> {
                traits::ancestor_index_at(dinfo, std::slice::from_ref(&d.carrier), &d.index, anc)
            };
            let fibers: Vec<Vec<Expr>> = dinfo
                .ancestors
                .iter()
                .filter(|r| self.key_of(&r.name).as_deref() == Some(tkey))
                .map(at_binder)
                .collect();
            let Some((first, rest)) = fibers.split_first() else {
                continue;
            };
            // Several fibers of the class propose only the slots they agree
            // on: a semiring's two monoids share their relation and differ in
            // their operation, so `≈` is filled and the operation is left to
            // the call's own argument.
            return Some(
                first
                    .iter()
                    .enumerate()
                    .map(|(i, e)| {
                        let spelled = traits::render_expr(e);
                        rest.iter()
                            .all(|f| f.get(i).is_some_and(|g| traits::render_expr(g) == spelled))
                            .then(|| e.clone())
                    })
                    .collect(),
            );
        }
        None
    }

    /// `d.op` — the index of a named dictionary in scope, as the expression
    /// its binder was written at (§5.2). `None` for every name that is not a
    /// dictionary binder and every `.f` that is not one of its class's
    /// indices, so an ordinary field projection is untouched.
    pub(crate) fn index_of_dict(&self, cx: &Cx, dict: &str, name: &str) -> Option<Expr> {
        let d = cx.dicts.iter_inner().find(|d| d.name == dict)?;
        let info = Classes(self).lookup_class(&d.class)?;
        let k = info.valparams.iter().position(|p| p.name == name)?;
        d.index.get(k).cloned()
    }

    /// `owner` itself when this scope can name it; otherwise the nameable
    /// class that reaches it as an ancestor and has no nameable ancestor
    /// that also does — `Semigroup` for `Associative`, `Monoid` for
    /// `MonoidRel` — first by key. `None` when nothing nameable reaches it.
    fn nearest_nameable_descendant(&self, owner: &str) -> Option<(String, heather_kernel::rc::Rc<traits::ClassInfo>)> {
        let nameable = |key: &str, info: &traits::ClassInfo| self.key_of(&info.name).as_deref() == Some(key);
        if let Some(info) = self.traits.class(owner)
            && nameable(owner, info)
        {
            return None;
        }
        let reaches = |info: &traits::ClassInfo, target: &str| {
            info.ancestors.iter().any(|a| self.key_of(&a.name).as_deref() == Some(target))
        };
        let mut found: Vec<(String, heather_kernel::rc::Rc<traits::ClassInfo>)> = self
            .traits
            .classes_iter()
            .filter(|(key, info)| nameable(key, info) && reaches(info, owner))
            .map(|(key, info)| (key.clone(), heather_kernel::rc::Rc::clone(info)))
            .collect();
        let keys: Vec<String> = found.iter().map(|(k, _)| k.clone()).collect();
        found.retain(|(key, info)| !keys.iter().any(|other| other != key && reaches(info, other)));
        found.sort_by(|a, b| a.0.cmp(&b.0));
        found.into_iter().next()
    }

    /// The value-slot refusal (`docs/language/classes/operation-indexed-classes-design.md` §5,
    /// §11): the slot, the class, and **every registered instance that would
    /// answer**, as data. This is the diagnostic the whole design leans on —
    /// at `Bool` it names both monoids with their indices, which is what makes
    /// refusing better than nominating.
    pub(crate) fn value_slot_refusal(
        &self,
        class: &traits::ClassInfo,
        key: Option<&str>,
        subject: &str,
        head: Option<&Carrier>,
        span: Span,
    ) -> ElabError {
        let Some(owner) = self.key_of(&class.name).or_else(|| key.map(str::to_string)) else {
            return ElabError::Elab {
                msg: format!("`{}` is not in scope", class.name),
                span,
            };
        };
        // A member whose owner the client cannot name (`assoc`, owned by
        // `algebra_rel`'s `Associative`, read under `algebra`'s `Semigroup`)
        // is reported at the nearest classes the client can name that reach
        // it: those are the dictionaries the reader can write.
        let (ckey, class) = match self.nearest_nameable_descendant(&owner) {
            Some(found) => found,
            None => (owner, heather_kernel::rc::Rc::new(class.clone())),
        };
        let class = &*class;
        // Both registries key the carrier by its *resolved* declaration
        // (docs/elaborator/instance-resolved-key-design.md §3), and the carrier read off
        // the lowered type carries that key beside its spelling, so this
        // filter and the designation lookup below use the same string the
        // declarations registered.
        let hkey = head.map(|h| h.key.clone());
        let listed: Vec<String> = self
            .traits
            .instances_answering_visible(&ckey, hkey.as_deref(), |owner, vis| {
                self.instance_visible_in_active_scope(owner, vis)
            })
            .into_iter()
            .map(|written| format!("`{written}`"))
            .collect();
        let slots = class
            .valparams
            .iter()
            .map(|p| format!("`{}`", p.name))
            .collect::<Vec<_>>()
            .join(", ");
        // The designations at this carrier, where it has any
        // (docs/language/classes/operators-onto-classes-design.md §6, §7). This is §11's polish
        // and it is the difference between a refusal reading as principled and
        // as obtuse: a designation cannot *fill* this slot — the dot sugar
        // names no symbol, and choosing among the symbols at a carrier would
        // be the nomination this whole design deletes — but naming the ones
        // that exist tells the reader, in one line, the binder that works.
        let desig = head
            .map(|h| Classes(self).designations_at(&h.key))
            .unwrap_or_default();
        let fix = if desig.is_empty() {
            String::new()
        } else {
            format!(
                " Here {}: take the class as a constraint that names the symbol \
                 (`<A: {}({})>`), which is the spelling that pins the slot.",
                desig
                    .iter()
                    .map(|(s, op)| format!("`{s}` designates `{op}`"))
                    .collect::<Vec<_>>()
                    .join(" and "),
                class.name,
                desig[0].0
            )
        };
        ElabError::Elab {
            msg: format!(
                "the index {slots} of `{}` at `{subject}` is not pinned here: a value slot \
                 is filled by unification, by a binder in scope of the goal's class, or by \
                 a designation the binder names — and never by search, so nothing \
                 nominates and nothing guesses. Registered: {}.{fix} Write the dictionary \
                 you meant (`{subject}::{}(⟨index⟩).⟨field⟩`) or take the class as a \
                 constraint",
                class.name,
                if listed.is_empty() {
                    "no instances".into()
                } else {
                    listed.join(", ")
                },
                class.name
            ),
            span,
        }
    }
}
