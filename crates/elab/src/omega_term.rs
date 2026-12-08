//! Direct kernel [`Term`] emission for `omega` linear-arithmetic certificates.
//!
//! Instead of formatting normalized rows, atoms, and derivation DAGs into
//! Heather source text, reparsing them, and running full surface elaboration on
//! every lemma call, this module constructs the kernel terms directly:
//! - closed library lemmas (`omega::*`, `int::Int::*`, `nat::Nat::*`) become
//!   [`Term::GlobalTm`] applied via [`Term::AppAt`],
//! - `Int` (`OfNat`, `NegSucc`) and `List<Int>` (`Nil`, `Cons`) constructors
//!   are instantiated in O(1) from tiny closed templates elaborated once per
//!   session and cached on [`crate::lifetimes::Memos`],
//! - derivation-DAG sharing is preserved directly by [`Rc<Term>`] pointer
//!   identity, which the kernel's `tm_infer_memo` deduplicates automatically.

use std::collections::HashMap;

use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::subst::{global_var_bound_tm, global_var_bound_ty};
use heather_kernel::term::{GlobalVar, LocalSubst, LocalVar, Numeral, SubstTail, Term, Type};
use heather_syntax::{Item, parse_file};

use crate::omega::{Coeffs, Z};
use crate::{Cx, Declarations, Elaborator, goals};

/// Sentinel error returned when allocating a transparent slot for `__omega_atoms`
/// requests a declaration restart.
pub(crate) const OMEGA_ATOMS_RESTART: &str =
    "internal: restarting declaration to reserve a slot for `omega`'s atoms";

/// Canonical list of tracked reconstruction lemmas reported in
/// [`crate::omega_cert::OmegaReport::used_lemmas`].
pub(crate) const RECONSTRUCTION_CANDIDATES: &[&str] = &[
    "int::Int::cong_ofnat",
    "int::Int::le_trans",
    "int::Int::negsucc_lt_of_lt",
    "int::Int::negsucc_lt_ofnat",
    "int::Int::not_lt_of_ge",
    "int::Int::zero_le_ofNat",
    "omega::atom_nonnegative",
    "omega::divide_lower",
    "omega::divide_upper",
    "omega::div_lower",
    "omega::div_lower_nonzero",
    "omega::div_upper",
    "omega::div_upper_nonzero",
    "omega::eq_of_bounds",
    "omega::exact_combo",
    "omega::impossible_constant_lower",
    "omega::impossible_constant_upper",
    "omega::lower_combo",
    "omega::lower_neg_combo",
    "omega::lower_of_eq",
    "omega::lower_to_negated_upper",
    "omega::normalize_mod",
    "omega::normalize_div_zero",
    "omega::normalize_mod_zero",
    "omega::nat_div_lower",
    "omega::nat_div_upper",
    "omega::nat_diseq_elim",
    "omega::normalize_nat_mod",
    "omega::normalize_nat_div_zero",
    "omega::normalize_nat_mod_zero",
    "omega::lower_upper_combo",
    "omega::nat_le_of_not_lt",
    "omega::nat_le_to_int",
    "omega::nat_lt_of_not_le",
    "omega::nat_lt_to_int",
    "omega::normalize_add",
    "omega::normalize_atom",
    "omega::normalize_const",
    "omega::normalize_nat_add",
    "omega::normalize_nat_scale_left",
    "omega::normalize_nat_scale_right",
    "omega::normalize_neg",
    "omega::normalize_scale",
    "omega::normalize_scale_right",
    "omega::normalized_eq_value",
    "omega::normalized_le_upper",
    "omega::normalized_ne_value",
    "omega::upper_combo",
    "omega::upper_neg_combo",
    "omega::upper_lower_combo",
    "omega::upper_lower_lower_combo",
    "omega::lower_upper_upper_combo",
    "omega::upper_of_eq",
    "omega::upper_to_negated_lower",
    "omega::below_succ",
    "omega::cut_constant_diseq",
    "omega::cut_constant_dvd",
    "omega::cut_constant_upper",
    "omega::cut_cooper_left",
    "omega::cut_cooper_right",
    "omega::cut_diseq",
    "omega::cut_dvd_combo",
    "omega::cut_dvd_drop",
    "omega::cut_dvd_one",
    "omega::cut_resolve",
];

/// Closed constructor templates for `int::Int` and `list::List<int::Int>`,
/// elaborated once in `Cx::empty()` and cached on [`crate::lifetimes::Memos`].
pub(crate) struct OmegaTemplates {
    pub(crate) int_ty: Rc<Type>,
    pub(crate) int_lvl: Level,
    pub(crate) list_int_ty: Rc<Type>,
    pub(crate) list_int_lvl: Level,
    /// Body of `λ (n: nat::Nat) => int::OfNat(n)` (`Var(0)` is `n`).
    of_nat_body: Rc<Term>,
    /// Body of `λ (n: nat::Nat) => int::NegSucc(n)` (`Var(0)` is `n`).
    neg_succ_body: Rc<Term>,
    /// Closed `list::Nil` at `list::List<int::Int>`.
    nil_int: Rc<Term>,
    /// Body of `λ (h: int::Int) (t: list::List<int::Int>) => list::Cons(h, t)`
    /// (`Var(1)` is `h`, `Var(0)` is `t`).
    cons_int_body: Rc<Term>,
    /// Direct dependencies recorded while elaborating the templates.
    deps: Vec<String>,
}

impl OmegaTemplates {
    pub(crate) fn get(elab: &Elaborator) -> Option<Rc<Self>> {
        if !elab.emits_at_forms() {
            return None;
        }
        if let Some(cached) = elab.memos.omega_templates.borrow().as_ref() {
            return Some(Rc::clone(cached));
        }
        match Self::build(elab) {
            Ok(built) => {
                let built = Rc::new(built);
                *elab.memos.omega_templates.borrow_mut() = Some(Rc::clone(&built));
                Some(built)
            }
            Err(_) => None,
        }
    }

    fn build(elab: &Elaborator) -> Result<Self, String> {
        let parse_decl = |src: &str| -> Result<_, String> {
            let mut file = parse_file(src).map_err(|e| format!("parse `{src}`: {}", e.msg))?;
            let Some(Item::Decl(decl)) = file.items.pop() else {
                return Err(format!("not a decl: `{src}`"));
            };
            Ok((decl.result, *decl.body.result))
        };
        let (int_ty_ast, _) = parse_decl("theorem __ot(): int::Int { int::OfNat(0) }")?;
        let (list_ty_ast, nil_ast) =
            parse_decl("theorem __ot(): list::List<int::Int> { list::Nil }")?;
        let (nat_to_int_ast, of_nat_ast) =
            parse_decl("theorem __ot(): Nat → int::Int { λ (n: Nat) => int::OfNat(n) }")?;
        let (_, neg_succ_ast) =
            parse_decl("theorem __ot(): Nat → int::Int { λ (n: Nat) => int::NegSucc(n) }")?;
        let (cons_ty_ast, cons_ast) = parse_decl(
            "theorem __ot(): int::Int → list::List<int::Int> → list::List<int::Int> { λ (h: int::Int) => λ (t: list::List<int::Int>) => list::Cons(h, t) }",
        )?;

        elab.probe(|| {
            elab.generated_scope(|me| {
                let cx = Cx::empty();
                let dep_mark = me.attempt.direct_dependencies.borrow().mark();
                let (int_ty, int_lvl) = me.elab_ty(&cx, &int_ty_ast).map_err(|e| format!("int_ty: {e:?}"))?;
                let (list_int_ty, list_int_lvl) = me.elab_ty(&cx, &list_ty_ast).map_err(|e| format!("list_ty: {e:?}"))?;
                let (nat_to_int_ty, nat_to_int_lvl) = me.elab_ty(&cx, &nat_to_int_ast).map_err(|e| format!("nat_to_int_ty: {e:?}"))?;
                let (cons_ty, cons_lvl) = me.elab_ty(&cx, &cons_ty_ast).map_err(|e| format!("cons_ty: {e:?}"))?;

                let of_nat_lam = me.elab_check(&cx, &of_nat_ast, &nat_to_int_ty, &nat_to_int_lvl).map_err(|e| format!("of_nat: {e:?}"))?;
                let Term::Lam { body: of_nat_body, .. } = of_nat_lam else {
                    return Err("of_nat not Lam".into());
                };
                let neg_succ_lam = me.elab_check(&cx, &neg_succ_ast, &nat_to_int_ty, &nat_to_int_lvl).map_err(|e| format!("neg_succ: {e:?}"))?;
                let Term::Lam { body: neg_succ_body, .. } = neg_succ_lam else {
                    return Err("neg_succ not Lam".into());
                };
                let nil_int = Rc::new(me.elab_check(&cx, &nil_ast, &list_int_ty, &list_int_lvl).map_err(|e| format!("nil: {e:?}"))?);
                let cons_lam = me.elab_check(&cx, &cons_ast, &cons_ty, &cons_lvl).map_err(|e| format!("cons: {e:?}"))?;
                let Term::Lam { body: cons_inner, .. } = cons_lam else {
                    return Err("cons not Lam".into());
                };
                let Term::Lam { body: cons_int_body, .. } = &*cons_inner else {
                    return Err("cons inner not Lam".into());
                };
                let cons_int_body = Rc::clone(cons_int_body);

                let int_ty = Rc::new(int_ty);
                let list_int_ty = Rc::new(list_int_ty);

                // Ensure no declaration-local goal slots leaked into cached templates.
                if global_var_bound_ty(&int_ty) != 0
                    || global_var_bound_ty(&list_int_ty) != 0
                    || global_var_bound_tm(&of_nat_body) != 0
                    || global_var_bound_tm(&neg_succ_body) != 0
                    || global_var_bound_tm(&nil_int) != 0
                    || global_var_bound_tm(&cons_int_body) != 0
                {
                    return Err("goal var leaked into template".into());
                }
                // Verify our lightweight O(1) template substituter supports every node.
                let dummy = Rc::new(Term::Zero);
                subst_template(&of_nat_body, &[&dummy]).map_err(|()| format!("subst of_nat: {of_nat_body:?}"))?;
                subst_template(&neg_succ_body, &[&dummy]).map_err(|()| format!("subst neg_succ: {neg_succ_body:?}"))?;
                subst_template(&cons_int_body, &[&dummy, &dummy]).map_err(|()| format!("subst cons: {cons_int_body:?}"))?;

                let deps = me.attempt.direct_dependencies.borrow().since(dep_mark);
                Ok(Self {
                    int_ty,
                    int_lvl,
                    list_int_ty,
                    list_int_lvl,
                    of_nat_body,
                    neg_succ_body,
                    nil_int,
                    cons_int_body,
                    deps,
                })
            })
        })
    }

    pub(crate) fn nat_lit(&self, value: Z) -> Rc<Term> {
        debug_assert!(value >= 0, "natural literal must be nonnegative");
        if value == 0 {
            Rc::new(Term::Zero)
        } else {
            Rc::new(Term::NatLit(Numeral::from_u128(value as u128)))
        }
    }

    pub(crate) fn of_nat(&self, nat_tm: &Rc<Term>) -> Rc<Term> {
        subst_template(&self.of_nat_body, &[nat_tm])
            .expect("validated OfNat template")
    }

    pub(crate) fn neg_succ(&self, nat_tm: &Rc<Term>) -> Rc<Term> {
        subst_template(&self.neg_succ_body, &[nat_tm])
            .expect("validated NegSucc template")
    }

    pub(crate) fn int_lit(&self, value: Z) -> Rc<Term> {
        if value >= 0 {
            let n = self.nat_lit(value);
            self.of_nat(&n)
        } else {
            let payload = value.checked_neg().unwrap_or(Z::MAX) - 1;
            let n = self.nat_lit(payload);
            self.neg_succ(&n)
        }
    }

    pub(crate) fn nil(&self) -> Rc<Term> {
        Rc::clone(&self.nil_int)
    }

    pub(crate) fn cons(&self, head: &Rc<Term>, tail: &Rc<Term>) -> Rc<Term> {
        // Innermost binder (`Var(0)`) is `tail`; outer binder (`Var(1)`) is `head`.
        subst_template(&self.cons_int_body, &[tail, head])
            .expect("validated Cons template")
    }

    pub(crate) fn int_list(&self, items: &[Rc<Term>]) -> Rc<Term> {
        let mut acc = self.nil();
        for item in items.iter().rev() {
            acc = self.cons(item, &acc);
        }
        acc
    }

    pub(crate) fn coeffs_list(&self, coeffs: &Coeffs, atom_count: usize) -> Rc<Term> {
        let values = coeffs.as_slice();
        let len = atom_count.max(values.len());
        let mut acc = self.nil();
        for index in (0..len).rev() {
            let v = values.get(index).copied().unwrap_or(0);
            let elem = self.int_lit(v);
            acc = self.cons(&elem, &acc);
        }
        acc
    }

    pub(crate) fn list_refl(&self, tm: &Rc<Term>) -> Rc<Term> {
        Rc::new(Term::Refl {
            level: self.list_int_lvl.clone(),
            ty: Rc::clone(&self.list_int_ty),
            tm: Rc::clone(tm),
        })
    }
}

/// Instantiate a tiny constructor template where `args[i]` replaces `Term::Var(LocalVar(i))`.
/// Never descends into type annotations (`shape`, `arity`, `ty`) or into substituted arguments.
fn subst_template(tmpl: &Rc<Term>, args: &[&Rc<Term>]) -> Result<Rc<Term>, ()> {
    match &**tmpl {
        Term::Var(LocalVar(i)) => {
            let idx = *i as usize;
            args.get(idx).map(|a| Rc::clone(*a)).ok_or(())
        }
        Term::Triv { .. }
        | Term::Zero
        | Term::NatLit(_)
        | Term::GlobalTm { .. } => Ok(Rc::clone(tmpl)),
        Term::SRefl { level, ty, tm } => Ok(Rc::new(Term::SRefl {
            level: level.clone(),
            ty: Rc::clone(ty),
            tm: subst_template(tm, args)?,
        })),
        Term::Refl { level, ty, tm } => Ok(Rc::new(Term::Refl {
            level: level.clone(),
            ty: Rc::clone(ty),
            tm: subst_template(tm, args)?,
        })),
        Term::InlAt { ty, val } => Ok(Rc::new(Term::InlAt {
            ty: ty.clone(),
            val: subst_template(val, args)?,
        })),
        Term::InrAt { ty, val } => Ok(Rc::new(Term::InrAt {
            ty: ty.clone(),
            val: subst_template(val, args)?,
        })),
        Term::Inl { lhs_level, rhs_level, lhs, rhs, val } => Ok(Rc::new(Term::Inl {
            lhs_level: lhs_level.clone(),
            rhs_level: rhs_level.clone(),
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
            val: subst_template(val, args)?,
        })),
        Term::Inr { lhs_level, rhs_level, lhs, rhs, val } => Ok(Rc::new(Term::Inr {
            lhs_level: lhs_level.clone(),
            rhs_level: rhs_level.clone(),
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
            val: subst_template(val, args)?,
        })),
        Term::PairAt { ty, fst, snd } => Ok(Rc::new(Term::PairAt {
            ty: ty.clone(),
            fst: subst_template(fst, args)?,
            snd: subst_template(snd, args)?,
        })),
        Term::Pair { fst_level, snd_level, fst_ty, snd_ty, fst, snd } => Ok(Rc::new(Term::Pair {
            fst_level: fst_level.clone(),
            snd_level: snd_level.clone(),
            fst_ty: Rc::clone(fst_ty),
            snd_ty: Rc::clone(snd_ty),
            fst: subst_template(fst, args)?,
            snd: subst_template(snd, args)?,
        })),
        Term::Supf { level, shape, arity, label, children } => Ok(Rc::new(Term::Supf {
            level: level.clone(),
            shape: Rc::clone(shape),
            arity: Rc::clone(arity),
            label: subst_template(label, args)?,
            children: subst_template(children, args)?,
        })),
        Term::VecItems { level, elem, items, from } => {
            let new_items = items
                .iter()
                .map(|e| subst_template(e, args))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Rc::new(Term::VecItems {
                level: level.clone(),
                elem: Rc::clone(elem),
                items: new_items.into(),
                from: *from,
            }))
        }
        Term::AppAt { fun, arg } => Ok(Rc::new(Term::AppAt {
            fun: subst_template(fun, args)?,
            arg: subst_template(arg, args)?,
        })),
        _ => Err(()),
    }
}

/// Resolve a closed library constant into a [`Term::GlobalTm`] without touching
/// `OmegaTermBuilder` state (used for building quotient atom terms during reflection).
pub(crate) fn global_const_term(elab: &Elaborator, name: &str) -> Option<Rc<Term>> {
    let key = elab.key_of(name)?;
    let info = elab.names.global(&key)?;
    elab.attempt.direct_dependencies.borrow_mut().insert(key);
    Some(Rc::new(Term::GlobalTm {
        var: GlobalVar::constant(info.abs),
        subst: LocalSubst {
            tail: SubstTail::Empty,
            terms: vec![],
        },
    }))
}

/// Direct kernel [`Term`] builder for one `omega` certificate.
pub(crate) struct OmegaTermBuilder<'a> {
    elab: &'a Elaborator,
    templates: Rc<OmegaTemplates>,
    globals: HashMap<&'static str, Rc<Term>>,
    used: [bool; RECONSTRUCTION_CANDIDATES.len()],
    triv0: Rc<Term>,
}

impl<'a> OmegaTermBuilder<'a> {
    pub(crate) fn new(elab: &'a Elaborator) -> Option<Self> {
        let templates = OmegaTemplates::get(elab)?;
        if !templates.deps.is_empty() {
            let mut dd = elab.attempt.direct_dependencies.borrow_mut();
            for d in &templates.deps {
                dd.insert(d.clone());
            }
        }
        Some(Self {
            elab,
            templates,
            globals: HashMap::with_capacity(24),
            used: [false; RECONSTRUCTION_CANDIDATES.len()],
            triv0: Rc::new(Term::Triv { level: Level::Zero }),
        })
    }

    pub(crate) fn triv(&self) -> Rc<Term> {
        Rc::clone(&self.triv0)
    }

    pub(crate) fn nat_lit(&self, value: Z) -> Rc<Term> {
        self.templates.nat_lit(value)
    }

    pub(crate) fn int_lit(&self, value: Z) -> Rc<Term> {
        self.templates.int_lit(value)
    }

    pub(crate) fn of_nat(&self, nat_tm: &Rc<Term>) -> Rc<Term> {
        self.templates.of_nat(nat_tm)
    }

    pub(crate) fn int_list(&self, items: &[Rc<Term>]) -> Rc<Term> {
        self.templates.int_list(items)
    }

    pub(crate) fn coeffs_list(&self, coeffs: &Coeffs, atom_count: usize) -> Rc<Term> {
        self.templates.coeffs_list(coeffs, atom_count)
    }

    pub(crate) fn list_refl(&self, tm: &Rc<Term>) -> Rc<Term> {
        self.templates.list_refl(tm)
    }

    pub(crate) fn record_lemma(&mut self, name: &'static str) {
        for (idx, &cand) in RECONSTRUCTION_CANDIDATES.iter().enumerate() {
            if cand == name {
                self.used[idx] = true;
                break;
            }
        }
    }

    pub(crate) fn global(&mut self, name: &'static str) -> Result<Rc<Term>, String> {
        self.record_lemma(name);
        if let Some(cached) = self.globals.get(name) {
            return Ok(Rc::clone(cached));
        }
        let key = self
            .elab
            .key_of(name)
            .ok_or_else(|| format!("Omega direct emitter could not resolve `{name}`"))?;
        let info = self
            .elab
            .names
            .global(&key)
            .ok_or_else(|| format!("Omega direct emitter could not locate global `{name}`"))?;
        self.elab.attempt.direct_dependencies.borrow_mut().insert(key);
        let tm = Rc::new(Term::GlobalTm {
            var: GlobalVar::constant(info.abs),
            subst: LocalSubst {
                tail: SubstTail::Empty,
                terms: vec![],
            },
        });
        self.globals.insert(name, Rc::clone(&tm));
        Ok(tm)
    }

    pub(crate) fn app(&self, mut fun: Rc<Term>, args: &[Rc<Term>]) -> Rc<Term> {
        for arg in args {
            fun = Rc::new(Term::AppAt {
                fun,
                arg: Rc::clone(arg),
            });
        }
        fun
    }

    pub(crate) fn call(&mut self, name: &'static str, args: &[Rc<Term>]) -> Result<Rc<Term>, String> {
        let g = self.global(name)?;
        Ok(self.app(g, args))
    }

    pub(crate) fn literal_lt_proof(&mut self, lower: Z, upper: Z) -> Result<Rc<Term>, String> {
        if lower >= upper {
            return Err(format!(
                "Omega cannot prove the false literal order {lower} < {upper}"
            ));
        }
        if lower >= 0 {
            let l = self.nat_lit(lower);
            let u = self.nat_lit(upper);
            let t = self.triv();
            return self.call("omega::nat_lt_to_int", &[l, u, t]);
        }
        let lower_payload = lower
            .checked_neg()
            .and_then(|value| value.checked_sub(1))
            .ok_or("Omega cannot reconstruct the minimum `i128` literal")?;
        if upper >= 0 {
            let lp = self.nat_lit(lower_payload);
            let u = self.nat_lit(upper);
            return self.call("int::Int::negsucc_lt_ofnat", &[lp, u]);
        }
        let upper_payload = upper
            .checked_neg()
            .and_then(|value| value.checked_sub(1))
            .ok_or("Omega cannot reconstruct the minimum `i128` literal")?;
        let lp = self.nat_lit(lower_payload);
        let up = self.nat_lit(upper_payload);
        let t = self.triv();
        self.call("int::Int::negsucc_lt_of_lt", &[lp, up, t])
    }

    pub(crate) fn literal_int_nonzero(&mut self, value: Z) -> Result<Rc<Term>, String> {
        if value > 0 {
            let k = self.nat_lit(value - 1);
            return self.call("omega::positive_int_nonzero", &[k]);
        }
        if value < 0 {
            let payload = value
                .checked_neg()
                .and_then(|magnitude| magnitude.checked_sub(1))
                .ok_or("Omega cannot reconstruct the minimum `i128` divisor")?;
            let k = self.nat_lit(payload);
            return self.call("omega::negative_int_nonzero", &[k]);
        }
        Err("Omega requested a nonzero proof for zero".into())
    }

    /// Name `atoms_list` as a transparent slot of the declaration's `goal_arena`,
    /// mirroring `checking.rs`'s `__omega_atoms` slot allocation.
    pub(crate) fn allocate_atoms_slot(&self, cx: &Cx, atoms_list: Rc<Term>) -> Result<Rc<Term>, String> {
        let emitted = Declarations(self.elab).emitted_cx(cx);
        match self.elab.attempt.goal_arena.allocate_transparent(
            &emitted,
            (*self.templates.list_int_ty).clone(),
            self.templates.list_int_lvl.clone(),
            (*atoms_list).clone(),
        ) {
            goals::Named::Slot(reference) => Ok(Rc::new(reference)),
            goals::Named::Inline => Ok(atoms_list),
            goals::Named::Restart => Err(OMEGA_ATOMS_RESTART.to_string()),
        }
    }

    pub(crate) fn used_lemmas(&self) -> Vec<&'static str> {
        RECONSTRUCTION_CANDIDATES
            .iter()
            .enumerate()
            .filter_map(|(idx, &lemma)| self.used[idx].then_some(lemma))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn template_decls_parse() {
        for src in [
            "theorem __ot(): int::Int { int::OfNat(0) }",
            "theorem __ot(): list::List<int::Int> { list::Nil }",
            "theorem __ot(): Nat → int::Int { λ (n: Nat) => int::OfNat(n) }",
            "theorem __ot(): Nat → int::Int { λ (n: Nat) => int::NegSucc(n) }",
            "theorem __ot(): int::Int → list::List<int::Int> → list::List<int::Int> { λ (h: int::Int) => λ (t: list::List<int::Int>) => list::Cons(h, t) }",
        ] {
            let file = parse_file(src).unwrap_or_else(|e| panic!("failed to parse `{src}`: {e:?}"));
            assert!(matches!(file.items.last(), Some(Item::Decl(_))));
        }
    }
}
