//! Direct kernel `Term` / `Type` builder for `bv_omega`.
//!
//! Mirrors [`crate::omega_term`]: builds `bv_omega` proof terms directly in the
//! kernel AST using `Term::AppAt`, `Term::Lam`, `Term::App`, `Term::J`,
//! `Term::Refl`, and `Term::Triv` instead of rendering surface source,
//! reparsing, and re-elaborating. Every emitted term still passes through the
//! enclosing declaration's kernel gate.

use std::collections::HashMap;

use heather_kernel::subst::{global_var_bound_tm, global_var_bound_ty};
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::term::{
    GlobalBinding, GlobalVar, LocalSubst, LocalVar, Numeral, SubstTail, Term, Type,
};
use heather_syntax::{Item, parse_file};

use crate::inductive::Inductives;
use crate::omega_cert::named_args;
use crate::{Cx, Elaborator};

/// Closed templates for `bool::Bool`, `bool::True`, `bool::False`, and
/// `logic::False`, elaborated once in `Cx::empty()` and cached on
/// [`crate::lifetimes::Memos`].
pub(crate) struct BvTemplates {
    pub(crate) bool_ty: Rc<Type>,
    pub(crate) bool_true: Rc<Term>,
    pub(crate) bool_false: Rc<Term>,
    pub(crate) false_ty: Rc<Type>,
    deps: Vec<String>,
}

impl BvTemplates {
    pub(crate) fn get(elab: &Elaborator) -> Option<Rc<Self>> {
        if !elab.emits_at_forms() {
            return None;
        }
        if let Some(cached) = elab.memos.bv_templates.borrow().as_ref() {
            return Some(Rc::clone(cached));
        }
        match Self::build(elab) {
            Ok(built) => {
                let built = Rc::new(built);
                *elab.memos.bv_templates.borrow_mut() = Some(Rc::clone(&built));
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
        let (bool_ty_ast, true_ast) = parse_decl("theorem __bt(): bool::Bool { bool::True }")?;
        let (_, false_val_ast) = parse_decl("theorem __bt(): bool::Bool { bool::False }")?;
        let (false_ty_ast, _) = parse_decl("theorem __bt(): logic::False { 0 }")?;

        elab.probe(|| {
            elab.generated_scope(|me| {
                let cx = Cx::empty();
                let dep_mark = me.attempt.direct_dependencies.borrow().mark();
                let (bool_ty, bool_lvl) = me
                    .elab_ty(&cx, &bool_ty_ast)
                    .map_err(|e| format!("bool_ty: {e:?}"))?;
                let bool_true = Rc::new(
                    me.elab_check(&cx, &true_ast, &bool_ty, &bool_lvl)
                        .map_err(|e| format!("bool_true: {e:?}"))?,
                );
                let bool_false = Rc::new(
                    me.elab_check(&cx, &false_val_ast, &bool_ty, &bool_lvl)
                        .map_err(|e| format!("bool_false: {e:?}"))?,
                );
                let (false_ty, _) = me
                    .elab_ty(&cx, &false_ty_ast)
                    .map_err(|e| format!("false_ty: {e:?}"))?;

                let bool_ty = Rc::new(bool_ty);
                let false_ty = Rc::new(false_ty);

                if global_var_bound_ty(&bool_ty) != 0
                    || global_var_bound_ty(&false_ty) != 0
                    || global_var_bound_tm(&bool_true) != 0
                    || global_var_bound_tm(&bool_false) != 0
                {
                    return Err("bv templates captured goal slots".into());
                }

                let deps: Vec<String> = me
                    .attempt
                    .direct_dependencies
                    .borrow()
                    .since(dep_mark)
                    .iter()
                    .cloned()
                    .collect();

                Ok(BvTemplates {
                    bool_ty,
                    bool_true,
                    bool_false,
                    false_ty,
                    deps,
                })
            })
        })
    }
}

/// Direct kernel `Term` / `Type` builder for a single `bv_omega` proof.
pub(crate) struct BvTermBuilder<'a> {
    pub(crate) elab: &'a Elaborator,
    pub(crate) templates: Rc<BvTemplates>,
    globals: HashMap<String, Rc<Term>>,
    nat_ty: Rc<Type>,
    unit_ty: Rc<Type>,
    triv0: Rc<Term>,
    zero: Rc<Term>,
    two: Rc<Term>,
}

impl<'a> BvTermBuilder<'a> {
    pub(crate) fn new(elab: &'a Elaborator) -> Option<Self> {
        let templates = BvTemplates::get(elab)?;
        {
            let mut dd = elab.attempt.direct_dependencies.borrow_mut();
            for d in &templates.deps {
                dd.insert(d.clone());
            }
        }
        Some(Self {
            elab,
            templates,
            globals: HashMap::with_capacity(32),
            nat_ty: Rc::new(Type::Nat),
            unit_ty: Rc::new(Type::Unit { level: Level::Zero }),
            triv0: Rc::new(Term::Triv { level: Level::Zero }),
            zero: Rc::new(Term::Zero),
            two: Rc::new(Term::NatLit(Numeral::from_u64(2))),
        })
    }

    pub(crate) fn nat_ty(&self) -> Rc<Type> {
        Rc::clone(&self.nat_ty)
    }

    pub(crate) fn unit_ty(&self) -> Rc<Type> {
        Rc::clone(&self.unit_ty)
    }

    pub(crate) fn bool_lit(&self, yes: bool) -> Rc<Term> {
        if yes {
            Rc::clone(&self.templates.bool_true)
        } else {
            Rc::clone(&self.templates.bool_false)
        }
    }

    pub(crate) fn triv(&self) -> Rc<Term> {
        Rc::clone(&self.triv0)
    }

    pub(crate) fn nat_lit(&self, value: i128) -> Rc<Term> {
        debug_assert!(value >= 0);
        if value == 0 {
            Rc::clone(&self.zero)
        } else {
            Rc::new(Term::NatLit(Numeral::from_u128(value as u128)))
        }
    }

    pub(crate) fn global(&mut self, name: &str) -> Result<Rc<Term>, String> {
        if let Some(cached) = self.globals.get(name) {
            return Ok(Rc::clone(cached));
        }
        let key = self
            .elab
            .key_of(name)
            .ok_or_else(|| format!("bv_omega direct emitter could not resolve `{name}`"))?;
        let info = self
            .elab
            .names
            .global(&key)
            .ok_or_else(|| format!("bv_omega direct emitter could not locate global `{name}`"))?;
        self.elab.attempt.direct_dependencies.borrow_mut().insert(key);
        let tm = Rc::new(Term::GlobalTm {
            var: GlobalVar::constant(info.abs),
            subst: LocalSubst {
                tail: SubstTail::Empty,
                terms: vec![],
            },
        });
        self.globals.insert(name.to_string(), Rc::clone(&tm));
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

    pub(crate) fn call(&mut self, name: &str, args: &[Rc<Term>]) -> Result<Rc<Term>, String> {
        let g = self.global(name)?;
        Ok(self.app(g, args))
    }

    /// Instantiate the return type of a global `Π`-typed lemma at `args` (all
    /// scoped in the caller's `cx`).
    pub(crate) fn pi_result_type(
        &self,
        name: &str,
        args: &[Rc<Term>],
    ) -> Result<Rc<Type>, String> {
        let key = self
            .elab
            .key_of(name)
            .ok_or_else(|| format!("bv_omega direct emitter could not resolve `{name}`"))?;
        let info = self
            .elab
            .names
            .global(&key)
            .ok_or_else(|| format!("bv_omega direct emitter could not locate global `{name}`"))?;
        let Some(GlobalBinding::Tm { ty, .. }) = self.elab.psi.bindings.get(info.abs as usize)
        else {
            return Err(format!("bv_omega direct emitter: `{name}` is not a term global"));
        };
        let mut cur = Rc::clone(ty);
        for arg in args {
            let Type::Pi { cod, .. } = &*cur else {
                return Err(format!(
                    "bv_omega direct emitter: `{name}` expected fewer arguments"
                ));
            };
            cur = Rc::new(cod.inst_top(0, arg));
        }
        Ok(cur)
    }

    pub(crate) fn nat_add(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Term>, String> {
        self.call("nat::Nat::add", &[Rc::clone(a), Rc::clone(b)])
    }

    pub(crate) fn nat_mul(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Term>, String> {
        self.call("nat::Nat::mul", &[Rc::clone(a), Rc::clone(b)])
    }

    pub(crate) fn nat_sub(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Term>, String> {
        self.call("nat::Nat::sub", &[Rc::clone(a), Rc::clone(b)])
    }

    pub(crate) fn nat_mod(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Term>, String> {
        self.call("nat::Nat::mod", &[Rc::clone(a), Rc::clone(b)])
    }

    pub(crate) fn nat_pow2(&mut self, w: &Rc<Term>) -> Result<Rc<Term>, String> {
        let two = Rc::clone(&self.two);
        self.call("nat::Nat::pow", &[two, Rc::clone(w)])
    }

    pub(crate) fn to_nat(&mut self, width: &Rc<Term>, word: &Rc<Term>) -> Result<Rc<Term>, String> {
        self.call("bitvec::BitVec::toNat", &[Rc::clone(width), Rc::clone(word)])
    }

    pub(crate) fn nat_eq_ty(&self, lhs: &Rc<Term>, rhs: &Rc<Term>) -> Rc<Type> {
        Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
        })
    }

    pub(crate) fn bool_eq_ty(&self, lhs: &Rc<Term>, rhs: &Rc<Term>) -> Rc<Type> {
        Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.templates.bool_ty),
            lhs: Rc::clone(lhs),
            rhs: Rc::clone(rhs),
        })
    }

    pub(crate) fn nat_lt_ty(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Type>, String> {
        let tm = self.call("nat::Nat::Lt", &[Rc::clone(a), Rc::clone(b)])?;
        Ok(Rc::new(Type::El {
            level: Level::Zero,
            tm,
        }))
    }

    pub(crate) fn nat_le_ty(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Result<Rc<Type>, String> {
        let tm = self.call("nat::Nat::Le", &[Rc::clone(a), Rc::clone(b)])?;
        Ok(Rc::new(Type::El {
            level: Level::Zero,
            tm,
        }))
    }

    pub(crate) fn not_ty(&self, dom: Rc<Type>) -> Rc<Type> {
        Rc::new(Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom,
            cod: Rc::clone(&self.templates.false_ty),
        })
    }

    pub(crate) fn nat_refl(&self, tm: &Rc<Term>) -> Rc<Term> {
        Rc::new(Term::Refl {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            tm: Rc::clone(tm),
        })
    }

    /// `sym(p) : Id^lvl(ty; b; a)` from `p : Id^lvl(ty; a; b)`.
    pub(crate) fn eq_sym(
        &self,
        ty: &Rc<Type>,
        lvl: &Level,
        a: &Rc<Term>,
        b: &Rc<Term>,
        p: Rc<Term>,
    ) -> Rc<Term> {
        let motive = Rc::new(Type::Id {
            level: lvl.clone(),
            ty: Rc::new(ty.shift_local(2)),
            lhs: Term::var_rc(1),
            rhs: Rc::new(a.shift_local(2)),
        });
        let case = Rc::new(Term::Refl {
            level: lvl.clone(),
            ty: Rc::clone(ty),
            tm: Rc::clone(a),
        });
        Rc::new(Term::J {
            ty_level: lvl.clone(),
            motive_level: lvl.clone(),
            ty: Rc::clone(ty),
            lhs: Rc::clone(a),
            motive,
            case,
            rhs: Rc::clone(b),
            proof: p,
        })
    }

    pub(crate) fn nat_sym(&self, a: &Rc<Term>, b: &Rc<Term>, p: Rc<Term>) -> Rc<Term> {
        self.eq_sym(&self.nat_ty, &Level::Zero, a, b, p)
    }

    /// `trans(p, q) : Id^0(Nat; a; c)` from `p : Id^0(Nat; a; b)` and `q : Id^0(Nat; b; c)`.
    pub(crate) fn nat_trans(
        &self,
        a: &Rc<Term>,
        b: &Rc<Term>,
        c: &Rc<Term>,
        p: Rc<Term>,
        q: Rc<Term>,
    ) -> Rc<Term> {
        let motive = Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::new(a.shift_local(2)),
            rhs: Term::var_rc(1),
        });
        Rc::new(Term::J {
            ty_level: Level::Zero,
            motive_level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::clone(b),
            motive,
            case: p,
            rhs: Rc::clone(c),
            proof: q,
        })
    }

    /// `cong(λ t => prefix + t, a, b, p) : Id^0(Nat; prefix + a; prefix + b)`.
    pub(crate) fn nat_cong_add_right(
        &mut self,
        prefix: &Rc<Term>,
        a: &Rc<Term>,
        b: &Rc<Term>,
        p: Rc<Term>,
    ) -> Result<Rc<Term>, String> {
        let fa = self.nat_add(prefix, a)?;
        let prefix_shifted = Rc::new(prefix.shift_local(2));
        let fy = self.nat_add(&prefix_shifted, &Term::var_rc(1))?;
        let motive = Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::new(fa.shift_local(2)),
            rhs: fy,
        });
        let case = self.nat_refl(&fa);
        Ok(Rc::new(Term::J {
            ty_level: Level::Zero,
            motive_level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::clone(a),
            motive,
            case,
            rhs: Rc::clone(b),
            proof: p,
        }))
    }

    /// `cong(λ t => t + suffix, a, b, p) : Id^0(Nat; a + suffix; b + suffix)`.
    pub(crate) fn nat_cong_add_left(
        &mut self,
        suffix: &Rc<Term>,
        a: &Rc<Term>,
        b: &Rc<Term>,
        p: Rc<Term>,
    ) -> Result<Rc<Term>, String> {
        let fa = self.nat_add(a, suffix)?;
        let suffix_shifted = Rc::new(suffix.shift_local(2));
        let fy = self.nat_add(&Term::var_rc(1), &suffix_shifted)?;
        let motive = Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::new(fa.shift_local(2)),
            rhs: fy,
        });
        let case = self.nat_refl(&fa);
        Ok(Rc::new(Term::J {
            ty_level: Level::Zero,
            motive_level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::clone(a),
            motive,
            case,
            rhs: Rc::clone(b),
            proof: p,
        }))
    }

    /// `cong(λ t => factor * t, a, b, p) : Id^0(Nat; factor * a; factor * b)`.
    pub(crate) fn nat_cong_mul_right(
        &mut self,
        factor: &Rc<Term>,
        a: &Rc<Term>,
        b: &Rc<Term>,
        p: Rc<Term>,
    ) -> Result<Rc<Term>, String> {
        let fa = self.nat_mul(factor, a)?;
        let factor_shifted = Rc::new(factor.shift_local(2));
        let fy = self.nat_mul(&factor_shifted, &Term::var_rc(1))?;
        let motive = Rc::new(Type::Id {
            level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::new(fa.shift_local(2)),
            rhs: fy,
        });
        let case = self.nat_refl(&fa);
        Ok(Rc::new(Term::J {
            ty_level: Level::Zero,
            motive_level: Level::Zero,
            ty: Rc::clone(&self.nat_ty),
            lhs: Rc::clone(a),
            motive,
            case,
            rhs: Rc::clone(b),
            proof: p,
        }))
    }

    /// Identify a `bool::Bool` constructor directly on a kernel `Term` (for a
    /// term already known to inhabit `bool::Bool`).
    pub(crate) fn bool_flag(&self, tm: &Rc<Term>) -> Option<bool> {
        if **tm == *self.templates.bool_true {
            return Some(true);
        }
        if **tm == *self.templates.bool_false {
            return Some(false);
        }
        // Handle non-`@` / alternate-annotation `Inl`/`Inr` of `Bool { False, True }`.
        crate::spelling::inj_of(tm).map(|(left, _)| !left)
    }

    /// Extract the width `n` of a `BitVec(n)` equality type directly from the
    /// kernel `Type`, without spelling or re-elaborating `toNat`.
    pub(crate) fn word_width(&self, cx: &Cx, id_ty: &Type) -> Option<Rc<Term>> {
        let Type::Id { ty: carrier, .. } = id_ty else {
            return None;
        };
        let ind = self.elab.display_tag_of(carrier)?;
        let bv = self.elab.lookup_inductive("bitvec::BitVec")?;
        if ind.tag != bv.tag {
            return None;
        }
        if let Type::El { tm, .. } = &**carrier
            && let Some(args) = named_args(self.elab, tm, "bitvec::BitVec")
            && let [n] = args.as_slice()
        {
            return Some(Rc::clone(n));
        }
        let shape = Inductives(self.elab).display_shape(carrier);
        if let Some(n) = Self::width_from_record_shape(&shape) {
            return Some(n);
        }
        // Try weak-head unfolding once for type aliases (`u8`, `u64`, etc.).
        if let Ok(whnf) = self.elab.goal_oracle().whnf_type(&cx.gamma, carrier) {
            let shape = Inductives(self.elab).display_shape(&whnf);
            if let Some(n) = Self::width_from_record_shape(&shape) {
                return Some(n);
            }
        }
        None
    }

    fn width_from_record_shape(shape: &Type) -> Option<Rc<Term>> {
        // `record BitVec(n: Nat) { bits: [Bool; n] }` lowers to
        // `Σ(tag: sEq(Nat; TAG; TAG)). Σ(bits: Vec(Bool, n)). Unit`.
        let Type::Sigma { snd, .. } = shape else {
            return None;
        };
        let Type::Sigma { fst, .. } = &**snd else {
            return None;
        };
        let Type::Vec { len, .. } = &**fst else {
            return None;
        };
        // `len` sits under the 1 dummy `tag` binder of the outer `Sigma`.
        Some(Rc::new(len.inst_top(0, &Term::Triv { level: Level::Zero })))
    }
}

/// Replace every pattern in `pats` (scoped at the outer context) with its
/// corresponding `Var(m - 1 - j)` (at shift `m`), then shift the whole type
/// from `m` to `total_added` (`total_added >= m`).
pub(crate) fn generalize_type(
    ty: &Type,
    pats_at_m: &[(Term, Term)],
    m: u32,
    total_added: u32,
) -> Type {
    debug_assert!(total_added >= m);
    if m == 0 || pats_at_m.is_empty() {
        return ty.shift_local(total_added);
    }
    let shifted_ty = ty.shift_local(m - 1);
    let at_m = shifted_ty
        .abstract_local_with_all(pats_at_m)
        .unwrap_or_else(|| ty.shift_local(m));
    at_m.shift_local(total_added - m)
}

/// Build `(λ f: Π(x₁: T₁)…(xₖ: Tₖ). G => f(a₁)…(aₖ))(λ x₁…xₖ => body)` at
/// `expected : expected_lvl`, where `binder_tys` are `(Tᵢ, lᵢ)` in outermost-to-
/// innermost order (each `Tᵢ` scoped under the preceding `i - 1` binders),
/// `gen_expected` is `G` (scoped under all `k` binders), `body_tm` inhabits `G`,
/// and `args` are `[a₁, …, aₖ]` in the outer context.
pub(crate) fn apply_telescope(
    expected: &Type,
    expected_lvl: &Level,
    binder_tys: &[(Rc<Type>, Level)],
    gen_expected: Type,
    body_tm: Term,
    args: &[Rc<Term>],
) -> Term {
    debug_assert_eq!(binder_tys.len(), args.len());
    let mut fn_tm = Rc::new(body_tm);
    let mut pi_ty = Rc::new(gen_expected);
    let mut pi_lvl = expected_lvl.clone();
    for (dom_ty, dom_lvl) in binder_tys.iter().rev() {
        fn_tm = Rc::new(Term::Lam {
            dom_level: dom_lvl.clone(),
            cod_level: pi_lvl.clone(),
            dom: Rc::clone(dom_ty),
            body: fn_tm,
        });
        pi_ty = Rc::new(Type::Pi {
            dom_level: dom_lvl.clone(),
            cod_level: pi_lvl.clone(),
            dom: Rc::clone(dom_ty),
            cod: pi_ty,
        });
        pi_lvl = Level::max(dom_lvl.clone(), pi_lvl);
    }
    let mut call_tm = Term::var_rc(0);
    for arg in args {
        call_tm = Rc::new(Term::AppAt {
            fun: call_tm,
            arg: Rc::new(arg.shift_local(1)),
        });
    }
    Term::App {
        fun: Rc::new(Term::Lam {
            dom_level: pi_lvl.clone(),
            cod_level: expected_lvl.clone(),
            dom: Rc::clone(&pi_ty),
            body: call_tm,
        }),
        dom_level: pi_lvl,
        cod_level: expected_lvl.clone(),
        dom: pi_ty,
        cod: Rc::new(expected.shift_local(1)),
        arg: fn_tm,
    }
}

/// Check whether `ty` mentions any global constant in `abs_ids`.
pub(crate) fn type_mentions_global(ty: &Type, abs_id: u32) -> bool {
    let target = GlobalVar::constant(abs_id);
    fn in_term(tm: &Term, target: GlobalVar) -> bool {
        match tm {
            Term::GlobalTm { var, subst } => {
                *var == target || subst.terms.iter().any(|t| in_term(t, target))
            }
            Term::AppAt { fun, arg } => in_term(fun, target) || in_term(arg, target),
            Term::App { fun, arg, .. } => in_term(fun, target) || in_term(arg, target),
            Term::Succ(inner) => in_term(inner, target),
            Term::Lam { body, .. } => in_term(body, target),
            Term::PairAt { fst, snd, .. } | Term::Pair { fst, snd, .. } => {
                in_term(fst, target) || in_term(snd, target)
            }
            Term::Fst { pair, .. }
            | Term::FstAt { pair }
            | Term::Snd { pair, .. }
            | Term::SndAt { pair } => in_term(pair, target),
            Term::Inl { val, .. }
            | Term::Inr { val, .. }
            | Term::InlAt { val, .. }
            | Term::InrAt { val, .. } => in_term(val, target),
            Term::Case { scrut, case_l, case_r, .. } => {
                in_term(scrut, target) || in_term(case_l, target) || in_term(case_r, target)
            }
            _ => false,
        }
    }
    match ty {
        Type::El { tm, .. } => in_term(tm, target),
        Type::Id { lhs, rhs, .. } | Type::SEq { lhs, rhs, .. } => {
            in_term(lhs, target) || in_term(rhs, target)
        }
        Type::Pi { dom, cod, .. } | Type::Sigma { fst: dom, snd: cod, .. } => {
            type_mentions_global(dom, abs_id) || type_mentions_global(cod, abs_id)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use heather_syntax::{Item, parse_file};

    #[test]
    fn bv_template_decls_parse() {
        for src in [
            "theorem __bt(): bool::Bool { bool::True }",
            "theorem __bt(): bool::Bool { bool::False }",
            "theorem __bt(): logic::False { 0 }",
        ] {
            let file = parse_file(src).unwrap_or_else(|e| panic!("failed `{src}`: {}", e.msg));
            assert!(matches!(file.items.last(), Some(Item::Decl(_))));
        }
    }
}

// ---------------------------------------------------------------------------
// Direct kernel-Term `bv_omega` solver.

use std::collections::HashSet;

use heather_syntax::Span;

use crate::bv_omega::{
    Form, WIDTH_CONSTANTS, aliased_goal, is_nat_relation, mentions_word, merge_forms, sum_wraps,
};
use crate::checking::Checking;
use crate::context::Alias;
use crate::omega_cert::{
    LocalFact, free_vars_of_type, local_fact_entries, negated_domain, term_nat_value,
    terms_same_atom, unfolded_proposition,
};
use crate::oracle::Unfold;
use crate::{ElabError, R};

/// Metadata for an obligation that failed during a direct `bv_omega` attempt,
/// carrying everything `checking.rs` needs for `opaque` retries and diagnostics.
#[derive(Clone)]
pub(crate) struct DirectObligationInfo {
    pub(crate) shown: String,
    pub(crate) why: String,
    /// Words to mark `opaque` on the next round.
    pub(crate) atoms: Vec<Rc<Term>>,
}

/// Outcome of a single direct `bv_omega` attempt.
pub(crate) enum DirectAttempt {
    Proved(Term),
    Failed {
        retry: bool,
        /// `(word_tm, display_name, optional_width_string)` for wrapping-sum retries & diagnostics.
        wrapping: Vec<(Rc<Term>, String, Option<String>)>,
        failed_obligations: Vec<(DirectObligationInfo, ElabError)>,
        error: ElabError,
    },
}

#[derive(Clone)]
enum DirectNatSyn {
    Lit(i128),
    Atom(usize),
    Add(Box<DirectNatSyn>, Box<DirectNatSyn>, Rc<Term>, Rc<Term>),
    Scale(i128, bool, Box<DirectNatSyn>, Rc<Term>),
    Word(usize),
}

#[derive(Clone)]
enum DirectKind {
    Leaf,
    Value(&'static str, Rc<Term>, DirectNatSyn),
    Add(usize, usize),
    Sub(usize, usize),
    Defined(Rc<Term>, Rc<Term>, DirectNatSyn),
}

#[derive(Clone)]
struct DirectNode {
    word: Rc<Term>,
    width: Rc<Term>,
    width_lit: Option<u32>,
    /// Canonical `bitvec::BitVec::toNat(width, word)` term, plus any alternate
    /// spellings (e.g. `Term::App` vs `Term::AppAt`) met while scanning types.
    to_nat: Rc<Term>,
    to_nat_terms: Vec<Rc<Term>>,
    kind: DirectKind,
}

impl DirectNode {
    fn is_leaf(&self) -> bool {
        matches!(self.kind, DirectKind::Leaf | DirectKind::Defined(..))
    }
}

#[derive(Clone)]
struct DirectBridge {
    name: String,
    ty: Rc<Type>,
    proof: Rc<Term>,
}

enum DirectShape {
    Split(Rc<Term>, Rc<Term>, Rc<Term>, bool),
    Add(Rc<Term>, Rc<Term>),
    Sub(Rc<Term>, Rc<Term>),
    Value(&'static str, Rc<Term>),
    Alias(Rc<Term>),
    Leaf,
}

#[derive(Clone)]
struct DirectStatedBound {
    proof: Rc<Term>,
    strict: bool,
    x: Rc<Term>,
    syn: DirectNatSyn,
    k: i128,
}

impl DirectStatedBound {
    fn fits(&self, width: Option<u32>) -> bool {
        let Some(width) = width else { return false };
        if width >= 127 {
            return true;
        }
        let top = 1i128 << width;
        if self.strict {
            self.k <= top
        } else {
            self.k < top
        }
    }
}

#[derive(Clone, Copy)]
enum DirectBoundFrom {
    Range,
    Obligation(usize),
    AddParent { parent: usize, left: bool },
    SubParent { parent: usize },
    Stated(usize),
}

#[derive(Clone)]
enum ClosedCheck {
    Bound { width: u32, p_k: i128, q_k: i128 },
    Sub { q_k: i128, p_k: i128 },
}

impl ClosedCheck {
    fn holds(&self) -> bool {
        match *self {
            ClosedCheck::Bound { width, p_k, q_k } => {
                if width >= 127 {
                    true
                } else {
                    p_k < (1i128 << width) + q_k
                }
            }
            ClosedCheck::Sub { q_k, p_k } => q_k <= p_k,
        }
    }
}

#[derive(Clone)]
struct DirectObligation {
    ty: Rc<Type>,
    node: usize,
    closed: Option<ClosedCheck>,
    is_sub: bool,
    atoms: Vec<Rc<Term>>,
}

struct DirectWalk<'a> {
    elab: &'a Elaborator,
    cx: &'a Cx,
    span: Span,
    atoms: Vec<Rc<Term>>,
    nodes: Vec<DirectNode>,
    found: Vec<usize>,
    stated: Vec<Rc<Term>>,
    defined: Vec<(Rc<Term>, Rc<Term>, Rc<Term>)>,
    defining: Vec<Rc<Term>>,
    bridges: Vec<DirectBridge>,
    splits: Vec<(Rc<Term>, Rc<Term>, Rc<Term>, Rc<Term>, Rc<Term>)>,
    opaque: Vec<Rc<Term>>,
    wrapped: Vec<Rc<Term>>,
}

#[derive(Clone)]
struct WalkSnapshot {
    atoms: Vec<Rc<Term>>,
    nodes: Vec<DirectNode>,
    found: Vec<usize>,
    bridges: Vec<DirectBridge>,
    splits: Vec<(Rc<Term>, Rc<Term>, Rc<Term>, Rc<Term>, Rc<Term>)>,
}

impl<'a> DirectWalk<'a> {
    fn snapshot(&self) -> WalkSnapshot {
        WalkSnapshot {
            atoms: self.atoms.clone(),
            nodes: self.nodes.clone(),
            found: self.found.clone(),
            bridges: self.bridges.clone(),
            splits: self.splits.clone(),
        }
    }

    fn restore(&mut self, snap: WalkSnapshot) {
        self.atoms = snap.atoms;
        self.nodes = snap.nodes;
        self.found = snap.found;
        self.bridges = snap.bridges;
        self.splits = snap.splits;
    }

    fn atom(&mut self, tm: &Rc<Term>) -> usize {
        if let Some(i) = self.atoms.iter().position(|a| terms_same_atom(a, tm)) {
            return i;
        }
        self.atoms.push(Rc::clone(tm));
        self.atoms.len() - 1
    }

    fn find_node(&self, word: &Term) -> Option<usize> {
        self.nodes.iter().position(|n| terms_same_atom(&n.word, word))
    }

    fn is_opaque(&self, word: &Term) -> bool {
        self.opaque.iter().any(|w| terms_same_atom(w, word))
    }

    fn is_wrapped(&self, word: &Term) -> bool {
        self.wrapped.iter().any(|w| terms_same_atom(w, word))
    }

    fn is_stated(&self, word: &Term) -> bool {
        self.stated.iter().any(|w| terms_same_atom(w, word))
    }

    fn literal(&self, t: &Rc<Term>) -> Option<i128> {
        if let Some(v) = term_nat_value(t).filter(|v| *v >= 0) {
            return Some(v);
        }
        if let Term::Succ(inner) = &**t {
            return self.literal(inner)?.checked_add(1);
        }
        if let Some(args) = named_args(self.elab, t, "nat::Nat::add")
            && let [a, b] = args.as_slice()
        {
            return self.literal(a)?.checked_add(self.literal(b)?);
        }
        if let Some(args) = named_args(self.elab, t, "nat::Nat::mul")
            && let [a, b] = args.as_slice()
        {
            return self.literal(a)?.checked_mul(self.literal(b)?);
        }
        if let Some(args) = named_args(self.elab, t, "nat::Nat::sub")
            && let [a, b] = args.as_slice()
        {
            return Some(self.literal(a)?.saturating_sub(self.literal(b)?).max(0));
        }
        if matches!(crate::spelling::app_spine(t).0, Term::GlobalTm { .. })
            && named_args(self.elab, t, "bitvec::BitVec::toNat").is_none()
        {
            return self
                .elab
                .goal_oracle()
                .nat_value(&self.cx.gamma, t, 256)
                .map(i128::from);
        }
        None
    }

    fn push_bridge(&mut self, prefix: &str, ty: Rc<Type>, proof: Rc<Term>) {
        if !self.bridges.iter().any(|br| *br.ty == *ty) {
            let name = format!("{prefix}{}", self.bridges.len());
            self.bridges.push(DirectBridge { name, ty, proof });
        }
    }

    fn nat(&mut self, b: &mut BvTermBuilder<'a>, tm: &Rc<Term>) -> Result<DirectNatSyn, String> {
        if let Some(value) = self.literal(tm) {
            return Ok(DirectNatSyn::Lit(value));
        }
        if let Term::Succ(inner) = &**tm {
            let one = b.nat_lit(1);
            return Ok(DirectNatSyn::Add(
                Box::new(self.nat(b, inner)?),
                Box::new(DirectNatSyn::Lit(1)),
                Rc::clone(inner),
                one,
            ));
        }
        if let Some(args) = named_args(self.elab, tm, "nat::Nat::add")
            && let [left, right] = args.as_slice()
        {
            return Ok(DirectNatSyn::Add(
                Box::new(self.nat(b, left)?),
                Box::new(self.nat(b, right)?),
                Rc::clone(left),
                Rc::clone(right),
            ));
        }
        if let Some(args) = named_args(self.elab, tm, "nat::Nat::mul")
            && let [left, right] = args.as_slice()
        {
            if let Some(k) = self.literal(left) {
                return Ok(DirectNatSyn::Scale(
                    k,
                    true,
                    Box::new(self.nat(b, right)?),
                    Rc::clone(right),
                ));
            }
            if let Some(k) = self.literal(right) {
                return Ok(DirectNatSyn::Scale(
                    k,
                    false,
                    Box::new(self.nat(b, left)?),
                    Rc::clone(left),
                ));
            }
        }
        if let Some(args) = named_args(self.elab, tm, "bitvec::BitVec::toNat")
            && let [width, word] = args.as_slice()
            && let Some(node) = self.word(b, width, word, Some(tm))?
            && !self.subtracts(node)
        {
            return Ok(DirectNatSyn::Word(node));
        }
        Ok(DirectNatSyn::Atom(self.atom(tm)))
    }

    fn subtracts(&self, n: usize) -> bool {
        match &self.nodes[n].kind {
            DirectKind::Sub(..) => true,
            DirectKind::Add(a, b) => self.subtracts(*a) || self.subtracts(*b),
            DirectKind::Value(_, _, syn) | DirectKind::Defined(_, _, syn) => {
                self.syn_subtracts(syn)
            }
            DirectKind::Leaf => false,
        }
    }

    fn syn_subtracts(&self, syn: &DirectNatSyn) -> bool {
        match syn {
            DirectNatSyn::Add(x, y, _, _) => self.syn_subtracts(x) || self.syn_subtracts(y),
            DirectNatSyn::Scale(_, _, x, _) => self.syn_subtracts(x),
            DirectNatSyn::Word(n) => self.subtracts(*n),
            _ => false,
        }
    }

    fn scan(&mut self, b: &mut BvTermBuilder<'a>, tm: &Rc<Term>) -> Result<(), String> {
        if let Some(args) = named_args(self.elab, tm, "bitvec::BitVec::toNat")
            && let [width, word] = args.as_slice()
        {
            if let Some(node) = self.word(b, width, word, Some(tm))? {
                self.found.push(node);
            }
            return Ok(());
        }
        if let Term::Succ(inner) = &**tm {
            return self.scan(b, inner);
        }
        for arg in crate::spelling::app_spine(tm).1 {
            self.scan(b, arg)?;
        }
        Ok(())
    }

    fn scan_type(&mut self, b: &mut BvTermBuilder<'a>, ty: &Type) -> Result<(), String> {
        match ty {
            Type::El { tm, .. } => self.scan(b, tm),
            Type::Id { lhs, rhs, .. } => {
                self.scan(b, lhs)?;
                self.scan(b, rhs)
            }
            _ => Ok(()),
        }
    }

    fn word(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        width: &Rc<Term>,
        word: &Rc<Term>,
        seen_to_nat: Option<&Rc<Term>>,
    ) -> Result<Option<usize>, String> {
        if let Some(node) = self.find_node(word) {
            if let Some(tn) = seen_to_nat
                && !self.nodes[node].to_nat_terms.iter().any(|t| **t == **tn)
            {
                self.nodes[node].to_nat_terms.push(Rc::clone(tn));
            }
            return Ok(Some(node));
        }

        let width_lit = self.literal(width).and_then(|v| u32::try_from(v).ok());
        let width_tm = match width_lit {
            Some(v) => b.nat_lit(i128::from(v)),
            None => Rc::clone(width),
        };
        let to_nat = b.to_nat(&width_tm, word)?;

        let shape = if self.is_opaque(word) || self.is_wrapped(word) {
            DirectShape::Leaf
        } else if self.is_stated(word) {
            self.known(word).or_else(|| self.alias(word)).unwrap_or(DirectShape::Leaf)
        } else {
            self.shape(word)
        };
        let split = match &shape {
            DirectShape::Split(n, m, x, low) => Some((Rc::clone(n), Rc::clone(m), Rc::clone(x), *low)),
            _ => None,
        };
        let kind = match shape {
            DirectShape::Add(a, bt) => match (
                self.word(b, &width_tm, &a, None)?,
                self.word(b, &width_tm, &bt, None)?,
            ) {
                (Some(na), Some(nb)) => DirectKind::Add(na, nb),
                _ => DirectKind::Leaf,
            },
            DirectShape::Sub(a, bt) => match (
                self.word(b, &width_tm, &a, None)?,
                self.word(b, &width_tm, &bt, None)?,
            ) {
                (Some(na), Some(nb)) => DirectKind::Sub(na, nb),
                _ => DirectKind::Leaf,
            },
            DirectShape::Value(lemma, c) => {
                let syn = self.nat(b, &c)?;
                DirectKind::Value(lemma, c, syn)
            }
            DirectShape::Alias(local) => {
                if let Some(target) = self.word(b, &width_tm, &local, None)? {
                    let target_to_nat = Rc::clone(&self.nodes[target].to_nat);
                    let eq_ty = b.nat_eq_ty(&to_nat, &target_to_nat);
                    let proof = b.nat_refl(&to_nat);
                    self.push_bridge("__bv_alias", eq_ty, proof);
                }
                DirectKind::Leaf
            }
            DirectShape::Leaf | DirectShape::Split(..) => self.defined_kind(b, word)?,
        };
        if let DirectKind::Leaf = kind {
            self.atom(&to_nat);
        }
        let mut to_nat_terms = vec![Rc::clone(&to_nat)];
        if let Some(tn) = seen_to_nat
            && **tn != *to_nat
        {
            to_nat_terms.push(Rc::clone(tn));
        }
        let index = self.nodes.len();
        self.nodes.push(DirectNode {
            word: Rc::clone(word),
            width: Rc::clone(&width_tm),
            width_lit,
            to_nat: Rc::clone(&to_nat),
            to_nat_terms,
            kind,
        });
        if let Some((n, m, x, is_low)) = split {
            let existing = self
                .splits
                .iter()
                .find(|(sn, sm, sx, _, _)| {
                    terms_same_atom(sn, &n) && terms_same_atom(sm, &m) && terms_same_atom(sx, &x)
                })
                .map(|(_, _, _, low, high)| (Rc::clone(low), Rc::clone(high)));
            if let Some((low, high)) = existing {
                let half = if is_low { low } else { high };
                if !terms_same_atom(&half, word) {
                    let half_tn = b.to_nat(&width_tm, &half)?;
                    let eq_ty = b.nat_eq_ty(&to_nat, &half_tn);
                    let proof = b.nat_refl(&to_nat);
                    self.push_bridge("__bv_alias", eq_ty, proof);
                }
            } else {
                let low = if is_low {
                    Rc::clone(word)
                } else {
                    b.call("bitvec::BitVec::take_low", &[Rc::clone(&n), Rc::clone(&m), Rc::clone(&x)])?
                };
                let high = if is_low {
                    b.call("bitvec::BitVec::drop_low", &[Rc::clone(&n), Rc::clone(&m), Rc::clone(&x)])?
                } else {
                    Rc::clone(word)
                };
                self.splits.push((
                    Rc::clone(&n),
                    Rc::clone(&m),
                    Rc::clone(&x),
                    Rc::clone(&low),
                    Rc::clone(&high),
                ));
                let low_tn = b.to_nat(&n, &low)?;
                let high_tn = b.to_nat(&m, &high)?;
                for (hw, hwidth, htn) in [(&low, &n, &low_tn), (&high, &m, &high_tn)] {
                    if self.find_node(hw).is_none() {
                        let hw_lit = self.literal(hwidth).and_then(|v| u32::try_from(v).ok());
                        self.atom(htn);
                        self.nodes.push(DirectNode {
                            word: Rc::clone(hw),
                            width: Rc::clone(hwidth),
                            width_lit: hw_lit,
                            to_nat: Rc::clone(htn),
                            to_nat_terms: vec![Rc::clone(htn)],
                            kind: DirectKind::Leaf,
                        });
                    }
                }
                let x_width = match (self.literal(&n), self.literal(&m)) {
                    (Some(nv), Some(mv)) => match nv.checked_add(mv) {
                        Some(sum) => b.nat_lit(sum),
                        None => b.nat_add(&m, &n)?,
                    },
                    _ => b.nat_add(&m, &n)?,
                };
                self.word(b, &x_width, &x, None)?;
                let x_tn = b.to_nat(&x_width, &x)?;
                let power = match self.literal(&n).and_then(|nv| u32::try_from(nv).ok()).filter(|nv| *nv < 127) {
                    Some(nv) => b.nat_lit(1i128 << nv),
                    None => b.nat_pow2(&n)?,
                };
                let scaled = b.nat_mul(&power, &high_tn)?;
                let rhs = b.nat_add(&low_tn, &scaled)?;
                let eq_ty = b.nat_eq_ty(&x_tn, &rhs);
                let proof = b.call("bitvec_nat::toNat_take_drop", &[n, m, x])?;
                self.push_bridge("__bv_split", eq_ty, proof);
            }
        }
        if let DirectKind::Leaf = self.nodes[index].kind {
            if self.is_wrapped(word) {
                self.wrap_value(b, &width_tm, width_lit, word, &to_nat)?;
            }
            if self.is_opaque(word) {
                self.value_wrap(b, &width_tm, width_lit, word, &to_nat)?;
            }
            self.mask_bound(b, &width_tm, width_lit, word, &to_nat)?;
            self.zero_extend_value(b, word, &to_nat)?;
            self.shift_right_value(b, &width_tm, word, &to_nat)?;
            self.shift_left_value(b, &width_tm, width_lit, word, &to_nat)?;
            self.packed_value(b, &width_tm, width_lit, word, &to_nat)?;
            self.division_value(b, &width_tm, width_lit, word, &to_nat)?;
        }
        Ok(Some(index))
    }

    fn division_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const DIV: &str = "bitvec_div::BitVec::udiv";
        const REM: &str = "bitvec_div::BitVec::urem";
        let (args, remainder) = match named_args(self.elab, word, REM) {
            Some(args) => (args, true),
            None => match named_args(self.elab, word, DIV) {
                Some(args) => (args, false),
                None => return Ok(()),
            },
        };
        let [_, x, d] = args.as_slice() else { return Ok(()) };
        let (x, d) = (Rc::clone(x), Rc::clone(d));
        if self.word(b, w, &x, None)?.is_none() {
            return Ok(());
        }
        let dividend = b.to_nat(w, &x)?;
        let known = named_args(self.elab, &d, "bitvec::BitVec::ofNat")
            .and_then(|args| args.get(1).and_then(|c| self.literal(c)))
            .filter(|c| *c > 0 && width_lit.is_some_and(|wl| wl >= 127 || *c < 1i128 << wl));
        if remainder {
            let ty = b.nat_le_ty(value, &dividend)?;
            let proof = b.call("bitvec_div::BitVec::toNat_urem_le", &[Rc::clone(w), Rc::clone(&x), Rc::clone(&d)])?;
            self.push_bridge("__bv_divided", ty, proof);
        }
        match known {
            Some(c) => {
                let c_tm = b.nat_lit(c);
                let triv = b.triv();
                let fit = b.call("bitvec::BitVec::toNat_ofNat", &[Rc::clone(w), Rc::clone(&c_tm), Rc::clone(&triv)])?;
                if remainder {
                    let ty = b.nat_lt_ty(value, &c_tm)?;
                    let proof = b.call(
                        "bitvec_div::BitVec::toNat_urem_lt_value",
                        &[Rc::clone(w), Rc::clone(&x), Rc::clone(&d), Rc::clone(&c_tm), Rc::clone(&fit), triv],
                    )?;
                    self.push_bridge("__bv_divided", ty, proof);
                } else {
                    let scaled = b.nat_mul(value, &c_tm)?;
                    let le_ty = b.nat_le_ty(&scaled, &dividend)?;
                    let le_proof = b.call(
                        "bitvec_div::BitVec::toNat_udiv_mul_le_value",
                        &[Rc::clone(w), Rc::clone(&x), Rc::clone(&d), Rc::clone(&c_tm), Rc::clone(&fit)],
                    )?;
                    self.push_bridge("__bv_divided", le_ty, le_proof);
                    let upper = b.nat_add(&scaled, &c_tm)?;
                    let lt_ty = b.nat_lt_ty(&dividend, &upper)?;
                    let lt_proof = b.call(
                        "bitvec_div::BitVec::toNat_udiv_lt_value",
                        &[Rc::clone(w), Rc::clone(&x), Rc::clone(&d), Rc::clone(&c_tm), Rc::clone(&fit), triv],
                    )?;
                    self.push_bridge("__bv_divided", lt_ty, lt_proof);
                }
                let other = if remainder { DIV } else { REM };
                if let Ok(companion) = b.call(other, &[Rc::clone(w), Rc::clone(&x), Rc::clone(&d)])
                    && let Some(comp_idx) = self.find_node(&companion)
                {
                    let comp_tn = Rc::clone(&self.nodes[comp_idx].to_nat);
                    let (q_tn, r_tn) = if remainder { (&comp_tn, value) } else { (value, &comp_tn) };
                    let mul_tm = b.nat_mul(q_tn, &c_tm)?;
                    let rhs = b.nat_add(&mul_tm, r_tn)?;
                    let link_ty = b.nat_eq_ty(&dividend, &rhs);
                    let link_proof = b.call(
                        "bitvec_div::BitVec::udiv_urem_value",
                        &[Rc::clone(w), x, d, c_tm, fit],
                    )?;
                    self.push_bridge("__bv_divided", link_ty, link_proof);
                }
            }
            None => {
                if self.word(b, w, &d, None)?.is_none() {
                    return Ok(());
                }
                let lemma = if remainder {
                    "bitvec_div::BitVec::toNat_urem_lt_or"
                } else {
                    "bitvec_div::BitVec::toNat_udiv_le_or"
                };
                let lemma_args = [Rc::clone(w), x, d];
                let ty = b.pi_result_type(lemma, &lemma_args)?;
                let proof = b.call(lemma, &lemma_args)?;
                self.push_bridge("__bv_divided", ty, proof);
            }
        }
        Ok(())
    }

    fn wrap_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const ADD: &str = "bitvec_nat::BitVec::toNat_add_mod";
        const SUB: &str = "bitvec_nat::BitVec::toNat_sub_mod";
        let Some(width) = width_lit.filter(|width| *width < 127) else { return Ok(()) };
        let (a, bt, sum) = match self.shape(word) {
            DirectShape::Add(a, bt) => (a, bt, true),
            DirectShape::Sub(a, bt) => (a, bt, false),
            _ => return Ok(()),
        };
        let lemma = if sum { ADD } else { SUB };
        if self.elab.key_of(lemma).is_none() {
            return Ok(());
        }
        if self.word(b, w, &a, None)?.is_none() || self.word(b, w, &bt, None)?.is_none() {
            return Ok(());
        }
        let power = b.nat_lit(1i128 << width);
        let a_val = b.to_nat(w, &a)?;
        let b_val = b.to_nat(w, &bt)?;
        let wrapped = if sum {
            b.nat_add(&a_val, &b_val)?
        } else {
            let ap = b.nat_add(&a_val, &power)?;
            b.nat_sub(&ap, &b_val)?
        };
        let rhs = b.nat_mod(&wrapped, &power)?;
        let ty = b.nat_eq_ty(value, &rhs);
        let proof = b.call(lemma, &[Rc::clone(w), a, bt])?;
        self.push_bridge("__bv_wrap", ty, proof);
        Ok(())
    }

    fn mask_bound(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::band") else { return Ok(()) };
        let [_, x, y] = args.as_slice() else { return Ok(()) };
        let (x, y) = (Rc::clone(x), Rc::clone(y));
        let numeral = named_args(self.elab, &y, "bitvec::BitVec::ofNat")
            .and_then(|args| args.get(1).and_then(|c| self.literal(c)));
        if let Some(m) = numeral
            && self.low_mask_value(b, w, width_lit, &x, value, m)?
        {
            return Ok(());
        }
        let (ty, proof) = match numeral {
            Some(m) => {
                let m_tm = b.nat_lit(m);
                let ty = b.nat_le_ty(value, &m_tm)?;
                let proof = b.call("bitvec_nat::BitVec::toNat_band_ofNat_le", &[Rc::clone(w), x, m_tm])?;
                (ty, proof)
            }
            None => {
                self.word(b, w, &y, None)?;
                let y_tn = b.to_nat(w, &y)?;
                let ty = b.nat_le_ty(value, &y_tn)?;
                let proof = b.call("bitvec_nat::BitVec::toNat_band_le_right", &[Rc::clone(w), x, y])?;
                (ty, proof)
            }
        };
        self.push_bridge("__bv_mask", ty, proof);
        Ok(())
    }

    fn low_mask_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        x: &Rc<Term>,
        value: &Rc<Term>,
        m: i128,
    ) -> Result<bool, String> {
        const MASK: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask";
        const MASK_SUB: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask_sub";
        const MASK_ADD: &str = "bitvec_shift_nat::BitVec::toNat_band_low_mask_add";
        let Some(width) = width_lit.filter(|width| *width < 127) else { return Ok(false) };
        let Some(k) = (m + 1).checked_ilog2().filter(|k| 1i128 << k == m + 1 && *k <= width) else {
            return Ok(false);
        };
        if self.elab.key_of(MASK).is_none() {
            return Ok(false);
        }
        let power = b.nat_lit(1i128 << k);
        let operation = |name: &str, lemma: &str| {
            named_args(self.elab, x, name)
                .filter(|_| self.elab.key_of(lemma).is_some() && self.find_node(x).is_none())
                .map(|args| (args.into_iter().cloned().collect::<Vec<_>>(), name == "bitvec::BitVec::sub"))
        };
        let wrapping = operation("bitvec::BitVec::sub", MASK_SUB)
            .or_else(|| operation("bitvec::BitVec::add", MASK_ADD));
        let (ty, proof) = match wrapping.as_ref().map(|(args, sub)| (args.as_slice(), *sub)) {
            Some(([_, a, bt], subtracts)) => {
                if self.word(b, w, a, None)?.is_none() || self.word(b, w, bt, None)?.is_none() {
                    return Ok(false);
                }
                let a_val = b.to_nat(w, a)?;
                let b_val = b.to_nat(w, bt)?;
                let (wrapped, lemma) = if subtracts {
                    let wp = b.nat_lit(1i128 << width);
                    let ap = b.nat_add(&a_val, &wp)?;
                    (b.nat_sub(&ap, &b_val)?, MASK_SUB)
                } else {
                    (b.nat_add(&a_val, &b_val)?, MASK_ADD)
                };
                let rhs = b.nat_mod(&wrapped, &power)?;
                let ty = b.nat_eq_ty(value, &rhs);
                let k_tm = b.nat_lit(i128::from(k));
                let rem_tm = b.nat_lit(i128::from(width - k));
                let proof = b.call(lemma, &[k_tm, rem_tm, Rc::clone(a), Rc::clone(bt)])?;
                (ty, proof)
            }
            _ => {
                if self.word(b, w, x, None)?.is_none() {
                    return Ok(false);
                }
                let x_tn = b.to_nat(w, x)?;
                let rhs = b.nat_mod(&x_tn, &power)?;
                let ty = b.nat_eq_ty(value, &rhs);
                let k_tm = b.nat_lit(i128::from(k));
                let proof = b.call(MASK, &[Rc::clone(w), k_tm, Rc::clone(x)])?;
                (ty, proof)
            }
        };
        self.push_bridge("__bv_mask", ty, proof);
        Ok(true)
    }

    fn shift_right_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const LE: &str = "bitvec_shift_nat::BitVec::toNat_shift_right_le";
        const LT: &str = "bitvec_shift_nat::BitVec::toNat_shift_right_lt";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::shift_right") else {
            return Ok(());
        };
        let [_, x, count] = args.as_slice() else { return Ok(()) };
        let Some(k) = self.literal(count).filter(|k| *k < 127) else { return Ok(()) };
        if self.elab.key_of(LE).is_none() {
            return Ok(());
        }
        let x = Rc::clone(x);
        if self.word(b, w, &x, None)?.is_none() {
            return Ok(());
        }
        let power = b.nat_lit(1i128 << k);
        let k_tm = b.nat_lit(k);
        let quotient = b.nat_mul(value, &power)?;
        let x_tn = b.to_nat(w, &x)?;
        let le_ty = b.nat_le_ty(&quotient, &x_tn)?;
        let le_proof = b.call(LE, &[Rc::clone(w), Rc::clone(&x), Rc::clone(&k_tm)])?;
        self.push_bridge("__bv_shifted", le_ty, le_proof);
        let upper = b.nat_add(&quotient, &power)?;
        let lt_ty = b.nat_lt_ty(&x_tn, &upper)?;
        let lt_proof = b.call(LT, &[Rc::clone(w), x, k_tm])?;
        self.push_bridge("__bv_shifted", lt_ty, lt_proof);
        Ok(())
    }

    fn shift_left_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const MOD: &str = "bitvec_shift_nat::BitVec::toNat_shift_left_mod";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::shift_left") else {
            return Ok(());
        };
        let [_, x, count] = args.as_slice() else { return Ok(()) };
        let Some(k) = self.literal(count).filter(|k| *k < 127) else { return Ok(()) };
        let Some(width) = width_lit.filter(|width| *width < 127) else { return Ok(()) };
        if self.elab.key_of(MOD).is_none() {
            return Ok(());
        }
        let x = Rc::clone(x);
        if self.word(b, w, &x, None)?.is_none() {
            return Ok(());
        }
        let x_tn = b.to_nat(w, &x)?;
        let shift_pow = b.nat_lit(1i128 << k);
        let width_pow = b.nat_lit(1i128 << width);
        let scaled = b.nat_mul(&x_tn, &shift_pow)?;
        let rhs = b.nat_mod(&scaled, &width_pow)?;
        let ty = b.nat_eq_ty(value, &rhs);
        let k_tm = b.nat_lit(k);
        let proof = b.call(MOD, &[Rc::clone(w), x, k_tm])?;
        self.push_bridge("__bv_shifted", ty, proof);
        Ok(())
    }

    fn packed_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        _value: &Rc<Term>,
    ) -> Result<(), String> {
        const OR: &str = "bitvec_shift_nat::BitVec::toNat_shift_left_bor_or";
        let Some(args) = named_args(self.elab, word, "bitvec::BitVec::bor") else { return Ok(()) };
        let [_, a, bt] = args.as_slice() else { return Ok(()) };
        let Some(shifted) = named_args(self.elab, a, "bitvec::BitVec::shift_left") else {
            return Ok(());
        };
        let [_, x, count] = shifted.as_slice() else { return Ok(()) };
        let Some(width) = width_lit.filter(|width| *width < 127).map(i128::from) else {
            return Ok(());
        };
        let Some(k) = self.literal(count).filter(|k| *k <= width) else { return Ok(()) };
        if self.elab.key_of(OR).is_none() {
            return Ok(());
        }
        let (a, bt, x) = (Rc::clone(a), Rc::clone(bt), Rc::clone(x));
        if self.word(b, w, &a, None)?.is_none() || self.word(b, w, &bt, None)?.is_none() {
            return Ok(());
        }
        let k_tm = b.nat_lit(k);
        let rem_tm = b.nat_lit(width - k);
        let lemma_args = [k_tm, rem_tm, x, bt];
        let ty = b.pi_result_type(OR, &lemma_args)?;
        let proof = b.call(OR, &lemma_args)?;
        self.push_bridge("__bv_packed", ty, proof);
        Ok(())
    }

    fn value_wrap(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        w: &Rc<Term>,
        width_lit: Option<u32>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const MOD: &str = "bitvec_nat::BitVec::toNat_ofNat_mod";
        let Some(width) = width_lit.filter(|width| *width < 127) else { return Ok(()) };
        let DirectShape::Value("ofNat_row", c) = self.shape(word) else { return Ok(()) };
        if self.elab.key_of(MOD).is_none() {
            return Ok(());
        }
        let power = b.nat_lit(1i128 << width);
        let rhs = b.nat_mod(&c, &power)?;
        let ty = b.nat_eq_ty(value, &rhs);
        let proof = b.call(MOD, &[Rc::clone(w), c])?;
        self.push_bridge("__bv_wrap", ty, proof);
        Ok(())
    }

    fn zero_extend_value(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        word: &Rc<Term>,
        value: &Rc<Term>,
    ) -> Result<(), String> {
        const WIDENINGS: [(&str, u32, u32); 6] = [
            ("bitvec::BitVec::widen_8_16", 8, 8),
            ("bitvec::BitVec::widen_8_32", 8, 24),
            ("bitvec::BitVec::widen_8_64", 8, 56),
            ("bitvec::BitVec::widen_16_32", 16, 16),
            ("bitvec::BitVec::widen_16_64", 16, 48),
            ("bitvec::BitVec::widen_32_64", 32, 32),
        ];
        let (n_tm, e_tm, x) =
            if let Some(args) = named_args(self.elab, word, "bitvec::BitVec::zero_extend") {
                let [n, extra, x] = args.as_slice() else { return Ok(()) };
                let n_tm = self.literal(n).map(|v| b.nat_lit(v)).unwrap_or_else(|| Rc::clone(n));
                (n_tm, Rc::clone(extra), Rc::clone(x))
            } else if let Some((args, n, extra)) = WIDENINGS
                .iter()
                .find_map(|(name, n, extra)| named_args(self.elab, word, name).map(|a| (a, *n, *extra)))
            {
                let [x] = args.as_slice() else { return Ok(()) };
                (b.nat_lit(i128::from(n)), b.nat_lit(i128::from(extra)), Rc::clone(x))
            } else {
                return Ok(());
            };
        if self.word(b, &n_tm, &x, None)?.is_none() {
            return Ok(());
        }
        let x_tn = b.to_nat(&n_tm, &x)?;
        let ty = b.nat_eq_ty(value, &x_tn);
        let proof = b.call("bitvec::BitVec::concat_zero_toNat", &[n_tm, e_tm, x])?;
        self.push_bridge("__bv_widened", ty, proof);
        Ok(())
    }

    fn defined_kind(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        word: &Rc<Term>,
    ) -> Result<DirectKind, String> {
        let Some((proof, value)) = self
            .defined
            .iter()
            .find(|(w, _, _)| terms_same_atom(w, word))
            .map(|(_, p, v)| (Rc::clone(p), Rc::clone(v)))
        else {
            return Ok(DirectKind::Leaf);
        };
        if self.defining.iter().any(|w| terms_same_atom(w, word)) {
            return Ok(DirectKind::Leaf);
        }
        self.defining.push(Rc::clone(word));
        let syn = self.nat(b, &value);
        self.defining.pop();
        Ok(DirectKind::Defined(proof, value, syn?))
    }

    fn shape(&self, word: &Rc<Term>) -> DirectShape {
        if let Some(shape) = self.known(word) {
            return shape;
        }
        if matches!(crate::spelling::app_spine(word).0, Term::Var(_)) {
            return DirectShape::Leaf;
        }
        if [
            "bitvec_div::BitVec::udiv",
            "bitvec_div::BitVec::urem",
            "bitvec::BitVec::shift_left",
            "bitvec::BitVec::bor",
        ]
        .iter()
        .any(|name| named_args(self.elab, word, name).is_some())
        {
            return DirectShape::Leaf;
        }
        let oracle = self.elab.goal_oracle();
        oracle
            .unfold_to(&self.cx.gamma, word, Unfold::WordShape, |reduct| {
                if matches!(reduct, Term::Var(_)) {
                    return Some(DirectShape::Alias(Rc::new(reduct)));
                }
                self.known(&Rc::new(reduct))
            })
            .unwrap_or(DirectShape::Leaf)
    }

    fn alias(&self, word: &Rc<Term>) -> Option<DirectShape> {
        if !matches!(crate::spelling::app_spine(word).0, Term::GlobalTm { .. }) {
            return None;
        }
        self.elab
            .goal_oracle()
            .unfold_to(&self.cx.gamma, word, Unfold::WordShape, |reduct| {
                matches!(reduct, Term::Var(_)).then(|| DirectShape::Alias(Rc::new(reduct)))
            })
    }

    fn known(&self, word: &Rc<Term>) -> Option<DirectShape> {
        for (name, is_add) in [("bitvec::BitVec::add", true), ("bitvec::BitVec::sub", false)] {
            if let Some(args) = named_args(self.elab, word, name)
                && let [_, a, b] = args.as_slice()
            {
                let (a, b) = (Rc::clone(a), Rc::clone(b));
                return Some(if is_add {
                    DirectShape::Add(a, b)
                } else {
                    DirectShape::Sub(a, b)
                });
            }
        }
        if let Some(args) = named_args(self.elab, word, "bitvec::BitVec::ofNat")
            && let [_, c] = args.as_slice()
        {
            return Some(DirectShape::Value("ofNat_row", Rc::clone(c)));
        }
        if let Some(args) = named_args(self.elab, word, "bitvec_nat::word_of_nat")
            && let [_, c] = args.as_slice()
        {
            return Some(DirectShape::Value("word_of_nat_row", Rc::clone(c)));
        }
        for name in ["bitvec::BitVec::take_low", "bitvec::BitVec::drop_low"] {
            if let Some(args) = named_args(self.elab, word, name)
                && let [n, m, x] = args.as_slice()
            {
                return Some(DirectShape::Split(
                    Rc::clone(n),
                    Rc::clone(m),
                    Rc::clone(x),
                    name.ends_with("take_low"),
                ));
            }
        }
        None
    }
}

struct DirectEmitter<'w, 'a> {
    walk: &'w DirectWalk<'a>,
    stated: Vec<DirectStatedBound>,
    forms: Vec<(Form, Form)>,
    parents: Vec<Vec<usize>>,
    bound_from: Vec<Option<DirectBoundFrom>>,
    fits: HashMap<usize, usize>,
    obligations: Vec<DirectObligation>,
    obligation_proofs: Vec<Option<Rc<Term>>>,
    merge_cache: HashMap<usize, (Rc<Term>, Rc<Term>)>,
    fact_cache: HashMap<usize, Rc<Term>>,
    bound_cache: HashMap<usize, Rc<Term>>,
    sign_cache: HashMap<usize, Rc<Term>>,
}

impl<'w, 'a> DirectEmitter<'w, 'a> {
    fn new(walk: &'w DirectWalk<'a>, stated: &[DirectStatedBound]) -> Self {
        let mut forms: Vec<(Form, Form)> = Vec::new();
        let mut parents = vec![Vec::new(); walk.nodes.len()];
        for (i, node) in walk.nodes.iter().enumerate() {
            let pq = match &node.kind {
                DirectKind::Leaf => {
                    let atom_idx = walk
                        .atoms
                        .iter()
                        .position(|a| terms_same_atom(a, &node.to_nat))
                        .expect("leaf toNat registered as atom");
                    (Form::atom(atom_idx), Form::default())
                }
                DirectKind::Value(_, _, syn) | DirectKind::Defined(_, _, syn) => {
                    (Self::syn_form(&forms, syn), Form::default())
                }
                DirectKind::Add(a, b) => {
                    parents[*a].push(i);
                    parents[*b].push(i);
                    (
                        merge_forms(&forms[*a].0, &forms[*b].0),
                        merge_forms(&forms[*a].1, &forms[*b].1),
                    )
                }
                DirectKind::Sub(a, b) => {
                    parents[*a].push(i);
                    parents[*b].push(i);
                    (
                        merge_forms(&forms[*a].0, &forms[*b].1),
                        merge_forms(&forms[*a].1, &forms[*b].0),
                    )
                }
            };
            forms.push(pq);
        }
        DirectEmitter {
            walk,
            stated: stated.to_vec(),
            forms,
            parents,
            bound_from: vec![None; walk.nodes.len()],
            fits: HashMap::new(),
            obligations: Vec::new(),
            obligation_proofs: Vec::new(),
            merge_cache: HashMap::new(),
            fact_cache: HashMap::new(),
            bound_cache: HashMap::new(),
            sign_cache: HashMap::new(),
        }
    }

    fn syn_form(forms: &[(Form, Form)], syn: &DirectNatSyn) -> Form {
        match syn {
            DirectNatSyn::Lit(v) => Form { terms: Vec::new(), k: *v },
            DirectNatSyn::Atom(i) => Form::atom(*i),
            DirectNatSyn::Add(x, y, _, _) => {
                merge_forms(&Self::syn_form(forms, x), &Self::syn_form(forms, y))
            }
            DirectNatSyn::Scale(k, _, x, _) => {
                let f = Self::syn_form(forms, x);
                Form {
                    terms: f.terms.iter().map(|&(a, c)| (a, c * k)).collect(),
                    k: f.k * k,
                }
            }
            DirectNatSyn::Word(n) => forms[*n].0.clone(),
        }
    }

    fn form_term(&self, b: &mut BvTermBuilder<'a>, f: &Form) -> Result<Rc<Term>, String> {
        let mut out = b.nat_lit(f.k);
        for &(a, c) in f.terms.iter().rev() {
            let c_tm = b.nat_lit(c);
            let prod = b.nat_mul(&c_tm, &self.walk.atoms[a])?;
            out = b.nat_add(&prod, &out)?;
        }
        Ok(out)
    }

    fn form_shown(&self, f: &Form) -> String {
        let mut out = f.k.to_string();
        for &(a, c) in f.terms.iter().rev() {
            let atom_str = self
                .walk
                .elab
                .spell_term_source(self.walk.cx, &self.walk.atoms[a])
                .unwrap_or_else(|| self.walk.elab.display_rough_term(self.walk.cx, &self.walk.atoms[a], &[]));
            out = format!("{c} * ({atom_str}) + ({out})");
        }
        out
    }

    fn obligation_info(&self, idx: usize) -> DirectObligationInfo {
        let o = &self.obligations[idx];
        let n = o.node;
        let node = &self.walk.nodes[n];
        let (p, q) = &self.forms[n];
        let word_str = self
            .walk
            .elab
            .spell_term_source(self.walk.cx, &node.word)
            .unwrap_or_else(|| self.walk.elab.display_rough_term(self.walk.cx, &node.word, &[]));
        let width_str = self
            .walk
            .elab
            .spell_term_source(self.walk.cx, &node.width)
            .unwrap_or_else(|| self.walk.elab.display_rough_term(self.walk.cx, &node.width, &[]));
        let (shown, why) = if o.is_sub {
            (
                format!("{} <= {}", self.form_shown(q), self.form_shown(p)),
                format!("`{word_str}` may borrow"),
            )
        } else {
            let top = format!("nat::Nat::pow(2, {width_str})");
            let shown = format!("{} < {top} + ({})", self.form_shown(p), self.form_shown(q));
            let why = if let DirectKind::Value(..) = node.kind {
                format!("`{word_str}` does not fit {width_str} bits")
            } else if let DirectKind::Add(..) = node.kind {
                format!("`{word_str}` may overflow {width_str} bits: {}", sum_wraps(&width_str))
            } else {
                format!("`{word_str}` may overflow {width_str} bits")
            };
            (shown, why)
        };
        DirectObligationInfo {
            shown,
            why,
            atoms: o.atoms.clone(),
        }
    }

    fn merge_proof(
        &self,
        b: &mut BvTermBuilder<'a>,
        f: &Form,
        g: &Form,
    ) -> Result<Rc<Term>, String> {
        let rest = |f: &Form| Form { terms: f.terms[1..].to_vec(), k: f.k };
        match (f.terms.first(), g.terms.first()) {
            (None, None) => Ok(b.nat_refl(&b.nat_lit(f.k + g.k))),
            (Some(&(a, c)), Some(&(bt, d))) if a == bt => {
                let (x, y) = (rest(f), rest(g));
                let r = merge_forms(&x, &y);
                let atom_a = Rc::clone(&self.walk.atoms[a]);
                let x_tm = self.form_term(b, &x)?;
                let y_tm = self.form_term(b, &y)?;
                let r_tm = self.form_term(b, &r)?;
                let c_tm = b.nat_lit(c);
                let d_tm = b.nat_lit(d);
                let cd_tm = b.nat_lit(c + d);
                let step = b.call(
                    "bitvec_omega::form_step",
                    &[c_tm, d_tm, Rc::clone(&atom_a), Rc::clone(&x_tm), Rc::clone(&y_tm)],
                )?;
                let xy = b.nat_add(&x_tm, &y_tm)?;
                let prefix = b.nat_mul(&cd_tm, &atom_a)?;
                let sub = self.merge_proof(b, &x, &y)?;
                let cong = b.nat_cong_add_right(&prefix, &xy, &r_tm, sub)?;
                let f_tm = self.form_term(b, f)?;
                let g_tm = self.form_term(b, g)?;
                let lhs = b.nat_add(&f_tm, &g_tm)?;
                let mid = b.nat_add(&prefix, &xy)?;
                let rhs = b.nat_add(&prefix, &r_tm)?;
                Ok(b.nat_trans(&lhs, &mid, &rhs, step, cong))
            }
            (Some(&(a, c)), next) if next.is_none_or(|&(bt, _)| a < bt) => {
                let x = rest(f);
                let r = merge_forms(&x, g);
                let atom_a = Rc::clone(&self.walk.atoms[a]);
                let x_tm = self.form_term(b, &x)?;
                let g_tm = self.form_term(b, g)?;
                let r_tm = self.form_term(b, &r)?;
                let c_tm = b.nat_lit(c);
                let step = b.call(
                    "bitvec_omega::form_left",
                    &[Rc::clone(&c_tm), Rc::clone(&atom_a), Rc::clone(&x_tm), Rc::clone(&g_tm)],
                )?;
                let xg = b.nat_add(&x_tm, &g_tm)?;
                let prefix = b.nat_mul(&c_tm, &atom_a)?;
                let sub = self.merge_proof(b, &x, g)?;
                let cong = b.nat_cong_add_right(&prefix, &xg, &r_tm, sub)?;
                let f_tm = self.form_term(b, f)?;
                let lhs = b.nat_add(&f_tm, &g_tm)?;
                let mid = b.nat_add(&prefix, &xg)?;
                let rhs = b.nat_add(&prefix, &r_tm)?;
                Ok(b.nat_trans(&lhs, &mid, &rhs, step, cong))
            }
            (_, Some(&(bt, d))) => {
                let y = rest(g);
                let r = merge_forms(f, &y);
                let atom_b = Rc::clone(&self.walk.atoms[bt]);
                let f_tm = self.form_term(b, f)?;
                let y_tm = self.form_term(b, &y)?;
                let r_tm = self.form_term(b, &r)?;
                let d_tm = b.nat_lit(d);
                let step = b.call(
                    "bitvec_omega::form_right",
                    &[Rc::clone(&f_tm), Rc::clone(&d_tm), Rc::clone(&atom_b), Rc::clone(&y_tm)],
                )?;
                let fy = b.nat_add(&f_tm, &y_tm)?;
                let prefix = b.nat_mul(&d_tm, &atom_b)?;
                let sub = self.merge_proof(b, f, &y)?;
                let cong = b.nat_cong_add_right(&prefix, &fy, &r_tm, sub)?;
                let g_tm = self.form_term(b, g)?;
                let lhs = b.nat_add(&f_tm, &g_tm)?;
                let mid = b.nat_add(&prefix, &fy)?;
                let rhs = b.nat_add(&prefix, &r_tm)?;
                Ok(b.nat_trans(&lhs, &mid, &rhs, step, cong))
            }
            _ => unreachable!(),
        }
    }

    fn scale_proof(
        &self,
        b: &mut BvTermBuilder<'a>,
        k: i128,
        f: &Form,
    ) -> Result<Rc<Term>, String> {
        match f.terms.first() {
            None => Ok(b.nat_refl(&b.nat_lit(k * f.k))),
            Some(&(a, c)) => {
                let x = Form { terms: f.terms[1..].to_vec(), k: f.k };
                let r = Form {
                    terms: x.terms.iter().map(|&(bt, d)| (bt, d * k)).collect(),
                    k: x.k * k,
                };
                let atom_a = Rc::clone(&self.walk.atoms[a]);
                let x_tm = self.form_term(b, &x)?;
                let r_tm = self.form_term(b, &r)?;
                let k_tm = b.nat_lit(k);
                let c_tm = b.nat_lit(c);
                let kc_tm = b.nat_lit(k * c);
                let step = b.call(
                    "bitvec_omega::form_scale",
                    &[Rc::clone(&k_tm), c_tm, Rc::clone(&atom_a), Rc::clone(&x_tm)],
                )?;
                let kx = b.nat_mul(&k_tm, &x_tm)?;
                let prefix = b.nat_mul(&kc_tm, &atom_a)?;
                let sub = self.scale_proof(b, k, &x)?;
                let cong = b.nat_cong_add_right(&prefix, &kx, &r_tm, sub)?;
                let f_tm = self.form_term(b, f)?;
                let lhs = b.nat_mul(&k_tm, &f_tm)?;
                let mid = b.nat_add(&prefix, &kx)?;
                let rhs = b.nat_add(&prefix, &r_tm)?;
                Ok(b.nat_trans(&lhs, &mid, &rhs, step, cong))
            }
        }
    }

    fn reify(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        syn: &DirectNatSyn,
    ) -> Result<Rc<Term>, String> {
        match syn {
            DirectNatSyn::Lit(v) => Ok(b.nat_refl(&b.nat_lit(*v))),
            DirectNatSyn::Atom(i) => {
                let atom = Rc::clone(&self.walk.atoms[*i]);
                b.call("bitvec_omega::form_atom", &[atom])
            }
            DirectNatSyn::Word(w) => self.fact(b, *w),
            DirectNatSyn::Add(x, y, x_tm, y_tm) => {
                let (fx, fy) = (Self::syn_form(&self.forms, x), Self::syn_form(&self.forms, y));
                let merged = merge_forms(&fx, &fy);
                let px = self.reify(b, x)?;
                let py = self.reify(b, y)?;
                let fx_tm = self.form_term(b, &fx)?;
                let fy_tm = self.form_term(b, &fy)?;
                let m_tm = self.form_term(b, &merged)?;
                let lhs = b.nat_add(x_tm, y_tm)?;
                let mid1 = b.nat_add(&fx_tm, y_tm)?;
                let mid2 = b.nat_add(&fx_tm, &fy_tm)?;
                let c1 = b.nat_cong_add_left(y_tm, x_tm, &fx_tm, px)?;
                let c2 = b.nat_cong_add_right(&fx_tm, y_tm, &fy_tm, py)?;
                let t1 = b.nat_trans(&lhs, &mid1, &mid2, c1, c2);
                let mp = self.merge_proof(b, &fx, &fy)?;
                Ok(b.nat_trans(&lhs, &mid2, &m_tm, t1, mp))
            }
            DirectNatSyn::Scale(k, on_left, x, x_tm) => {
                let fx = Self::syn_form(&self.forms, x);
                let scaled = Form {
                    terms: fx.terms.iter().map(|&(a, c)| (a, c * *k)).collect(),
                    k: fx.k * *k,
                };
                let px = self.reify(b, x)?;
                let k_tm = b.nat_lit(*k);
                let fx_tm = self.form_term(b, &fx)?;
                let sc_tm = self.form_term(b, &scaled)?;
                let kx = b.nat_mul(&k_tm, x_tm)?;
                let kfx = b.nat_mul(&k_tm, &fx_tm)?;
                let c1 = b.nat_cong_mul_right(&k_tm, x_tm, &fx_tm, px)?;
                let sp = self.scale_proof(b, *k, &fx)?;
                let left = b.nat_trans(&kx, &kfx, &sc_tm, c1, sp);
                if *on_left {
                    Ok(left)
                } else {
                    let xk = b.nat_mul(x_tm, &k_tm)?;
                    let comm = b.call("nat::Nat::mul_comm", &[Rc::clone(x_tm), k_tm])?;
                    Ok(b.nat_trans(&xk, &kx, &sc_tm, comm, left))
                }
            }
        }
    }

    fn below(&self, n: usize, out: &mut Vec<usize>) {
        if (self.walk.nodes[n].is_leaf() && !matches!(self.walk.nodes[n].kind, DirectKind::Defined(..)))
            || out.contains(&n)
        {
            return;
        }
        out.push(n);
        match &self.walk.nodes[n].kind {
            DirectKind::Add(a, b) | DirectKind::Sub(a, b) => {
                self.below(*a, out);
                self.below(*b, out);
            }
            DirectKind::Value(_, _, syn) | DirectKind::Defined(_, _, syn) => {
                self.syn_words(syn, out);
            }
            DirectKind::Leaf => {}
        }
    }

    fn syn_words(&self, syn: &DirectNatSyn, out: &mut Vec<usize>) {
        match syn {
            DirectNatSyn::Add(x, y, _, _) => {
                self.syn_words(x, out);
                self.syn_words(y, out);
            }
            DirectNatSyn::Scale(_, _, x, _) => self.syn_words(x, out),
            DirectNatSyn::Word(w) => self.below(*w, out),
            _ => {}
        }
    }

    fn choose_atoms(&mut self, mentioned: &dyn Fn(usize) -> bool) {
        let wraps = |m: usize| {
            matches!(
                &self.walk.nodes[m].kind,
                DirectKind::Value("ofNat_row", _, syn) if !matches!(syn, DirectNatSyn::Lit(_))
            )
        };
        let mentioned = |m: usize| mentioned(m) || wraps(m);
        for i in 0..self.obligations.len() {
            let n = self.obligations[i].node;
            let mut under = Vec::new();
            self.below(n, &mut under);
            let kept: Vec<usize> = under
                .iter()
                .copied()
                .filter(|&m| !matches!(self.walk.nodes[m].kind, DirectKind::Defined(..)) && mentioned(m))
                .filter(|&m| {
                    let mut inner = Vec::new();
                    self.below(m, &mut inner);
                    !inner.iter().any(|&k| {
                        k != m && !matches!(self.walk.nodes[k].kind, DirectKind::Defined(..)) && mentioned(k)
                    })
                })
                .collect();
            self.obligations[i].atoms = kept.iter().map(|&m| Rc::clone(&self.walk.nodes[m].word)).collect();
        }
    }

    fn syn_reads(syn: &DirectNatSyn, n: usize) -> bool {
        match syn {
            DirectNatSyn::Add(x, y, _, _) => Self::syn_reads(x, n) || Self::syn_reads(y, n),
            DirectNatSyn::Scale(_, _, x, _) => Self::syn_reads(x, n),
            DirectNatSyn::Word(w) => *w == n,
            _ => false,
        }
    }

    fn bound_depends_on(&self, mut from: usize, target: usize) -> bool {
        loop {
            if from == target {
                return true;
            }
            match self.bound_from[from] {
                Some(DirectBoundFrom::AddParent { parent, .. }) => from = parent,
                Some(DirectBoundFrom::SubParent { parent }) => {
                    let DirectKind::Sub(a, _) = self.walk.nodes[parent].kind else { unreachable!() };
                    from = a;
                }
                _ => return false,
            }
        }
    }

    fn plan_bound(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        n: usize,
        seen: &mut HashSet<usize>,
    ) -> Result<(), String> {
        if self.bound_from[n].is_some() {
            return Ok(());
        }
        let from = if matches!(self.walk.nodes[n].kind, DirectKind::Leaf | DirectKind::Defined(..)) {
            DirectBoundFrom::Range
        } else if let Some(from) = self.parents[n].iter().find_map(|&p| match self.walk.nodes[p].kind {
            DirectKind::Add(a, _) if !self.bound_depends_on(p, n) => {
                Some(DirectBoundFrom::AddParent { parent: p, left: a == n })
            }
            DirectKind::Sub(a, bt) if bt == n && !self.bound_depends_on(a, n) => {
                Some(DirectBoundFrom::SubParent { parent: p })
            }
            _ => None,
        }) {
            from
        } else if let Some(i) = self.stated.iter().position(|sb| {
            let (p, q) = &self.forms[n];
            q.is_zero()
                && Self::syn_form(&self.forms, &sb.syn) == *p
                && sb.fits(self.walk.nodes[n].width_lit)
                && !Self::syn_reads(&sb.syn, n)
        }) {
            DirectBoundFrom::Stated(i)
        } else {
            let (p, q) = self.forms[n].clone();
            let p_tm = self.form_term(b, &p)?;
            let q_tm = self.form_term(b, &q)?;
            let top = b.nat_pow2(&self.walk.nodes[n].width)?;
            let rhs = b.nat_add(&top, &q_tm)?;
            let ty = b.nat_lt_ty(&p_tm, &rhs)?;
            let closed = if p.terms.is_empty() && q.terms.is_empty() {
                self.walk.nodes[n].width_lit.map(|width| ClosedCheck::Bound {
                    width,
                    p_k: p.k,
                    q_k: q.k,
                })
            } else {
                None
            };
            let idx = self.obligations.len();
            self.obligations.push(DirectObligation {
                ty,
                node: n,
                closed,
                is_sub: false,
                atoms: Vec::new(),
            });
            self.obligation_proofs.push(None);
            DirectBoundFrom::Obligation(idx)
        };
        self.bound_from[n] = Some(from);
        match from {
            DirectBoundFrom::AddParent { parent, left } => {
                self.plan_bound(b, parent, seen)?;
                if let DirectKind::Add(a, bt) = self.walk.nodes[parent].kind {
                    self.plan(b, if left { bt } else { a }, seen)?;
                }
            }
            DirectBoundFrom::SubParent { parent } => {
                self.plan(b, parent, seen)?;
                if let DirectKind::Sub(a, _) = self.walk.nodes[parent].kind {
                    self.plan_bound(b, a, seen)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn plan(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        n: usize,
        seen: &mut HashSet<usize>,
    ) -> Result<(), String> {
        if !seen.insert(n) {
            return Ok(());
        }
        match self.walk.nodes[n].kind.clone() {
            DirectKind::Leaf => {}
            DirectKind::Defined(_, _, syn) => self.plan_syn(b, &syn, seen)?,
            DirectKind::Value(_, _, syn) => {
                self.plan_bound(b, n, seen)?;
                self.plan_syn(b, &syn, seen)?;
            }
            DirectKind::Add(a, bt) => {
                self.plan_bound(b, n, seen)?;
                self.plan(b, a, seen)?;
                self.plan(b, bt, seen)?;
            }
            DirectKind::Sub(a, bt) => {
                let (p, q) = self.forms[n].clone();
                let p_tm = self.form_term(b, &p)?;
                let q_tm = self.form_term(b, &q)?;
                let ty = b.nat_le_ty(&q_tm, &p_tm)?;
                let closed = (p.terms.is_empty() && q.terms.is_empty())
                    .then_some(ClosedCheck::Sub { q_k: q.k, p_k: p.k });
                let idx = self.obligations.len();
                self.obligations.push(DirectObligation {
                    ty,
                    node: n,
                    closed,
                    is_sub: true,
                    atoms: Vec::new(),
                });
                self.obligation_proofs.push(None);
                self.fits.insert(n, idx);
                self.plan(b, a, seen)?;
                self.plan(b, bt, seen)?;
            }
        }
        Ok(())
    }

    fn plan_syn(
        &mut self,
        b: &mut BvTermBuilder<'a>,
        syn: &DirectNatSyn,
        seen: &mut HashSet<usize>,
    ) -> Result<(), String> {
        match syn {
            DirectNatSyn::Add(x, y, _, _) => {
                self.plan_syn(b, x, seen)?;
                self.plan_syn(b, y, seen)?;
            }
            DirectNatSyn::Scale(_, _, x, _) => self.plan_syn(b, x, seen)?,
            DirectNatSyn::Word(w) => self.plan(b, *w, seen)?,
            _ => {}
        }
        Ok(())
    }

    fn merges(&mut self, b: &mut BvTermBuilder<'a>, n: usize) -> Result<(Rc<Term>, Rc<Term>), String> {
        if let Some(pair) = self.merge_cache.get(&n) {
            return Ok((Rc::clone(&pair.0), Rc::clone(&pair.1)));
        }
        let (ap, aq, bp, bq, sub) = match self.walk.nodes[n].kind {
            DirectKind::Add(a, bt) => (
                self.forms[a].0.clone(),
                self.forms[a].1.clone(),
                self.forms[bt].0.clone(),
                self.forms[bt].1.clone(),
                false,
            ),
            DirectKind::Sub(a, bt) => (
                self.forms[a].0.clone(),
                self.forms[a].1.clone(),
                self.forms[bt].0.clone(),
                self.forms[bt].1.clone(),
                true,
            ),
            _ => unreachable!(),
        };
        let (pl, pr, ql, qr) = if sub { (&ap, &bq, &aq, &bp) } else { (&ap, &bp, &aq, &bq) };
        let mp = self.merge_proof(b, pl, pr)?;
        let mq = self.merge_proof(b, ql, qr)?;
        self.merge_cache.insert(n, (Rc::clone(&mp), Rc::clone(&mq)));
        Ok((mp, mq))
    }

    fn fact(&mut self, b: &mut BvTermBuilder<'a>, n: usize) -> Result<Rc<Term>, String> {
        if let Some(cached) = self.fact_cache.get(&n) {
            return Ok(Rc::clone(cached));
        }
        let node = self.walk.nodes[n].clone();
        let (p, q) = self.forms[n].clone();
        let p_tm = self.form_term(b, &p)?;
        let q_tm = self.form_term(b, &q)?;
        let proof = match &node.kind {
            DirectKind::Leaf => b.call("bitvec_omega::form_leaf", &[node.to_nat])?,
            DirectKind::Defined(given, v, syn) => {
                let r = self.reify(b, syn)?;
                b.call(
                    "bitvec_omega::leaf_value",
                    &[node.to_nat, Rc::clone(v), p_tm, Rc::clone(given), r],
                )?
            }
            DirectKind::Value(lemma, c, syn) => {
                let lemma = if *lemma == "ofNat_row" {
                    "bitvec_omega::ofNat_form"
                } else {
                    "bitvec_omega::word_of_nat_form"
                };
                let r = self.reify(b, syn)?;
                let bnd = self.bound(b, n)?;
                b.call(lemma, &[node.width, Rc::clone(c), p_tm, r, bnd])?
            }
            DirectKind::Add(a, bt) | DirectKind::Sub(a, bt) => {
                let (a, bt) = (*a, *bt);
                let fa = self.fact(b, a)?;
                let fb = self.fact(b, bt)?;
                let (mp, mq) = self.merges(b, n)?;
                let qa_tm = self.form_term(b, &self.forms[a].1)?;
                let pa_tm = self.form_term(b, &self.forms[a].0)?;
                let qb_tm = self.form_term(b, &self.forms[bt].1)?;
                let pb_tm = self.form_term(b, &self.forms[bt].0)?;
                let last = if matches!(node.kind, DirectKind::Add(..)) {
                    self.bound(b, n)?
                } else {
                    Rc::clone(self.obligation_proofs[self.fits[&n]].as_ref().expect("sub fits proved"))
                };
                let lemma = if matches!(node.kind, DirectKind::Add(..)) {
                    "bitvec_omega::add_form"
                } else {
                    "bitvec_omega::sub_form"
                };
                b.call(
                    lemma,
                    &[
                        node.width,
                        Rc::clone(&self.walk.nodes[a].word),
                        Rc::clone(&self.walk.nodes[bt].word),
                        qa_tm,
                        pa_tm,
                        qb_tm,
                        pb_tm,
                        q_tm,
                        p_tm,
                        fa,
                        fb,
                        mp,
                        mq,
                        last,
                    ],
                )?
            }
        };
        self.fact_cache.insert(n, Rc::clone(&proof));
        Ok(proof)
    }

    fn bound(&mut self, b: &mut BvTermBuilder<'a>, n: usize) -> Result<Rc<Term>, String> {
        if let Some(cached) = self.bound_cache.get(&n) {
            return Ok(Rc::clone(cached));
        }
        let top = b.nat_pow2(&self.walk.nodes[n].width)?;
        let proof = match self.bound_from[n].expect("bound planned") {
            DirectBoundFrom::Range => {
                let f = self.fact(b, n)?;
                let (p, q) = self.forms[n].clone();
                let q_tm = self.form_term(b, &q)?;
                let p_tm = self.form_term(b, &p)?;
                b.call(
                    "bitvec_omega::range",
                    &[
                        Rc::clone(&self.walk.nodes[n].width),
                        Rc::clone(&self.walk.nodes[n].word),
                        q_tm,
                        p_tm,
                        f,
                    ],
                )?
            }
            DirectBoundFrom::Obligation(i) => {
                Rc::clone(self.obligation_proofs[i].as_ref().expect("obligation proved"))
            }
            DirectBoundFrom::Stated(i) => {
                let sb = self.stated[i].clone();
                let hx = self.reify(b, &sb.syn)?;
                let p_tm = self.form_term(b, &self.forms[n].0)?;
                let k_tm = b.nat_lit(sb.k);
                let triv = b.triv();
                let lemma = if sb.strict {
                    "bitvec_omega::below_top"
                } else {
                    "bitvec_omega::below_top_le"
                };
                b.call(lemma, &[sb.x, p_tm, k_tm, top, sb.proof, hx, triv])?
            }
            DirectBoundFrom::AddParent { parent, left } => {
                let DirectKind::Add(a, bt) = self.walk.nodes[parent].kind else { unreachable!() };
                let pb = self.bound(b, parent)?;
                let (mp, mq) = self.merges(b, parent)?;
                let other = self.sign(b, if left { bt } else { a })?;
                let pa = self.form_term(b, &self.forms[a].0)?;
                let qa = self.form_term(b, &self.forms[a].1)?;
                let pbt = self.form_term(b, &self.forms[bt].0)?;
                let qbt = self.form_term(b, &self.forms[bt].1)?;
                let pp = self.form_term(b, &self.forms[parent].0)?;
                let qp = self.form_term(b, &self.forms[parent].1)?;
                let lemma = if left {
                    "bitvec_omega::bound_left"
                } else {
                    "bitvec_omega::bound_right"
                };
                b.call(lemma, &[pa, qa, pbt, qbt, pp, qp, top, mp, mq, pb, other])?
            }
            DirectBoundFrom::SubParent { parent } => {
                let DirectKind::Sub(a, bt) = self.walk.nodes[parent].kind else { unreachable!() };
                let ab = self.bound(b, a)?;
                let (mp, mq) = self.merges(b, parent)?;
                let pa = self.form_term(b, &self.forms[a].0)?;
                let qa = self.form_term(b, &self.forms[a].1)?;
                let pbt = self.form_term(b, &self.forms[bt].0)?;
                let qbt = self.form_term(b, &self.forms[bt].1)?;
                let pp = self.form_term(b, &self.forms[parent].0)?;
                let qp = self.form_term(b, &self.forms[parent].1)?;
                let fits = Rc::clone(
                    self.obligation_proofs[self.fits[&parent]]
                        .as_ref()
                        .expect("sub fits proved"),
                );
                b.call(
                    "bitvec_omega::bound_sub",
                    &[pa, qa, pbt, qbt, pp, qp, top, mp, mq, fits, ab],
                )?
            }
        };
        self.bound_cache.insert(n, Rc::clone(&proof));
        Ok(proof)
    }

    fn sign(&mut self, b: &mut BvTermBuilder<'a>, n: usize) -> Result<Rc<Term>, String> {
        if let Some(cached) = self.sign_cache.get(&n) {
            return Ok(Rc::clone(cached));
        }
        let (p, q) = self.forms[n].clone();
        let proof = if q.is_zero() {
            b.triv()
        } else {
            match self.walk.nodes[n].kind {
                DirectKind::Sub(..) => {
                    Rc::clone(self.obligation_proofs[self.fits[&n]].as_ref().expect("sub fits proved"))
                }
                DirectKind::Add(a, bt) => {
                    let sa = self.sign(b, a)?;
                    let sb = self.sign(b, bt)?;
                    let (mp, mq) = self.merges(b, n)?;
                    let pa = self.form_term(b, &self.forms[a].0)?;
                    let qa = self.form_term(b, &self.forms[a].1)?;
                    let pbt = self.form_term(b, &self.forms[bt].0)?;
                    let qbt = self.form_term(b, &self.forms[bt].1)?;
                    let p_tm = self.form_term(b, &p)?;
                    let q_tm = self.form_term(b, &q)?;
                    b.call(
                        "bitvec_omega::sign_add",
                        &[pa, qa, pbt, qbt, p_tm, q_tm, mp, mq, sa, sb],
                    )?
                }
                _ => unreachable!("only subtraction gives a word nonzero Q"),
            }
        };
        self.sign_cache.insert(n, Rc::clone(&proof));
        Ok(proof)
    }
}

enum DirectTarget {
    Whole(DirectNatSyn, Rc<Term>),
    Diff(DirectNatSyn, Rc<Term>, DirectNatSyn, Rc<Term>),
}

fn direct_goal_direct<'a>(
    walk: &mut DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    expected: &Type,
) -> Option<(usize, bool, DirectTarget)> {
    let Type::Id { ty, lhs, rhs, .. } = expected else { return None };
    if !matches!(&**ty, Type::Nat) {
        return None;
    }
    for (flipped, side, other) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(args) = named_args(walk.elab, side, "bitvec::BitVec::toNat") else { continue };
        let [_, word] = args.as_slice() else { continue };
        let Some(n) = walk.find_node(word) else { continue };
        if matches!(walk.nodes[n].kind, DirectKind::Leaf) {
            continue;
        }
        let saved = walk.snapshot();
        let target = match named_args(walk.elab, other, "nat::Nat::sub").as_deref() {
            Some([a, bt]) => {
                let sa = walk.nat(b, a).ok();
                let sb = walk.nat(b, bt).ok();
                sa.zip(sb).map(|(sa, sb)| DirectTarget::Diff(sa, Rc::clone(a), sb, Rc::clone(bt)))
            }
            _ => walk.nat(b, other).ok().map(|syn| DirectTarget::Whole(syn, Rc::clone(other))),
        };
        let matches = target.as_ref().is_some_and(|target| {
            let e = DirectEmitter::new(walk, &[]);
            let (p, q) = &e.forms[n];
            match target {
                DirectTarget::Whole(syn, _) => {
                    q.is_zero() && DirectEmitter::syn_form(&e.forms, syn) == *p
                }
                DirectTarget::Diff(sa, _, sb, _) => {
                    DirectEmitter::syn_form(&e.forms, sa) == *p
                        && DirectEmitter::syn_form(&e.forms, sb) == *q
                }
            }
        });
        if matches {
            return Some((n, flipped, target?));
        }
        walk.restore(saved);
    }
    None
}

fn direct_stated_bounds<'a>(
    walk: &mut DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    facts: &[LocalFact],
) -> Vec<DirectStatedBound> {
    let mut out = Vec::new();
    for fact in facts {
        let Type::El { tm, .. } = &fact.ty else { continue };
        for (relation, strict) in [("nat::Nat::Lt", true), ("nat::Nat::Le", false)] {
            if let Some(args) = named_args(walk.elab, tm, relation)
                && let [x, k] = args.as_slice()
                && let Some(k) = walk.literal(k)
                && walk.literal(x).is_none()
                && let Ok(syn) = walk.nat(b, x)
            {
                out.push(DirectStatedBound {
                    proof: Rc::clone(&fact.term),
                    strict,
                    x: Rc::clone(x),
                    syn,
                    k,
                });
            }
        }
    }
    out
}

fn direct_stated_words(elab: &Elaborator, ty: &Type, out: &mut Vec<Rc<Term>>) {
    fn go(elab: &Elaborator, tm: &Rc<Term>, out: &mut Vec<Rc<Term>>) {
        if let Some(args) = named_args(elab, tm, "bitvec::BitVec::toNat")
            && let [_, word] = args.as_slice()
        {
            if !out.iter().any(|w| terms_same_atom(w, word)) {
                out.push(Rc::clone(word));
            }
            return;
        }
        if let Term::Succ(inner) = &**tm {
            return go(elab, inner, out);
        }
        for arg in crate::spelling::app_spine(tm).1 {
            go(elab, arg, out);
        }
    }
    match ty {
        Type::El { tm, .. } => go(elab, tm, out),
        Type::Id { lhs, rhs, .. } => {
            go(elab, lhs, out);
            go(elab, rhs, out);
        }
        _ => {}
    }
}

fn direct_definition(
    b: &BvTermBuilder<'_>,
    fact: &LocalFact,
) -> Option<(Rc<Term>, Rc<Term>, Rc<Term>)> {
    let Type::Id { ty, lhs, rhs, .. } = &fact.ty else { return None };
    if !matches!(&**ty, Type::Nat) {
        return None;
    }
    for (flipped, side, other) in [(false, lhs, rhs), (true, rhs, lhs)] {
        if let Some(args) = named_args(b.elab, side, "bitvec::BitVec::toNat")
            && let [_, word] = args.as_slice()
        {
            let proof = if flipped {
                b.nat_sym(lhs, rhs, Rc::clone(&fact.term))
            } else {
                Rc::clone(&fact.term)
            };
            return Some((Rc::clone(word), proof, Rc::clone(other)));
        }
    }
    None
}

#[derive(Clone, Copy)]
enum DirectRelation {
    Lt,
    Le,
    Eq,
    Ne,
}

struct DirectWordFact {
    args: Vec<Rc<Term>>,
    relation: DirectRelation,
    swapped: bool,
    lemma: &'static str,
    proof: Rc<Term>,
}

fn direct_word_fact(b: &BvTermBuilder<'_>, cx: &Cx, fact: &LocalFact) -> Option<DirectWordFact> {
    let three = |args: Vec<&Rc<Term>>| {
        (args.len() == 3).then(|| args.into_iter().cloned().collect::<Vec<_>>())
    };
    let decoded = crate::inductive::decoded(&fact.ty);
    let ty: &Type = match (&*decoded, &fact.ty) {
        (Type::Id { .. }, Type::El { .. }) => &decoded,
        _ => &fact.ty,
    };
    match ty {
        Type::Id { ty: carrier, level, lhs, rhs } => {
            for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
                for test in ["unsigned_lt_bit", "unsigned_le_bit", "eq_bit"] {
                    let Some(args) =
                        named_args(b.elab, side, &format!("bitvec::BitVec::{test}")).and_then(three)
                    else {
                        continue;
                    };
                    let Some(yes) = b.bool_flag(flag) else { continue };
                    let (relation, swapped, lemma) = match (test, yes) {
                        ("unsigned_lt_bit", true) => (DirectRelation::Lt, false, "bitvec_omega::unsigned_true"),
                        ("unsigned_lt_bit", false) => (DirectRelation::Le, true, "bitvec_omega::unsigned_false"),
                        ("unsigned_le_bit", true) => (DirectRelation::Le, false, "bitvec_omega::unsigned_le_true"),
                        ("unsigned_le_bit", false) => (DirectRelation::Lt, true, "bitvec_omega::unsigned_le_false"),
                        (_, true) => (DirectRelation::Eq, false, "bitvec_omega::equal_true"),
                        (_, false) => (DirectRelation::Ne, false, "bitvec_omega::equal_false"),
                    };
                    let proof = if flipped {
                        b.eq_sym(carrier, level, lhs, rhs, Rc::clone(&fact.term))
                    } else {
                        Rc::clone(&fact.term)
                    };
                    return Some(DirectWordFact {
                        args,
                        relation,
                        swapped,
                        lemma,
                        proof,
                    });
                }
            }
            let width = b.word_width(cx, ty)?;
            Some(DirectWordFact {
                args: vec![width, Rc::clone(lhs), Rc::clone(rhs)],
                relation: DirectRelation::Eq,
                swapped: false,
                lemma: "bitvec_omega::toNat_of_eq",
                proof: Rc::clone(&fact.term),
            })
        }
        Type::El { tm, .. } => {
            for (test, relation, lemma) in [
                ("unsigned_lt", DirectRelation::Lt, "bitvec_omega::unsigned_lt_prop"),
                ("unsigned_le", DirectRelation::Le, "bitvec_omega::unsigned_le_prop"),
            ] {
                if let Some(args) =
                    named_args(b.elab, tm, &format!("bitvec::BitVec::{test}")).and_then(three)
                {
                    return Some(DirectWordFact {
                        args,
                        relation,
                        swapped: false,
                        lemma,
                        proof: Rc::clone(&fact.term),
                    });
                }
            }
            direct_negated_word_fact(b, cx, fact)
        }
        _ => direct_negated_word_fact(b, cx, fact),
    }
}

fn direct_negated_word_fact(
    b: &BvTermBuilder<'_>,
    cx: &Cx,
    fact: &LocalFact,
) -> Option<DirectWordFact> {
    let domain = negated_domain(b.elab, cx, &fact.ty)?;
    let decoded = crate::inductive::decoded(&domain).into_owned();
    if let Type::El { tm, .. } = &decoded {
        for (test, relation, lemma) in [
            ("unsigned_le", DirectRelation::Lt, "bitvec_omega::unsigned_not_le_prop"),
            ("unsigned_lt", DirectRelation::Le, "bitvec_omega::unsigned_not_lt_prop"),
        ] {
            if let Some(args) =
                named_args(b.elab, tm, &format!("bitvec::BitVec::{test}")).filter(|a| a.len() == 3)
            {
                if b.elab.key_of(lemma).is_none() {
                    return None;
                }
                return Some(DirectWordFact {
                    args: args.into_iter().cloned().collect(),
                    relation,
                    swapped: true,
                    lemma,
                    proof: Rc::clone(&fact.term),
                });
            }
        }
    }
    let Type::Id { lhs, rhs, .. } = &decoded else { return None };
    let width = b.word_width(cx, &decoded)?;
    Some(DirectWordFact {
        args: vec![width, Rc::clone(lhs), Rc::clone(rhs)],
        relation: DirectRelation::Ne,
        swapped: false,
        lemma: "bitvec_omega::toNat_ne_of_ne",
        proof: Rc::clone(&fact.term),
    })
}

fn direct_window_check(
    b: &BvTermBuilder<'_>,
    fact: &LocalFact,
) -> Option<(Vec<Rc<Term>>, bool, Rc<Term>)> {
    let Type::Id { ty: carrier, level, lhs, rhs } = &fact.ty else { return None };
    for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(args) = named_args(b.elab, side, "word_fits::window_fits") else { continue };
        if args.len() != 3 {
            continue;
        }
        let Some(yes) = b.bool_flag(flag) else { continue };
        let lemma = if yes {
            "word_fits::window_fits_sound"
        } else {
            "word_fits::window_fits_false"
        };
        if b.elab.key_of(lemma).is_none() {
            return None;
        }
        let proof = if flipped {
            b.eq_sym(carrier, level, lhs, rhs, Rc::clone(&fact.term))
        } else {
            Rc::clone(&fact.term)
        };
        return Some((args.into_iter().cloned().collect(), yes, proof));
    }
    None
}

fn direct_fits_type(b: &mut BvTermBuilder<'_>, tm: &Rc<Term>) -> Option<Rc<Type>> {
    if let Some(args) = named_args(b.elab, tm, "bitvec_bounds::Nat::fits")
        && let [n, w] = args.as_slice()
    {
        let top = b.nat_pow2(w).ok()?;
        return b.nat_lt_ty(n, &top).ok();
    }
    if let Some(args) = named_args(b.elab, tm, "bitvec_bounds::BitVec::fits")
        && let [width, x, w] = args.as_slice()
    {
        let tn = b.to_nat(width, x).ok()?;
        let top = b.nat_pow2(w).ok()?;
        return b.nat_lt_ty(&tn, &top).ok();
    }
    None
}

fn direct_width_bridges<'a>(
    walk: &mut DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    expected: &Type,
    facts: &[LocalFact],
) {
    for fact in facts {
        let Type::El { tm, .. } = &fact.ty else { continue };
        if let Some(fits_ty) = direct_fits_type(b, tm) {
            walk.push_bridge("__bv_fits", fits_ty, Rc::clone(&fact.term));
        }
    }
    for (constant, value_str) in WIDTH_CONSTANTS {
        let Some(key) = walk.elab.key_of(constant) else { continue };
        let Some(info) = walk.elab.names.global(&key) else { continue };
        let abs = info.abs;
        let mentioned = type_mentions_global(expected, abs)
            || facts.iter().any(|f| type_mentions_global(&f.ty, abs));
        if !mentioned {
            continue;
        }
        let Ok(val) = value_str.parse::<i128>() else { continue };
        let Ok(const_tm) = b.global(constant) else { continue };
        let val_tm = b.nat_lit(val);
        let eq_ty = b.nat_eq_ty(&const_tm, &val_tm);
        let proof = b.nat_refl(&val_tm);
        walk.push_bridge("__bv_width", eq_ty, proof);
    }
}

fn direct_comparison_value_bridge<'a>(
    walk: &mut DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    i: usize,
) {
    let node = walk.nodes[i].clone();
    let DirectKind::Value(lemma_tag, c, syn) = &node.kind else { return };
    let eq_ty = b.nat_eq_ty(&node.to_nat, c);
    if walk.bridges.iter().any(|br| *br.ty == *eq_ty) {
        return;
    }
    let lemma = if *lemma_tag == "ofNat_row" {
        "bitvec::BitVec::toNat_ofNat"
    } else {
        "bitvec_nat::toNat_word_of_nat"
    };
    let bound_tm = if let DirectNatSyn::Lit(cv) = syn {
        if let Some(w) = node.width_lit
            && (w >= 127 || *cv < (1i128 << w))
        {
            Some(b.triv())
        } else {
            None
        }
    } else {
        let Ok(top) = b.nat_pow2(&node.width) else { return };
        let Ok(lt_ty) = b.nat_lt_ty(c, &top) else { return };
        let mark = (walk.elab.pass.warnings.borrow().len(), walk.elab.attempt.goal_arena.mark());
        let proved = walk.elab.generated_scope(|me| {
            Checking(me).elab_omega(walk.cx, "omega", &lt_ty, &Level::Zero, walk.span)
        });
        match proved {
            Ok(tm) => Some(Rc::new(tm)),
            Err(_) => {
                walk.elab.pass.warnings.borrow_mut().truncate(mark.0);
                walk.elab.attempt.goal_arena.rollback(mark.1);
                None
            }
        }
    };
    if let Some(bound_tm) = bound_tm
        && let Ok(proof) = b.call(lemma, &[node.width, Rc::clone(c), bound_tm])
    {
        walk.push_bridge("__bv_compare_value", eq_ty, proof);
    }
}

fn push_alias(cx: &mut Cx, name: String, ty: Rc<Type>, proof: Rc<Term>) {
    cx.aliases.push(Rc::new(Alias {
        name,
        depth: cx.names.len(),
        term: proof,
        ty: (*ty).clone(),
        level: Level::Zero,
        skel: None,
        spliced: None,
        shifted: Default::default(),
    }));
}

fn build_range_cx<'a>(walk: &DirectWalk<'a>, b: &mut BvTermBuilder<'a>) -> Result<Cx, String> {
    let mut cx = walk.cx.clone();
    for (i, node) in walk.nodes.iter().enumerate() {
        if matches!(node.kind, DirectKind::Leaf | DirectKind::Defined(..)) {
            let top = b.nat_pow2(&node.width)?;
            let ty = b.nat_lt_ty(&node.to_nat, &top)?;
            let proof = b.call(
                "bitvec::BitVec::toNat_lt_pow",
                &[Rc::clone(&node.width), Rc::clone(&node.word)],
            )?;
            push_alias(&mut cx, format!("__bv_range_{i}"), ty, proof);
        }
    }
    Ok(cx)
}

fn build_prelude_cx<'a>(walk: &DirectWalk<'a>, b: &mut BvTermBuilder<'a>) -> Result<Cx, String> {
    let mut cx = build_range_cx(walk, b)?;
    for br in &walk.bridges {
        push_alias(&mut cx, br.name.clone(), Rc::clone(&br.ty), Rc::clone(&br.proof));
    }
    Ok(cx)
}

fn plan_for_direct<'a>(
    walk: &DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    stated: &[DirectStatedBound],
    nodes: &[usize],
) -> Result<Vec<DirectObligation>, String> {
    let mut e = DirectEmitter::new(walk, stated);
    let mut seen = HashSet::new();
    for &n in nodes {
        e.plan(b, n, &mut seen)?;
    }
    Ok(e.obligations)
}

fn holds_direct<'a>(
    walk: &DirectWalk<'a>,
    b: &mut BvTermBuilder<'a>,
    o: &DirectObligation,
) -> bool {
    if let Some(ref check) = o.closed {
        return check.holds();
    }
    let Ok(prelude_cx) = build_prelude_cx(walk, b) else { return false };
    let mark = (walk.elab.pass.warnings.borrow().len(), walk.elab.attempt.goal_arena.mark());
    let ok = walk
        .elab
        .generated_scope(|me| Checking(me).elab_omega(&prelude_cx, "omega", &o.ty, &Level::Zero, walk.span))
        .is_ok();
    walk.elab.pass.warnings.borrow_mut().truncate(mark.0);
    walk.elab.attempt.goal_arena.rollback(mark.1);
    ok
}

fn filter_relevant_local_facts(
    elab: &Elaborator,
    expected: &Type,
    all: &[LocalFact],
) -> Vec<usize> {
    let is_non_neg_pi = |ty: &Type| match ty {
        Type::Pi { cod, .. } => {
            !matches!(&**cod, Type::El { tm, .. } if named_args(elab, tm, "logic::False").is_some())
                && !matches!(&**cod, Type::Empty { .. } | Type::SEmpty { .. })
        }
        _ => false,
    };
    let fvars: Vec<Option<HashSet<u32>>> = all
        .iter()
        .map(|f| if is_non_neg_pi(&f.ty) { None } else { Some(free_vars_of_type(&f.ty)) })
        .collect();
    let mut reach = free_vars_of_type(expected);
    if reach.is_empty() {
        if let Some(last_vars) = fvars.iter().rev().flatten().find(|s| !s.is_empty()) {
            reach = last_vars.clone();
        } else {
            return (0..all.len()).collect();
        }
    }
    for _ in 0..2 {
        let mut next = reach.clone();
        for fv in fvars.iter().flatten() {
            if !fv.is_empty() && !fv.is_disjoint(&reach) {
                next.extend(fv.iter().copied());
            }
        }
        if next.len() == reach.len() {
            break;
        }
        reach = next;
    }
    fvars
        .iter()
        .enumerate()
        .filter_map(|(i, fv_opt)| {
            let fv = fv_opt.as_ref()?;
            fv.is_subset(&reach).then_some(i)
        })
        .collect()
}

fn direct_restated_binder(k: usize, name: &str) -> String {
    if name.contains('.') {
        format!("__bv_fact{k}")
    } else {
        name.to_string()
    }
}

fn direct_hidden_roots(fact_names: &[String], restated: &[(String, Type, Rc<Term>)]) -> Vec<String> {
    let mut roots: Vec<String> = Vec::new();
    for (name, _, _) in restated {
        let Some((root, _)) = name.split_once('.') else { continue };
        if roots.iter().any(|r| r == root) {
            continue;
        }
        let prefix = format!("{root}.");
        let all = fact_names
            .iter()
            .filter(|f| f.starts_with(&prefix))
            .all(|f| restated.iter().any(|(r, _, _)| r == f));
        if all {
            roots.push(root.to_string());
        }
    }
    roots
}

/// Direct kernel `Term` bridge for word equalities, comparisons, guards, and
/// `fits` goals. Returns `None` when `expected` is not a bridgeable goal.
pub(crate) fn try_bridge_goal_direct(
    elab: &Elaborator,
    cx: &Cx,
    expected: &Type,
    span: Span,
) -> Option<R<Term>> {
    let mut b = BvTermBuilder::new(elab)?;
    if let Some(res) = try_guard_goal_direct(&mut b, cx, expected, span) {
        return Some(res);
    }
    if let Type::El { tm, .. } = expected
        && let Some(sub_ty) = direct_fits_type(&mut b, tm)
    {
        return Some(Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span));
    }
    if let Some(domain) = negated_domain(elab, cx, expected)
        && elab.key_of("bitvec_omega::word_ne").is_some()
    {
        let decoded = crate::inductive::decoded(&domain).into_owned();
        if let Type::Id { lhs, rhs, .. } = &decoded
            && let Some(width) = b.word_width(cx, &decoded)
        {
            return Some((|| {
                let a_tn = b.to_nat(&width, lhs).map_err(|msg| ElabError::Elab { msg, span })?;
                let b_tn = b.to_nat(&width, rhs).map_err(|msg| ElabError::Elab { msg, span })?;
                let sub_ty = b.not_ty(b.nat_eq_ty(&a_tn, &b_tn));
                let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
                let proof = b
                    .call("bitvec_omega::word_ne", &[width, Rc::clone(lhs), Rc::clone(rhs), Rc::new(sub_tm)])
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                Ok((*proof).clone())
            })());
        }
    }
    if let Type::Id { ty: carrier, level, lhs, rhs } = expected {
        for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
            if let Some(args) = named_args(elab, side, "bitvec::BitVec::unsigned_lt_bit")
                && let [n, a, bt] = args.as_slice()
                && let Some(yes) = b.bool_flag(flag)
            {
                let (n, a, bt) = (Rc::clone(n), Rc::clone(a), Rc::clone(bt));
                return Some((|| {
                    let av = b.to_nat(&n, &a).map_err(|msg| ElabError::Elab { msg, span })?;
                    let bv = b.to_nat(&n, &bt).map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_ty = if yes { b.nat_lt_ty(&av, &bv) } else { b.nat_le_ty(&bv, &av) }
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
                    let lemma = if yes {
                        "bitvec_omega::unsigned_of_true"
                    } else {
                        "bitvec_omega::unsigned_of_false"
                    };
                    let mut proof = b
                        .call(lemma, &[n, a, bt, Rc::new(sub_tm)])
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    if flipped {
                        proof = b.eq_sym(carrier, level, rhs, lhs, proof);
                    }
                    Ok((*proof).clone())
                })());
            }
        }
    }
    if let Type::El { tm, .. } = expected {
        for (test, strict) in [("unsigned_lt", true), ("unsigned_le", false)] {
            if let Some(args) = named_args(elab, tm, &format!("bitvec::BitVec::{test}"))
                && let [n, a, bt] = args.as_slice()
            {
                let (n, a, bt) = (Rc::clone(n), Rc::clone(a), Rc::clone(bt));
                return Some((|| {
                    let av = b.to_nat(&n, &a).map_err(|msg| ElabError::Elab { msg, span })?;
                    let bv = b.to_nat(&n, &bt).map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_ty = if strict { b.nat_lt_ty(&av, &bv) } else { b.nat_le_ty(&av, &bv) }
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
                    let lemma = format!("bitvec_omega::{test}_of_nat");
                    let proof = b
                        .call(&lemma, &[n, a, bt, Rc::new(sub_tm)])
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    Ok((*proof).clone())
                })());
            }
        }
        return None;
    }
    if let Type::Id { ty: carrier, level, lhs, rhs } = expected {
        for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
            if let Some(args) = named_args(elab, side, "bitvec::BitVec::unsigned_le_bit")
                && let [n, a, bt] = args.as_slice()
                && let Some(yes) = b.bool_flag(flag)
            {
                let (n, a, bt) = (Rc::clone(n), Rc::clone(a), Rc::clone(bt));
                return Some((|| {
                    let av = b.to_nat(&n, &a).map_err(|msg| ElabError::Elab { msg, span })?;
                    let bv = b.to_nat(&n, &bt).map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_ty = if yes { b.nat_le_ty(&av, &bv) } else { b.nat_lt_ty(&bv, &av) }
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
                    let lemma = if yes {
                        "bitvec_omega::unsigned_le_of_true"
                    } else {
                        "bitvec_omega::unsigned_le_of_false"
                    };
                    let mut proof = b
                        .call(lemma, &[n, a, bt, Rc::new(sub_tm)])
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    if flipped {
                        proof = b.eq_sym(carrier, level, rhs, lhs, proof);
                    }
                    Ok((*proof).clone())
                })());
            }
        }
        let width = b.word_width(cx, expected)?;
        for (flipped, word, other) in [(false, lhs, rhs), (true, rhs, lhs)] {
            if let Some(args) = named_args(elab, other, "bitvec::BitVec::ofNat")
                && let [_, c] = args.as_slice()
            {
                let (word, c) = (Rc::clone(word), Rc::clone(c));
                return Some((|| {
                    let wv = b.to_nat(&width, &word).map_err(|msg| ElabError::Elab { msg, span })?;
                    let sub_ty = b.nat_eq_ty(&wv, &c);
                    let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
                    let mut proof = b
                        .call("bitvec_omega::word_eq_value", &[width, word, c, Rc::new(sub_tm)])
                        .map_err(|msg| ElabError::Elab { msg, span })?;
                    if flipped {
                        proof = b.eq_sym(carrier, level, rhs, lhs, proof);
                    }
                    Ok((*proof).clone())
                })());
            }
        }
        return Some((|| {
            let av = b.to_nat(&width, lhs).map_err(|msg| ElabError::Elab { msg, span })?;
            let bv = b.to_nat(&width, rhs).map_err(|msg| ElabError::Elab { msg, span })?;
            let sub_ty = b.nat_eq_ty(&av, &bv);
            let sub_tm = Checking(elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
            let proof = b
                .call("bitvec_omega::word_eq", &[width, Rc::clone(lhs), Rc::clone(rhs), Rc::new(sub_tm)])
                .map_err(|msg| ElabError::Elab { msg, span })?;
            Ok((*proof).clone())
        })());
    }
    None
}

fn guard_connective_direct(elab: &Elaborator, g: &Rc<Term>) -> bool {
    [
        "bool::Bool::and",
        "bool::Bool::or",
        "bool::Bool::not",
        "bitvec::BitVec::eq_bit",
    ]
    .iter()
    .any(|name| named_args(elab, g, name).is_some())
}

fn try_guard_goal_direct(
    b: &mut BvTermBuilder<'_>,
    cx: &Cx,
    expected: &Type,
    span: Span,
) -> Option<R<Term>> {
    let Type::Id { ty: carrier, level, lhs, rhs } = expected else { return None };
    for (flipped, side, flag) in [(false, lhs, rhs), (true, rhs, lhs)] {
        let Some(yes) = b.bool_flag(flag) else { continue };
        if !guard_connective_direct(b.elab, side) {
            continue;
        }
        let mut fresh = 0usize;
        return Some((|| {
            let mut proof = guard_proof_direct(b, cx, side, yes, &mut fresh, span)?;
            if flipped {
                proof = b.eq_sym(carrier, level, rhs, lhs, proof);
            }
            Ok((*proof).clone())
        })());
    }
    None
}

fn guard_proof_direct(
    b: &mut BvTermBuilder<'_>,
    cx: &Cx,
    g: &Rc<Term>,
    yes: bool,
    fresh: &mut usize,
    span: Span,
) -> R<Rc<Term>> {
    if let Some(args) = named_args(b.elab, g, "bool::Bool::and")
        && let [x, y] = args.as_slice()
    {
        let (x, y) = (Rc::clone(x), Rc::clone(y));
        if yes {
            let px = guard_proof_direct(b, cx, &x, true, fresh, span)?;
            let py = guard_proof_direct(b, cx, &y, true, fresh, span)?;
            return b
                .call("bitvec_omega::guard_and_true", &[x, y, px, py])
                .map_err(|msg| ElabError::Elab { msg, span });
        } else {
            let h = format!("__bv_guard{}", *fresh);
            *fresh += 1;
            let dom = b.bool_eq_ty(&x, &b.bool_lit(true));
            let mut inner = cx.clone();
            inner.push(h, (*dom).clone(), Level::Zero);
            let y_s = Rc::new(y.shift_local(1));
            let py = guard_proof_direct(b, &inner, &y_s, false, fresh, span)?;
            let lam = Rc::new(Term::Lam {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom,
                body: py,
            });
            return b
                .call("bitvec_omega::guard_and_false", &[x, y, lam])
                .map_err(|msg| ElabError::Elab { msg, span });
        }
    }
    if let Some(args) = named_args(b.elab, g, "bool::Bool::or")
        && let [x, y] = args.as_slice()
    {
        let (x, y) = (Rc::clone(x), Rc::clone(y));
        if yes {
            let h = format!("__bv_guard{}", *fresh);
            *fresh += 1;
            let dom = b.bool_eq_ty(&x, &b.bool_lit(false));
            let mut inner = cx.clone();
            inner.push(h, (*dom).clone(), Level::Zero);
            let y_s = Rc::new(y.shift_local(1));
            let py = guard_proof_direct(b, &inner, &y_s, true, fresh, span)?;
            let lam = Rc::new(Term::Lam {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom,
                body: py,
            });
            return b
                .call("bitvec_omega::guard_or_true", &[x, y, lam])
                .map_err(|msg| ElabError::Elab { msg, span });
        } else {
            let px = guard_proof_direct(b, cx, &x, false, fresh, span)?;
            let py = guard_proof_direct(b, cx, &y, false, fresh, span)?;
            return b
                .call("bitvec_omega::guard_or_false", &[x, y, px, py])
                .map_err(|msg| ElabError::Elab { msg, span });
        }
    }
    if let Some(args) = named_args(b.elab, g, "bool::Bool::not")
        && let [x] = args.as_slice()
    {
        let x = Rc::clone(x);
        let px = guard_proof_direct(b, cx, &x, !yes, fresh, span)?;
        let lemma = if yes {
            "bitvec_omega::guard_not_true"
        } else {
            "bitvec_omega::guard_not_false"
        };
        return b
            .call(lemma, &[x, px])
            .map_err(|msg| ElabError::Elab { msg, span });
    }
    if let Some(args) = named_args(b.elab, g, "bitvec::BitVec::eq_bit")
        && let [n, a, bt] = args.as_slice()
    {
        let (n, a, bt) = (Rc::clone(n), Rc::clone(a), Rc::clone(bt));
        let av = b.to_nat(&n, &a).map_err(|msg| ElabError::Elab { msg, span })?;
        let bv = b.to_nat(&n, &bt).map_err(|msg| ElabError::Elab { msg, span })?;
        let eq_ty = b.nat_eq_ty(&av, &bv);
        let sub_ty = if yes { eq_ty } else { b.not_ty(eq_ty) };
        let sub_tm = Checking(b.elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
        let lemma = if yes {
            "bitvec_omega::guard_eq_true"
        } else {
            "bitvec_omega::guard_eq_false"
        };
        return b
            .call(lemma, &[n, a, bt, Rc::new(sub_tm)])
            .map_err(|msg| ElabError::Elab { msg, span });
    }
    let sub_ty = b.bool_eq_ty(g, &b.bool_lit(yes));
    let sub_tm = Checking(b.elab).elab_bv_omega(cx, &sub_ty, &Level::Zero, span)?;
    Ok(Rc::new(sub_tm))
}

fn check_closed_or_prove<'a>(
    elab: &'a Elaborator,
    cx: &Cx,
    b: &BvTermBuilder<'a>,
    o: &DirectObligation,
    span: Span,
) -> R<Rc<Term>> {
    if let Some(ref check) = o.closed {
        if check.holds() {
            return Ok(b.triv());
        }
        return Err(ElabError::Elab {
            msg: "`trivial` could not prove closed side condition".into(),
            span,
        });
    }
    let tm = elab.generated_scope(|me| Checking(me).elab_omega(cx, "omega", &o.ty, &Level::Zero, span))?;
    Ok(Rc::new(tm))
}

/// Build the generalized telescope (`inner_cx`, `binder_tys`, `pats_at_m`, `m`, `total_added`)
/// for a set of generalized word nodes (`given` or `subjects`).
fn build_generalized_scope<'a>(
    base_cx: &Cx,
    walk: &DirectWalk<'a>,
    e: &DirectEmitter<'_, 'a>,
    b: &mut BvTermBuilder<'a>,
    nodes: &[usize],
    restated: &[(String, Type, Rc<Term>)],
    hidden_roots: &[String],
) -> Result<(Cx, Vec<(Rc<Type>, Level)>, Vec<(Term, Term)>, u32, u32), String> {
    let m = nodes.len() as u32;
    let mut inner = base_cx.clone();
    let mut binder_tys: Vec<(Rc<Type>, Level)> = Vec::new();
    let mut pats_at_m: Vec<(Term, Term)> = Vec::new();

    // 1. Nat variables `__bv_w{n}` for each generalized word.
    // Longest / most nested terms first so outer `toNat` matches before inner.
    for (j, &n) in nodes.iter().enumerate() {
        let var_at_m = Term::Var(LocalVar(m - 1 - (j as u32)));
        for tn in &walk.nodes[n].to_nat_terms {
            pats_at_m.push((tn.shift_local(m - 1), var_at_m.clone()));
        }
        let nat_ty = b.nat_ty();
        inner.push(format!("__bv_w{n}"), (*nat_ty).clone(), Level::Zero);
        binder_tys.push((nat_ty, Level::Zero));
    }

    // 2. Facts `__bv_h{n}: __bv_w{n} + Q_n = P_n`.
    for (j, &n) in nodes.iter().enumerate() {
        let total = binder_tys.len() as u32;
        let w_var = Term::var_rc(total - 1 - (j as u32));
        let (p, q) = &e.forms[n];
        let p_tm = Rc::new(e.form_term(b, p)?.shift_local(total));
        let q_tm = Rc::new(e.form_term(b, q)?.shift_local(total));
        let lhs = b.nat_add(&w_var, &q_tm)?;
        let eq_ty = b.nat_eq_ty(&lhs, &p_tm);
        inner.push(format!("__bv_h{n}"), (*eq_ty).clone(), Level::Zero);
        binder_tys.push((eq_ty, Level::Zero));
    }

    // 3. Generalized bridges.
    for br in &walk.bridges {
        let total = binder_tys.len() as u32;
        let gen_ty = Rc::new(generalize_type(&br.ty, &pats_at_m, m, total));
        inner.push(br.name.clone(), (*gen_ty).clone(), Level::Zero);
        binder_tys.push((gen_ty, Level::Zero));
    }

    // 4. Generalized restated facts.
    for (k, (name, ty, _)) in restated.iter().enumerate() {
        let total = binder_tys.len() as u32;
        let gen_ty = Rc::new(generalize_type(ty, &pats_at_m, m, total));
        inner.push(direct_restated_binder(k, name), (*gen_ty).clone(), Level::Zero);
        binder_tys.push((gen_ty, Level::Zero));
    }

    // 5. Hidden roots (`True`).
    for root in hidden_roots {
        let unit = b.unit_ty();
        inner.push(root.clone(), (*unit).clone(), Level::Zero);
        binder_tys.push((unit, Level::Zero));
    }

    let total_added = binder_tys.len() as u32;
    Ok((inner, binder_tys, pats_at_m, m, total_added))
}

/// Run a single direct `bv_omega` attempt without rendering, parsing, or
/// surface-elaborating proof source.
pub(crate) fn solve_direct_attempt(
    elab: &Elaborator,
    cx: &Cx,
    expected: &Type,
    lvl: &Level,
    span: Span,
    careful: bool,
    opaque: &[Rc<Term>],
    wrapped: &[Rc<Term>],
) -> R<DirectAttempt> {
    let mut b = BvTermBuilder::new(elab).ok_or_else(|| ElabError::Elab {
        msg: "`bv_omega` direct templates unavailable".into(),
        span,
    })?;

    let unfolded = if mentions_word(elab, expected) {
        None
    } else {
        unfolded_proposition(elab, cx, expected, |ty| mentions_word(elab, ty))
    };
    let expected_read = unfolded.as_ref().unwrap_or(expected);
    let aliased = aliased_goal(elab, cx, expected_read);
    let expected_read = aliased.as_ref().unwrap_or(expected_read);

    if let Some(res) = try_bridge_goal_direct(elab, cx, expected_read, span) {
        return Ok(DirectAttempt::Proved(res?));
    }

    let mut walk = DirectWalk {
        elab,
        cx,
        span,
        atoms: Vec::new(),
        nodes: Vec::new(),
        found: Vec::new(),
        stated: Vec::new(),
        defined: Vec::new(),
        defining: Vec::new(),
        bridges: Vec::new(),
        splits: Vec::new(),
        opaque: opaque.to_vec(),
        wrapped: wrapped.to_vec(),
    };

    let all_facts = local_fact_entries(elab, cx);
    let mut optimistic = false;
    let fact_indices: Vec<usize> = if !careful && all_facts.len() > 8 {
        let filtered = filter_relevant_local_facts(elab, expected_read, &all_facts);
        if !filtered.is_empty() && filtered.len() < all_facts.len() {
            optimistic = true;
            filtered
        } else {
            (0..all_facts.len()).collect()
        }
    } else {
        (0..all_facts.len()).collect()
    };
    let facts_in_scope: Vec<LocalFact> = all_facts
        .into_iter()
        .enumerate()
        .filter(|(i, _)| fact_indices.binary_search(i).is_ok())
        .map(|(_, f)| f)
        .collect();

    let worded_facts = facts_in_scope.iter().any(|f| mentions_word(elab, &f.ty));
    for fact in &facts_in_scope {
        direct_stated_words(elab, &fact.ty, &mut walk.stated);
        if let Some((word, proof, value)) = direct_definition(&b, fact)
            && !walk.defined.iter().any(|(w, _, _)| terms_same_atom(w, &word))
        {
            walk.defined.push((word, proof, value));
        }
    }
    walk.scan_type(&mut b, expected_read)
        .map_err(|msg| ElabError::Elab { msg, span })?;
    let mut subjects: Vec<usize> = std::mem::take(&mut walk.found);
    subjects.extend(
        walk.nodes
            .iter()
            .enumerate()
            .filter_map(|(i, n)| (!n.is_leaf()).then_some(i)),
    );
    let stated = direct_stated_bounds(&mut walk, &mut b, &facts_in_scope);

    // Optimistic direct goal (`toNat(w) = r` or `toNat(w) = a - b`).
    if !careful
        && walk.bridges.is_empty()
        && let Some((n, flipped, target)) = direct_goal_direct(&mut walk, &mut b, expected_read)
    {
        let mut e = DirectEmitter::new(&walk, &stated);
        let mut seen = HashSet::new();
        e.plan(&mut b, n, &mut seen)
            .map_err(|msg| ElabError::Elab { msg, span })?;
        match &target {
            DirectTarget::Whole(syn, _) => {
                e.plan_syn(&mut b, syn, &mut seen)
                    .map_err(|msg| ElabError::Elab { msg, span })?;
            }
            DirectTarget::Diff(sa, _, sb, _) => {
                e.plan_syn(&mut b, sa, &mut seen)
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                e.plan_syn(&mut b, sb, &mut seen)
                    .map_err(|msg| ElabError::Elab { msg, span })?;
            }
        }
        let prelude_cx = build_prelude_cx(&walk, &mut b)
            .map_err(|msg| ElabError::Elab { msg, span })?;
        let mut failed_obligations = Vec::new();
        for i in 0..e.obligations.len() {
            if elab.policy.probe_deadline.is_some_and(|d| std::time::Instant::now() >= d) {
                return Err(ElabError::Elab {
                    msg: "`bv_omega` exceeded the probe time limit".into(),
                    span,
                });
            }
            match check_closed_or_prove(elab, &prelude_cx, &b, &e.obligations[i], span) {
                Ok(tm) => e.obligation_proofs[i] = Some(tm),
                Err(err) => {
                    if elab.attempt.goal_arena.restart_requested() {
                        return Err(err);
                    }
                    failed_obligations.push((e.obligation_info(i), err));
                }
            }
        }
        if !failed_obligations.is_empty() {
            let error = failed_obligations[0].1.clone();
            return Ok(DirectAttempt::Failed {
                retry: true,
                wrapping: Vec::new(),
                failed_obligations,
                error,
            });
        }
        let fact_tm = e.fact(&mut b, n).map_err(|msg| ElabError::Elab { msg, span })?;
        let (p, q) = e.forms[n].clone();
        let value = Rc::clone(&walk.nodes[n].to_nat);
        let p_tm = e.form_term(&mut b, &p).map_err(|msg| ElabError::Elab { msg, span })?;
        let proof = match &target {
            DirectTarget::Whole(syn, r_tm) => {
                let hr = e.reify(&mut b, syn).map_err(|msg| ElabError::Elab { msg, span })?;
                let mut pr = b
                    .call("bitvec_omega::fact_value", &[Rc::clone(&value), p_tm, Rc::clone(r_tm), fact_tm, hr])
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                if flipped {
                    pr = b.nat_sym(&value, r_tm, pr);
                }
                pr
            }
            DirectTarget::Diff(sa, a_tm, sb, b_tm) => {
                let ha = e.reify(&mut b, sa).map_err(|msg| ElabError::Elab { msg, span })?;
                let hb = e.reify(&mut b, sb).map_err(|msg| ElabError::Elab { msg, span })?;
                let q_tm = e.form_term(&mut b, &q).map_err(|msg| ElabError::Elab { msg, span })?;
                let mut pr = b
                    .call(
                        "bitvec_omega::fact_diff",
                        &[Rc::clone(&value), q_tm, p_tm, Rc::clone(a_tm), Rc::clone(b_tm), fact_tm, ha, hb],
                    )
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                if flipped {
                    let diff_tm = b.nat_sub(a_tm, b_tm).map_err(|msg| ElabError::Elab { msg, span })?;
                    pr = b.nat_sym(&value, &diff_tm, pr);
                }
                pr
            }
        };
        return Ok(DirectAttempt::Proved((*proof).clone()));
    }

    direct_width_bridges(&mut walk, &mut b, expected_read, &facts_in_scope);

    let fact_names: Vec<String> = facts_in_scope.iter().map(|f| f.name.clone()).collect();
    let fact_types: Vec<Type> = facts_in_scope.iter().map(|f| f.ty.clone()).collect();
    let mut restated: Vec<(String, Type, Rc<Term>)> = Vec::new();
    let mut pending = facts_in_scope;
    let mut wrapping: Vec<(Rc<Term>, String, Option<String>)> = Vec::new();

    loop {
        let mut refused = Vec::new();
        let mut taken = false;
        for fact in pending {
            let check = direct_window_check(&b, &fact);
            let compared = if check.is_some() {
                None
            } else {
                direct_word_fact(&b, cx, &fact)
            };
            let is_comparison = compared.is_some() || check.is_some();
            if !is_comparison && !is_nat_relation(elab, cx, &fact.ty) {
                continue;
            }
            let before = walk.snapshot();
            if let Some((args, fits, proof)) = check {
                let w64 = b.nat_lit(64);
                for operand in &args {
                    if let Some(i) = walk
                        .word(&mut b, &w64, operand, None)
                        .map_err(|msg| ElabError::Elab { msg, span })?
                    {
                        walk.found.push(i);
                        direct_comparison_value_bridge(&mut walk, &mut b, i);
                    }
                }
                let [base, len, limit] = args.as_slice() else {
                    walk.restore(before);
                    continue;
                };
                let bt = b.to_nat(&w64, base).map_err(|msg| ElabError::Elab { msg, span })?;
                let lt_ = b.to_nat(&w64, len).map_err(|msg| ElabError::Elab { msg, span })?;
                let mt = b.to_nat(&w64, limit).map_err(|msg| ElabError::Elab { msg, span })?;
                let sum = b.nat_add(&bt, &lt_).map_err(|msg| ElabError::Elab { msg, span })?;
                let (ty, lemma) = if fits {
                    (
                        b.nat_le_ty(&sum, &mt).map_err(|msg| ElabError::Elab { msg, span })?,
                        "word_fits::window_fits_sound",
                    )
                } else {
                    (
                        b.nat_lt_ty(&mt, &sum).map_err(|msg| ElabError::Elab { msg, span })?,
                        "word_fits::window_fits_false",
                    )
                };
                let br_proof = b
                    .call(lemma, &[Rc::clone(base), Rc::clone(len), Rc::clone(limit), proof])
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                walk.push_bridge("__bv_compare", ty, br_proof);
            }
            if let Some(wf) = compared {
                let [n, a, bt] = wf.args.as_slice() else { continue };
                for operand in [a, bt] {
                    if let Some(i) = walk
                        .word(&mut b, n, operand, None)
                        .map_err(|msg| ElabError::Elab { msg, span })?
                    {
                        walk.found.push(i);
                        direct_comparison_value_bridge(&mut walk, &mut b, i);
                    }
                }
                let at = b.to_nat(n, a).map_err(|msg| ElabError::Elab { msg, span })?;
                let btv = b.to_nat(n, bt).map_err(|msg| ElabError::Elab { msg, span })?;
                let (x, y) = if wf.swapped { (&btv, &at) } else { (&at, &btv) };
                let ty = match wf.relation {
                    DirectRelation::Lt => b.nat_lt_ty(x, y).map_err(|msg| ElabError::Elab { msg, span })?,
                    DirectRelation::Le => b.nat_le_ty(x, y).map_err(|msg| ElabError::Elab { msg, span })?,
                    DirectRelation::Eq => b.nat_eq_ty(x, y),
                    DirectRelation::Ne => b.not_ty(b.nat_eq_ty(x, y)),
                };
                let br_proof = b
                    .call(wf.lemma, &[Rc::clone(n), Rc::clone(a), Rc::clone(bt), wf.proof])
                    .map_err(|msg| ElabError::Elab { msg, span })?;
                walk.push_bridge("__bv_compare", ty, br_proof);
            }
            if !is_comparison {
                walk.scan_type(&mut b, &fact.ty)
                    .map_err(|msg| ElabError::Elab { msg, span })?;
            }
            let mut found = std::mem::take(&mut walk.found);
            found.extend((before.nodes.len()..walk.nodes.len()).filter(|&i| !walk.nodes[i].is_leaf()));
            if !is_comparison
                && walk.bridges.len() == before.bridges.len()
                && !found.iter().any(|&n| !walk.nodes[n].is_leaf())
            {
                walk.restore(before);
                continue;
            }
            let old_obs = {
                // Plan against `before` snapshot without copying the whole walk twice.
                let cur = walk.snapshot();
                walk.restore(before.clone());
                let res = plan_for_direct(&walk, &mut b, &stated, &subjects);
                walk.restore(cur);
                res.map_err(|msg| ElabError::Elab { msg, span })?
            };
            let mut all = subjects.clone();
            all.extend(found.iter().copied());
            let new_obs: Vec<DirectObligation> = plan_for_direct(&walk, &mut b, &stated, &all)
                .map_err(|msg| ElabError::Elab { msg, span })?
                .into_iter()
                .filter(|o| !old_obs.iter().any(|prev| *prev.ty == *o.ty))
                .collect();
            optimistic |= !careful && !new_obs.is_empty();
            let failed = if careful {
                new_obs.iter().find(|o| !holds_direct(&walk, &mut b, o))
            } else {
                None
            };
            if let Some(o) = failed {
                let n = o.node;
                if matches!(walk.nodes[n].kind, DirectKind::Add(..) | DirectKind::Sub(..))
                    && let Some(wl) = walk.nodes[n].width_lit
                    && !wrapping.iter().any(|(w, _, _)| terms_same_atom(w, &walk.nodes[n].word))
                {
                    let word_str = elab
                        .spell_term_source(cx, &walk.nodes[n].word)
                        .unwrap_or_else(|| elab.display_rough_term(cx, &walk.nodes[n].word, &[]));
                    let sum = matches!(walk.nodes[n].kind, DirectKind::Add(..))
                        .then(|| wl.to_string());
                    wrapping.push((Rc::clone(&walk.nodes[n].word), word_str, sum));
                }
            }
            if failed.is_none() {
                subjects.extend(found);
                taken = true;
                if !is_comparison {
                    restated.push((fact.name, fact.ty, fact.term));
                }
            } else {
                walk.restore(before);
                refused.push(fact);
            }
        }
        if !taken || refused.is_empty() {
            break;
        }
        pending = refused;
    }

    if walk.nodes.is_empty() {
        if worded_facts || mentions_word(elab, expected_read) {
            let tm = elab.generated_scope(|me| Checking(me).elab_omega(cx, "omega", expected, lvl, span))?;
            return Ok(DirectAttempt::Proved(tm));
        }
        return Err(ElabError::Elab {
            msg: "`bv_omega` got stuck: found no `toNat` of a word in the goal or unsigned comparison in scope; use `omega`".into(),
            span,
        });
    }

    subjects.retain(|&n| !walk.nodes[n].is_leaf());
    subjects.sort_unstable();
    subjects.dedup();

    let hidden_roots = direct_hidden_roots(&fact_names, &restated);
    let mut e = DirectEmitter::new(&walk, &stated);

    let node_mentioned_in = |n: usize, tys: &[&Type]| -> bool {
        walk.nodes[n]
            .to_nat_terms
            .iter()
            .any(|tn| tys.iter().any(|ty| ty.mentions_local(tn)))
    };

    let bridge_tys: Vec<&Type> = walk.bridges.iter().map(|br| &*br.ty).collect();
    let restated_tys: Vec<&Type> = restated.iter().map(|(_, ty, _)| ty).collect();
    let mentioned_in_bridges_or_restated = |n: usize| {
        if let DirectKind::Value(_, _, DirectNatSyn::Lit(_)) = walk.nodes[n].kind {
            return false;
        }
        node_mentioned_in(n, &bridge_tys) || node_mentioned_in(n, &restated_tys)
    };
    let hypothesis_words: Vec<usize> = subjects
        .iter()
        .copied()
        .filter(|&n| mentioned_in_bridges_or_restated(n))
        .collect();

    let mut stages: Vec<(Vec<usize>, std::ops::Range<usize>)> = Vec::new();
    let mut seen = HashSet::new();
    for (k, &h) in hypothesis_words.iter().enumerate() {
        let from = e.obligations.len();
        e.plan(&mut b, h, &mut seen)
            .map_err(|msg| ElabError::Elab { msg, span })?;
        stages.push((hypothesis_words[..k].to_vec(), from..e.obligations.len()));
    }
    let from = e.obligations.len();
    for &n in &subjects {
        e.plan(&mut b, n, &mut seen)
            .map_err(|msg| ElabError::Elab { msg, span })?;
    }
    stages.push((hypothesis_words.clone(), from..e.obligations.len()));
    stages.retain(|(_, range)| !range.is_empty());

    let fact_ty_refs: Vec<&Type> = fact_types.iter().collect();
    e.choose_atoms(&|n| node_mentioned_in(n, &bridge_tys) || node_mentioned_in(n, &fact_ty_refs));

    let range_cx = build_range_cx(&walk, &mut b)
        .map_err(|msg| ElabError::Elab { msg, span })?;
    let prelude_cx = build_prelude_cx(&walk, &mut b)
        .map_err(|msg| ElabError::Elab { msg, span })?;

    if subjects.is_empty() {
        let res = elab.generated_scope(|me| {
            Checking(me).elab_omega(&prelude_cx, "omega", expected, lvl, span)
        });
        return match res {
            Ok(tm) => Ok(DirectAttempt::Proved(tm)),
            Err(error) => {
                if elab.attempt.goal_arena.restart_requested() {
                    return Err(error);
                }
                Ok(DirectAttempt::Failed {
                    retry: optimistic,
                    wrapping,
                    failed_obligations: Vec::new(),
                    error,
                })
            }
        };
    }

    // Solve each stage's obligations directly in kernel Terms (no And bundling!).
    let mut failed_obligations: Vec<(DirectObligationInfo, ElabError)> = Vec::new();
    for (given, range) in &stages {
        if given.is_empty() {
            for i in range.clone() {
                if elab.policy.probe_deadline.is_some_and(|d| std::time::Instant::now() >= d) {
                    return Err(ElabError::Elab {
                        msg: "`bv_omega` exceeded the probe time limit".into(),
                        span,
                    });
                }
                match check_closed_or_prove(elab, &prelude_cx, &b, &e.obligations[i], span) {
                    Ok(tm) => e.obligation_proofs[i] = Some(tm),
                    Err(err) => {
                        if elab.attempt.goal_arena.restart_requested() {
                            return Err(err);
                        }
                        failed_obligations.push((e.obligation_info(i), err));
                    }
                }
            }
        } else {
            if !failed_obligations.is_empty() {
                // Earlier stage obligations failed, so `fact(n)` for `given` cannot be built yet.
                break;
            }
            let (stage_cx, binder_tys, pats_at_m, m, total_added) = build_generalized_scope(
                &range_cx,
                &walk,
                &e,
                &mut b,
                given,
                &restated,
                &hidden_roots,
            )
            .map_err(|msg| ElabError::Elab { msg, span })?;
            let mut stage_args: Vec<Rc<Term>> = Vec::with_capacity(binder_tys.len());
            for &n in given {
                stage_args.push(Rc::clone(&walk.nodes[n].to_nat));
            }
            for &n in given {
                stage_args.push(e.fact(&mut b, n).map_err(|msg| ElabError::Elab { msg, span })?);
            }
            for br in &walk.bridges {
                stage_args.push(Rc::clone(&br.proof));
            }
            for (_, _, term) in &restated {
                stage_args.push(Rc::clone(term));
            }
            for _ in &hidden_roots {
                stage_args.push(b.triv());
            }

            for i in range.clone() {
                if elab.policy.probe_deadline.is_some_and(|d| std::time::Instant::now() >= d) {
                    return Err(ElabError::Elab {
                        msg: "`bv_omega` exceeded the probe time limit".into(),
                        span,
                    });
                }
                let o = &e.obligations[i];
                if let Some(ref check) = o.closed {
                    if check.holds() {
                        e.obligation_proofs[i] = Some(b.triv());
                        continue;
                    }
                    failed_obligations.push((
                        e.obligation_info(i),
                        ElabError::Elab {
                            msg: "`trivial` could not prove closed side condition".into(),
                            span,
                        },
                    ));
                    continue;
                }
                let gen_ty = generalize_type(&o.ty, &pats_at_m, m, total_added);
                let res = elab.generated_scope(|me| {
                    Checking(me).elab_omega(&stage_cx, "omega", &gen_ty, &Level::Zero, span)
                });
                match res {
                    Ok(body_tm) => {
                        let applied = apply_telescope(
                            &o.ty,
                            &Level::Zero,
                            &binder_tys,
                            gen_ty,
                            body_tm,
                            &stage_args,
                        );
                        e.obligation_proofs[i] = Some(Rc::new(applied));
                    }
                    Err(err) => {
                        if elab.attempt.goal_arena.restart_requested() {
                            return Err(err);
                        }
                        failed_obligations.push((e.obligation_info(i), err));
                    }
                }
            }
        }
    }

    if !failed_obligations.is_empty() {
        let error = failed_obligations[0].1.clone();
        return Ok(DirectAttempt::Failed {
            retry: optimistic,
            wrapping,
            failed_obligations,
            error,
        });
    }

    // Prove the generalized goal in `goal_cx` and apply to `subjects`' facts.
    let (goal_cx, binder_tys, pats_at_m, m, total_added) = build_generalized_scope(
        &range_cx,
        &walk,
        &e,
        &mut b,
        &subjects,
        &restated,
        &hidden_roots,
    )
    .map_err(|msg| ElabError::Elab { msg, span })?;
    let gen_expected = generalize_type(expected_read, &pats_at_m, m, total_added);
    let goal_body = match elab.generated_scope(|me| {
        Checking(me).elab_omega(&goal_cx, "omega", &gen_expected, lvl, span)
    }) {
        Ok(tm) => tm,
        Err(error) => {
            if elab.attempt.goal_arena.restart_requested() {
                return Err(error);
            }
            return Ok(DirectAttempt::Failed {
                retry: optimistic,
                wrapping,
                failed_obligations: Vec::new(),
                error,
            });
        }
    };

    let mut goal_args: Vec<Rc<Term>> = Vec::with_capacity(binder_tys.len());
    for &n in &subjects {
        goal_args.push(Rc::clone(&walk.nodes[n].to_nat));
    }
    for &n in &subjects {
        goal_args.push(e.fact(&mut b, n).map_err(|msg| ElabError::Elab { msg, span })?);
    }
    for br in &walk.bridges {
        goal_args.push(Rc::clone(&br.proof));
    }
    for (_, _, term) in &restated {
        goal_args.push(Rc::clone(term));
    }
    for _ in &hidden_roots {
        goal_args.push(b.triv());
    }

    let term = apply_telescope(expected_read, lvl, &binder_tys, gen_expected, goal_body, &goal_args);
    Ok(DirectAttempt::Proved(term))
}
