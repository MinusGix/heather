//! The **value instantiation** of [`Dom`]: conversion over the environment
//! machine (docs/kernel/nbe-conversion-design.md §13).
//!
//! A weak head normal form is a [`Val`]/[`VTy`], and a sub-structure is a
//! closure. Two numbers travel with every sub-structure, and they are what
//! makes the shared arms typecheck against a domain where weakening is free
//! and instantiation is not:
//!
//! - **`home`** — the Γ-length of the scope the closure is written in;
//! - **`sat`** — the Γ-length at which it *is* a type (or a term), so that
//!   `sat - home` binders are still pending.
//!
//! The syntax domain conflates the two, because de Bruijn arithmetic does:
//! `t.shift_local(2)` both weakens `t` past two binders and leaves it a
//! perfectly good body under them. At values those are different operations —
//! weakening costs nothing (variables are levels) while a pending binder
//! costs an environment cell — so a carrier that says only "one binder deep"
//! is ambiguous the moment the scope it came from is not the scope it is read
//! in. `elim_W`'s step telescope is where that bites: it weakens the `W` type
//! by two and then reads it as a codomain under one more binder.
//!
//! Everything else follows the trait's own account. Two things are worth
//! naming because they are where this instantiation stops being mechanical:
//!
//! - [`Values::wf_step_telescope`] and the two motive instantiations do *not*
//!   rebuild ch. 04's schemas out of domain constructors. They take the
//!   closure's own `(environment, syntax)` apart, hand the **syntax** to the
//!   shared function in [`crate::term`] / [`crate::rec`], and evaluate the
//!   result in that same environment extended by the freshly pushed binders.
//!   The schemas are one source shared with `typing.rs`; a value-domain
//!   transcription would be another copy of `nth` and a place for the two
//!   to drift.
//! - The layer-m arms weaken L or Ψ, and a captured environment does not
//!   weaken itself: [`Values::under_tele_ty`] is where `value::shift` is
//!   paid, and it is paid only there.

use crate::rc::Rc;

use crate::eval::Eval;
use crate::level::Level;
use crate::rec;
use crate::subst::{GlobalEntry, GlobalSubst};
use crate::term::{
    iwf_children_ty, iwf_motive_scrut_ty, iwf_step_telescope, m_out_ty, m_step_ty, wf_step_telescope, CtxShape,
    IWfSig, MSig, GlobalVar, LocalCtx, LocalLevel, LocalVar, Term, Type,
};
use crate::value::{
    self, shift::Outer, Elim, Head, PiAnn, SigAnn, SumAnn, SumAnnRef, TmClo, TyClo, VMSig, VNeTy,
    VNeutral, VSubst, VTy, Val, ValueArena,
};

use crate::typing::ity::{ITy, Sel};

use super::super::{Conv, Env, Spelled, R, NC};
use super::{Dom, IWfSigC, MSigC, TmView, TyView};

/// The value domain: `Conv<'v, Values>` is the kernel's conversion checker.
pub(crate) struct Values;

// ---------------------------------------------------------------------------
// Carriers
// ---------------------------------------------------------------------------

/// A type sub-structure: a closure plus the two scope lengths of the module
/// docs.
#[derive(Clone)]
pub(crate) struct TyC<'v> {
    clo: &'v TyClo<'v>,
    home: u32,
    sat: u32,
}

/// [`TyC<'v>`] for terms.
#[derive(Clone)]
pub(crate) struct TmC<'v> {
    clo: &'v TmClo<'v>,
    home: u32,
    sat: u32,
}

/// The scope a code recursor's Γ-scoped raw syntax is read in: the
/// environment the elimination stored when it was built.
#[derive(Clone)]
pub(crate) struct RecEnv<'v>(value::Env<'v>);

fn glen<'v>(env: &Env<'v>) -> u32 {
    env.len
}

#[cfg(test)]
mod closed_nat_depth_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU64;

    fn doubling_nat(
        leaf_count: u64,
        depth: u32,
    ) -> Rc<value::program::ContextProgram<()>> {
        let mut program = value::program::ContextProgram::run(
            (),
            NonZeroU64::new(leaf_count).unwrap(),
        );
        for _ in 0..depth {
            program = value::program::ContextProgram::compose(Rc::clone(&program), program);
        }
        program
    }

    fn nat_run<'v>(
        arena: &'v value::ValueArena<'v>,
        program: Rc<value::program::ContextProgram<()>>,
        tail: &'v TmClo<'v>,
    ) -> TmC<'v> {
        TmC {
            clo: arena.tm(TmClo::val(arena.val(Val::NatRun { program, tail }))),
            home: 0,
            sat: 0,
        }
    }

    fn compare_nat_runs(
        left: Rc<value::program::ContextProgram<()>>,
        right: Rc<value::program::ContextProgram<()>>,
        fuel: u64,
    ) -> R {
        let psi = crate::term::GlobalCtx::default();
        let gamma = LocalCtx::nil();
        let arena = value::ValueArena::new();
        let env = Env::new(&arena, &psi, &gamma, crate::layer::Layer::Prog);
        let tail = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let left = nat_run(&arena, left, tail);
        let right = nat_run(&arena, right, tail);
        let ty = TyC::value(&env, arena.vty(VTy::Nat));
        Conv::<Values>::new(fuel, &psi).tm(&env, &left, &right, &ty, &Level::Zero)
    }

    #[test]
    fn type_identity_fast_path_is_scope_sensitive() {
        let arena = value::ValueArena::new();
        let body = Type::El {
            level: Level::Zero,
            tm: Rc::new(Term::Var(LocalVar(0))),
        };
        let clo = arena.ty(TyClo::new(value::Env::empty(), Rc::new(body)));
        let a = TyC { clo, home: 2, sat: 3 };
        let same = TyC { clo, home: 2, sat: 3 };
        let other_home = TyC { clo, home: 1, sat: 3 };
        let other_sat = TyC { clo, home: 2, sat: 4 };

        let mut memo = crate::syntax_eq::PairMemo::default();
        assert!(Values::ty_eq_fast(&a, &same, &mut memo));
        assert!(!Values::ty_eq_fast(&a, &other_home, &mut memo));
        assert!(!Values::ty_eq_fast(&a, &other_sat, &mut memo));
    }

    #[test]
    fn syntactic_closure_fast_path_needs_same_env_and_equal_body() {
        let arena = value::ValueArena::new();
        let body = || {
            Rc::new(Type::El { level: Level::Zero, tm: Rc::new(Term::Var(LocalVar(0))) })
        };
        let held = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let rho = value::Env::empty().push(&arena, held);
        let a = TyC { clo: arena.ty(TyClo::new(rho, body())), home: 2, sat: 3 };
        let mut memo = crate::syntax_eq::PairMemo::default();

        // Distinct closures, same environment spine, α-equal bodies: a hit.
        let equal = TyC { clo: arena.ty(TyClo::new(rho, body())), home: 2, sat: 3 };
        assert!(Values::ty_eq_fast(&a, &equal, &mut memo));

        // A different environment need not denote the same type, even with
        // an equal body — and equal *content* under a different spine node
        // is deliberately not inspected (the head pointer is the test).
        let other_env = TyC {
            clo: arena.ty(TyClo::new(
                value::Env::empty().push(&arena, held),
                body(),
            )),
            home: 2,
            sat: 3,
        };
        assert!(!Values::ty_eq_fast(&a, &other_env, &mut memo));

        // An identity environment has no spine to differ in: built twice,
        // by its length or by pushing each variable, it is one environment.
        let pushed = value::Env::empty().push(&arena, arena.var(LocalLevel(0)));
        let id = TyC { clo: arena.ty(TyClo::new(pushed, body())), home: 2, sat: 3 };
        let again = TyC { clo: arena.ty(TyClo::new(value::Env::identity(1), body())), home: 2, sat: 3 };
        assert!(Values::ty_eq_fast(&id, &again, &mut memo));
        assert!(!Values::ty_eq_fast(&a, &id, &mut memo));

        // A different body is never a hit; scope metadata still gates.
        let other_body = TyC { clo: arena.ty(TyClo::new(rho, Rc::new(Type::Nat))), home: 2, sat: 3 };
        assert!(!Values::ty_eq_fast(&a, &other_body, &mut memo));
        let other_scope = TyC { clo: arena.ty(TyClo::new(rho, body())), home: 2, sat: 4 };
        assert!(!Values::ty_eq_fast(&a, &other_scope, &mut memo));

        // The term side takes the same shortcut.
        let t = || Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(0)))));
        let rho = value::Env::empty().push(&arena, arena.var(LocalLevel(0)));
        let ta = TmC { clo: arena.tm(TmClo::syn(rho, t())), home: 2, sat: 3 };
        let tb = TmC { clo: arena.tm(TmClo::syn(rho, t())), home: 2, sat: 3 };
        assert!(tm_identity(&arena, &ta, &tb, &mut memo));
    }

    #[test]
    fn weakened_closure_is_the_same_closure() {
        let arena = value::ValueArena::new();
        let mut memo = crate::syntax_eq::PairMemo::default();
        // `S(x0)` in `ρ = (z)` against `S(x1)` in `ρ, y`: one value, `S(z)`.
        let z = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let rho = value::Env::empty().push(&arena, z);
        let y = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let succ = |v| Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(v)))));
        let short = TmC { clo: arena.tm(TmClo::syn(rho, succ(0))), home: 1, sat: 1 };
        let long = TmC { clo: arena.tm(TmClo::syn(rho.push(&arena, y), succ(1))), home: 1, sat: 1 };
        assert!(tm_identity(&arena, &short, &long, &mut memo));
        assert!(tm_identity(&arena, &long, &short, &mut memo));

        // The longer body reading the new entry is another value.
        let reads_new = TmC { clo: arena.tm(TmClo::syn(rho.push(&arena, y), succ(0))), home: 1, sat: 1 };
        assert!(!tm_identity(&arena, &short, &reads_new, &mut memo));
        // So is an extension of a different environment, entry for entry
        // the same values or not: the prefix is compared by identity.
        let other = value::Env::empty().push(&arena, z).push(&arena, y);
        let elsewhere = TmC { clo: arena.tm(TmClo::syn(other, succ(1))), home: 1, sat: 1 };
        assert!(!tm_identity(&arena, &short, &elsewhere, &mut memo));

        // Pending binders stay fixed: under one, `x0` is that binder on
        // both sides and `x1` is the capture, renumbered past the new entry.
        let pair = |a, b| Rc::new(Term::AppAt { fun: Rc::new(Term::Var(LocalVar(a))), arg: Rc::new(Term::Var(LocalVar(b))) });
        let under = TmC { clo: arena.tm(TmClo::syn(rho, pair(0, 1))), home: 1, sat: 2 };
        let under_long = TmC { clo: arena.tm(TmClo::syn(rho.push(&arena, y), pair(0, 2))), home: 1, sat: 2 };
        assert!(tm_identity(&arena, &under, &under_long, &mut memo));
        let shifted_bound = TmC { clo: arena.tm(TmClo::syn(rho.push(&arena, y), pair(1, 2))), home: 1, sat: 2 };
        assert!(!tm_identity(&arena, &under, &shifted_bound, &mut memo));
    }

    #[test]
    fn term_identity_fast_path_is_scope_sensitive() {
        let arena = value::ValueArena::new();
        let mut memo = crate::syntax_eq::PairMemo::default();
        let body = Term::Succ(Rc::new(Term::Zero));
        let clo = arena.tm(TmClo::syn(value::Env::empty(), Rc::new(body)));
        let a = TmC { clo, home: 2, sat: 3 };
        let same = TmC { clo, home: 2, sat: 3 };
        let other_home = TmC { clo, home: 1, sat: 3 };
        let other_sat = TmC { clo, home: 2, sat: 4 };

        assert!(tm_identity(&arena, &a, &same, &mut memo));
        assert!(!tm_identity(&arena, &a, &other_home, &mut memo));
        assert!(!tm_identity(&arena, &a, &other_sat, &mut memo));

        // The carriers are terms at scope 3 (`sat`), so they are compared in
        // a context of three entries: a shorter one trips `open_tm`'s scope
        // assertion.
        let psi = crate::term::GlobalCtx::default();
        let nat = || Rc::new(Type::Nat);
        let gamma = LocalCtx::nil()
            .extended(nat(), Level::Zero)
            .extended(nat(), Level::Zero)
            .extended(nat(), Level::Zero);
        let arena = value::ValueArena::new();
        let env = Env::new(&arena, &psi, &gamma, crate::layer::Layer::Prog);
        let ty = TyC::value(&env, arena.vty(VTy::Nat));
        assert_eq!(Conv::<Values>::new(1, &psi).tm(&env, &a, &same, &ty, &Level::Zero), Ok(()));
        assert_eq!(
            Conv::<Values>::new(1, &psi).tm(&env, &a, &other_home, &ty, &Level::Zero),
            Err(crate::conv::ConvError::OutOfFuel)
        );
    }

    #[test]
    fn suspended_identity_counts_pending_binders_and_only_reads_used_captures() {
        let arena = ValueArena::new();
        let mut memo = crate::syntax_eq::PairMemo::default();
        let z = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let same_z = arena.tm(TmClo::val(arena.val(Val::Zero)));
        let x = arena.var(LocalLevel(0));
        let y = arena.var(LocalLevel(1));
        let rho = |outer, inner| value::Env::empty().push(&arena, outer).push(&arena, inner);
        let body = Rc::new(Term::AppAt {
            fun: Rc::new(Term::Var(LocalVar(3))),
            arg: Rc::new(Term::Var(LocalVar(1))),
        });
        let mk = |env, sat| TmC {
            clo: arena.tm(TmClo::syn(env, Rc::clone(&body))), home: 2, sat,
        };
        // Under two pending binders x3 reads captured index 1; x1 is a
        // pending binder. Captured index 0 is unused and may differ.
        let a = mk(rho(z, x), 4);
        assert!(tm_identity(&arena, &a, &mk(rho(same_z, y), 4), &mut memo));
        assert!(!tm_identity(&arena, &a, &mk(rho(y, x), 4), &mut memo));
        assert!(!tm_identity(&arena, &a, &mk(rho(same_z, y), 3), &mut memo));
        assert!(!clo_identity(&arena, a.clo, mk(rho(same_z, y), 4).clo, 1, &mut 64, &mut memo));
        assert!(!clo_identity(&arena, a.clo, mk(rho(same_z, y), 4).clo, 2, &mut 0, &mut memo));
    }

    /// Only the captures a body reads are compared, so two spines of
    /// different lengths agree on a body that reads none past its pending
    /// binders — unless the body holds a weakening `wk^k_g`, which counts
    /// the whole spine's length, or reads a capture one side lacks.
    #[test]
    fn suspended_identity_ignores_spine_length_past_the_used_captures() {
        let arena = ValueArena::new();
        let mut memo = crate::syntax_eq::PairMemo::default();
        let x = arena.var(LocalLevel(0));
        let y = arena.var(LocalLevel(1));
        let short = value::Env::empty().push(&arena, x);
        let long = value::Env::empty().push(&arena, y).push(&arena, x);
        let mk = |env, body: &Rc<Term>| TmC { clo: arena.tm(TmClo::syn(env, Rc::clone(body))), home: 1, sat: 2 };
        // x0 is the pending binder: no capture is read.
        let pending = Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(0)))));
        assert!(tm_identity(&arena, &mk(short, &pending), &mk(long, &pending), &mut memo));
        // x1 reads capture 0, the same `x` on both sides.
        let inner = Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(1)))));
        assert!(tm_identity(&arena, &mk(short, &inner), &mk(long, &inner), &mut memo));
        // x2 reads capture 1, which only the long spine has.
        let outer = Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(2)))));
        assert!(!tm_identity(&arena, &mk(short, &outer), &mk(long, &outer), &mut memo));
        // An empty tail records no length: a reference to a closed global
        // is one value under either spine.
        let gamma = LocalCtx::nil();
        let empty = Rc::new(Term::GlobalTm { var: GlobalVar::index(0), subst: crate::term::LocalSubst::id(&gamma) });
        assert!(clo_identity(&arena, &TmClo::syn(short, Rc::clone(&empty)), &TmClo::syn(long, empty), 0, &mut 64, &mut memo));
        // A weakening counts the spine's length, whatever it reads.
        let wk = crate::term::LocalSubst {
            tail: crate::term::SubstTail::Wk { len: 0, ctx_var: GlobalVar::index(0) },
            terms: Vec::new(),
        };
        let tail = Rc::new(Term::GlobalTm { var: GlobalVar::index(1), subst: wk });
        assert!(!clo_identity(&arena, &TmClo::syn(short, Rc::clone(&tail)), &TmClo::syn(long, tail), 0, &mut 64, &mut memo));
    }

    #[test]
    fn suspended_nat_fold_identity_checks_every_component_without_reducing() {
        let psi = crate::term::GlobalCtx::default();
        let gamma = LocalCtx::nil();
        let arena = ValueArena::new();
        let mut memo = crate::syntax_eq::PairMemo::default();
        let env = Env::new(&arena, &psi, &gamma, crate::layer::Layer::Prog);
        let rho = value::Env::empty();
        let program = || value::program::ContextProgram::run((), NonZeroU64::new(u64::MAX).unwrap());
        let zero = || arena.tm(TmClo::val(arena.val(Val::Zero)));
        let head = || arena.tm(TmClo::val(arena.val(Val::NatRun { program: program(), tail: zero() })));
        let motive = || arena.ty(TyClo::new(rho, Rc::new(Type::Nat)));
        let base = || arena.tm(TmClo::syn(rho, Rc::new(Term::Zero)));
        let step = || arena.tm(TmClo::syn(rho, Rc::new(Term::Var(LocalVar(1)))));
        let fold = |head, level, motive, base, step| TmC::here(&env, arena.tm(TmClo::elim(
            head, arena.elim_cell(arena.elim_nat(value::ElimNatElim { level, motive, base, step })),
        )));
        let a = fold(head(), Level::Zero, motive(), base(), step());
        let b = fold(head(), Level::Zero, motive(), base(), step());
        // One conversion node suffices, even at the saturated numeral.
        let mut cv = Conv::<Values>::new(1, &psi);
        assert_eq!(cv.tm(&env, &a, &b, &Values::nat(&env), &Level::Zero), Ok(()));
        assert_eq!(cv.fuel, 0);
        for different in [
            fold(zero(), Level::Zero, motive(), base(), step()),
            fold(head(), Level::succ(Level::Zero), motive(), base(), step()),
            fold(head(), Level::Zero, arena.ty(TyClo::new(rho, Rc::new(Type::Ty(Level::Zero)))), base(), step()),
            fold(head(), Level::Zero, motive(), arena.tm(TmClo::syn(rho, Rc::new(Term::Succ(Rc::new(Term::Zero))))), step()),
            fold(head(), Level::Zero, motive(), base(), arena.tm(TmClo::syn(rho, Rc::new(Term::Var(LocalVar(0)))))),
        ] {
            assert!(!tm_identity(&arena, &a, &different, &mut memo));
        }
        // Captures in a motive still count *outside* its one pending binder.
        let ty = Rc::new(Type::El { level: Level::Zero, tm: Rc::new(Term::Var(LocalVar(1))) });
        let m1 = arena.ty(TyClo::new(rho.push(&arena, arena.var(LocalLevel(0))), Rc::clone(&ty)));
        let m2 = arena.ty(TyClo::new(rho.push(&arena, arena.var(LocalLevel(1))), ty));
        assert!(!ty_clo_identity(&arena, m1, m2, 1, &mut 64, &mut memo));
        let shifted = rho.with_gshift(1);
        let t = Rc::new(Term::GlobalTm { var: GlobalVar::index(0), subst: crate::term::LocalSubst::id(&gamma) });
        assert!(!clo_identity(&arena, &TmClo::syn(rho, Rc::clone(&t)), &TmClo::syn(shifted, t), 0, &mut 64, &mut memo));
    }

    #[test]
    fn query_scoped_syntax_memo_keeps_shared_neutral_dag_linear() {
        fn build(n: usize) -> Rc<Term> {
            let mut t = Rc::new(Term::Var(LocalVar(0)));
            for _ in 0..n {
                t = Rc::new(Term::ElimNat {
                    level: Level::Zero,
                    motive: Rc::new(Type::Nat),
                    base: Rc::clone(&t),
                    step: Rc::new(Term::Succ(Rc::new(Term::Var(LocalVar(0))))),
                    scrut: t,
                });
            }
            t
        }
        let n = 64usize;
        let (lhs, rhs) = (build(n), build(n));
        let gamma = LocalCtx::nil().extended(Rc::new(Type::Nat), Level::Zero);
        let psi = crate::term::GlobalCtx::default();
        let before = crate::stats::snapshot();
        assert_eq!(
            crate::conv::conv_term(&psi, &gamma, crate::layer::Layer::Prog, &lhs, &rhs, &Type::Nat, &Level::Zero, 10_000),
            Ok(())
        );
        let delta = crate::stats::snapshot().since(&before);
        // Without a query-scoped PairMemo, 64 levels visited ~10,000 syntax_eq_nodes (O(n^2)).
        // With one, each DAG level is visited O(1) times (~8*n).
        assert!(
            delta.syntax_eq_nodes < (n as u64) * 16,
            "expected linear syntax_eq_nodes for {n}-level DAG, got {}",
            delta.syntax_eq_nodes
        );
        assert!(delta.syntax_eq_memo_hits >= n as u64);
    }

    /// Comparing a redex-bound `let` chain (`(λ w. …)(f w w)`) against an
    /// `Rc`-shared DAG spelling (`f(w, w)`) must stay linear in `n`: `Eval`
    /// interns shared `Rc<Term>` closures via `ValueArena::tm_syn` and reuses
    /// bound argument closures via `ValueArena::tm_arg`
    /// (`issues/owned-fn-long-body-elaboration-cost.md`).
    #[test]
    fn shared_dag_vs_redex_chain_converts_in_linear_fuel() {
        let nat = Rc::new(Type::Nat);
        let nat_to_nat = Rc::new(Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::clone(&nat),
            cod: Rc::clone(&nat),
        });
        let f_ty = Rc::new(Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: Rc::clone(&nat),
            cod: Rc::clone(&nat_to_nat),
        });
        // Γ = (f : Nat -> Nat -> Nat, w0 : Nat)
        let gamma = LocalCtx::nil()
            .extended(f_ty, Level::Zero)
            .extended(Rc::clone(&nat), Level::Zero);
        let psi = crate::term::GlobalCtx::default();

        // RHS: `Rc`-shared DAG of depth 24 (`2^24` tree nodes).
        let n = 24usize;
        let f_rhs = Rc::new(Term::Var(LocalVar(1)));
        let mut rhs = Rc::new(Term::Var(LocalVar(0)));
        for _ in 0..n {
            let app1 = Rc::new(Term::AppAt { fun: Rc::clone(&f_rhs), arg: Rc::clone(&rhs) });
            rhs = Rc::new(Term::AppAt { fun: app1, arg: rhs });
        }

        // LHS: `n`-deep redex chain `(λ w1. (λ w2. … w_n)(f w1 w1))(f w0 w0)`.
        let mut lhs = Rc::new(Term::Var(LocalVar(0)));
        for k in (0..n).rev() {
            // Inside `k` binders, `f` is at index `1 + k`, current `w` at `0`.
            let f_k = Rc::new(Term::Var(LocalVar(1 + k as u32)));
            let w_k = Rc::new(Term::Var(LocalVar(0)));
            let step = Rc::new(Term::AppAt {
                fun: Rc::new(Term::AppAt { fun: f_k, arg: Rc::clone(&w_k) }),
                arg: w_k,
            });
            lhs = Rc::new(Term::AppAt {
                fun: Rc::new(Term::Lam {
                    dom_level: Level::Zero,
                    cod_level: Level::Zero,
                    dom: Rc::clone(&nat),
                    body: lhs,
                }),
                arg: step,
            });
        }

        // Without DAG closure sharing + Var canonicalization, 2^24 > 16M nodes
        // would exhaust 50_000 fuel immediately.
        assert_eq!(
            crate::conv::conv_term(
                &psi,
                &gamma,
                crate::layer::Layer::Prog,
                &lhs,
                &rhs,
                &Type::Nat,
                &Level::Zero,
                50_000,
            ),
            Ok(())
        );
    }

    /// `Env::scope_id` prevents a `Unit`-irrelevance memo verdict in one
    /// binder branch from leaking into a sibling `Nat` branch that shares the
    /// exact same `Rc<Term>` and `Env::identity(depth)`.
    #[test]
    fn memo_does_not_leak_unit_verdict_into_sibling_nat_branch() {
        let unit = Rc::new(Type::Unit { level: Level::Zero });
        let nat = Rc::new(Type::Nat);
        let mk_branch_ty = |dom: &Rc<Type>| {
            let fn_ty = Rc::new(Type::Pi {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: Rc::clone(dom),
                cod: Rc::clone(dom),
            });
            Rc::new(Type::Pi {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: fn_ty,
                cod: Rc::new(Type::Pi {
                    dom_level: Level::Zero,
                    cod_level: Level::Zero,
                    dom: Rc::clone(dom),
                    cod: Rc::new(Type::Pi {
                        dom_level: Level::Zero,
                        cod_level: Level::Zero,
                        dom: Rc::clone(dom),
                        cod: Rc::clone(dom),
                    }),
                }),
            })
        };
        let unit_branch_ty = mk_branch_ty(&unit);
        let nat_branch_ty = mk_branch_ty(&nat);
        let pair_ty = Type::Sigma {
            fst_level: Level::Zero,
            snd_level: Level::Zero,
            fst: Rc::clone(&unit_branch_ty),
            snd: Rc::clone(&nat_branch_ty),
        };
        // Shared `Rc<Term>` bodies `f(x)` (`Var(2) Var(1)`) and `f(y)` (`Var(2) Var(0)`).
        let fx = Rc::new(Term::AppAt {
            fun: Rc::new(Term::Var(LocalVar(2))),
            arg: Rc::new(Term::Var(LocalVar(1))),
        });
        let fy = Rc::new(Term::AppAt {
            fun: Rc::new(Term::Var(LocalVar(2))),
            arg: Rc::new(Term::Var(LocalVar(0))),
        });
        let wrap = |dom: &Rc<Type>, body: &Rc<Term>| {
            let fn_ty = Rc::new(Type::Pi {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: Rc::clone(dom),
                cod: Rc::clone(dom),
            });
            Rc::new(Term::Lam {
                dom_level: Level::Zero,
                cod_level: Level::Zero,
                dom: fn_ty,
                body: Rc::new(Term::Lam {
                    dom_level: Level::Zero,
                    cod_level: Level::Zero,
                    dom: Rc::clone(dom),
                    body: Rc::new(Term::Lam {
                        dom_level: Level::Zero,
                        cod_level: Level::Zero,
                        dom: Rc::clone(dom),
                        body: Rc::clone(body),
                    }),
                }),
            })
        };
        // LHS: `(λ f x y: Unit. f x, λ f x y: Nat. f x)`
        // RHS: `(λ f x y: Unit. f y, λ f x y: Nat. f y)`
        // First component converts by `Unit` irrelevance; second MUST fail.
        let lhs = Term::PairAt { fst: wrap(&unit, &fx), snd: wrap(&nat, &fx), ty: None };
        let rhs = Term::PairAt { fst: wrap(&unit, &fy), snd: wrap(&nat, &fy), ty: None };
        let psi = crate::term::GlobalCtx::default();
        let gamma = LocalCtx::nil();
        assert_eq!(
            crate::conv::conv_term(
                &psi,
                &gamma,
                crate::layer::Layer::Prog,
                &lhs,
                &rhs,
                &pair_ty,
                &Level::Zero,
                10_000,
            ),
            Err(crate::conv::ConvError::NotConvertible),
        );
    }

    #[test]
    fn independently_allocated_exponential_nat_dags_convert() {
        assert_eq!(compare_nat_runs(doubling_nat(1, 64), doubling_nat(1, 64), 80), Ok(()));
    }

    #[test]
    fn exponential_nat_prefix_preserves_unequal_residual_verdict() {
        let left = value::program::ContextProgram::compose(
            doubling_nat(1, 64),
            value::program::ContextProgram::run((), NonZeroU64::new(1).unwrap()),
        );
        let right = value::program::ContextProgram::compose(
            doubling_nat(1, 64),
            value::program::ContextProgram::run((), NonZeroU64::new(2).unwrap()),
        );
        assert_eq!(
            compare_nat_runs(left, right, 96),
            Err(crate::conv::ConvError::NotConvertible),
        );
    }

    /// A hostile near-match — two doubling DAGs whose leaves differ, so no
    /// node pair lines up — is decided by the lengths the programs carry:
    /// `2^64` against `2^65` is a refutation within a handful of
    /// inspections, not a walk that exhausts its fuel. (The
    /// bound itself is still exercised by mixed-context programs in
    /// `value::program`'s own tests.)
    #[test]
    fn a_wide_near_match_is_refuted_by_its_lengths() {
        assert_eq!(
            compare_nat_runs(doubling_nat(1, 64), doubling_nat(2, 64), 16),
            Err(crate::conv::ConvError::NotConvertible),
        );
    }
}

impl<'v> TyC<'v> {
    /// A sub-structure that is a type **here**, in `env`.
    fn here(env: &Env<'v>, clo: &'v TyClo<'v>) -> TyC<'v> {
        let n = glen(env);
        TyC { clo, home: n, sat: n }
    }

    /// A sub-structure under `k` of the carrier's own pending binders.
    fn under(env: &Env<'v>, clo: &'v TyClo<'v>, k: u32) -> TyC<'v> {
        let n = glen(env);
        TyC { clo, home: n, sat: n + k }
    }

    fn value(env: &Env<'v>, v: &'v VTy<'v>) -> TyC<'v> {
        TyC::here(env, env.arena.ty(TyClo::val(v)))
    }
}

impl<'v> TmC<'v> {
    fn here(env: &Env<'v>, clo: &'v TmClo<'v>) -> TmC<'v> {
        let n = glen(env);
        TmC { clo, home: n, sat: n }
    }

    fn under(env: &Env<'v>, clo: &'v TmClo<'v>, k: u32) -> TmC<'v> {
        let n = glen(env);
        TmC { clo, home: n, sat: n + k }
    }

    fn value(env: &Env<'v>, v: &'v Val<'v>) -> TmC<'v> {
        TmC::here(env, env.arena.tm(TmClo::val(v)))
    }
}

/// Apply a type closure to arguments, **without forcing**: a syntactic
/// closure extends its environment, anything else has no pending binders and
/// ignores them.
fn apply_ty_clo<'v>(
    arena: &'v ValueArena<'v>,
    c: &'v TyClo<'v>,
    args: &[&'v TmClo<'v>],
) -> &'v TyClo<'v> {
    if args.is_empty() {
        return c;
    }
    match c.as_syn() {
        Some((env, body)) => {
            arena.ty(TyClo::new(env.extend(arena, args), Rc::clone(body)))
        }
        None => c,
    }
}

fn apply_tm_clo<'v>(
    arena: &'v ValueArena<'v>,
    c: &'v TmClo<'v>,
    args: &[&'v TmClo<'v>],
) -> &'v TmClo<'v> {
    if args.is_empty() {
        return c;
    }
    match c.as_syn() {
        Some((env, body)) => {
            arena.tm(TmClo::syn(env.extend(arena, args), Rc::clone(body)))
        }
        None => c,
    }
}

/// Make a closure consume — and ignore — `by` more binders, innermost. This
/// is what `shift_local` means on the syntax side, and the reason it is a
/// shift *there* and a nothing *here* is that the body's own free indices
/// have to step over the new cells.
fn weaken_ty_clo<'v>(
    arena: &'v ValueArena<'v>,
    c: &'v TyClo<'v>,
    by: u32,
) -> &'v TyClo<'v> {
    if by == 0 {
        return c;
    }
    match c.as_syn() {
        Some((env, body)) => {
            arena.ty(TyClo::new(*env, Rc::new(body.shift_local(by))))
        }
        None => c,
    }
}

fn weaken_tm_clo<'v>(
    arena: &'v ValueArena<'v>,
    c: &'v TmClo<'v>,
    by: u32,
) -> &'v TmClo<'v> {
    if by == 0 {
        return c;
    }
    match c.as_syn() {
        Some((env, body)) => {
            arena.tm(TmClo::syn(*env, Rc::new(body.shift_local(by))))
        }
        None => c,
    }
}

/// Read a carrier in `env` with `pending` of its binders left for the caller:
/// supply the fresh neutrals of every binder between the carrier's home and
/// that point, weakening first if the carrier is older than the scope.
///
/// This is the one place the two numbers are spent, and it is total by
/// construction: `k` args are supplied for levels `home .. home + k`, which
/// are exactly the levels [`Env<'v>::push_entry`] assigned.
#[inline]
fn extend_vars<'v>(
    arena: &'v ValueArena<'v>,
    mut env: value::Env<'v>,
    from: u32,
    to: u32,
) -> value::Env<'v> {
    for l in from..to {
        env = env.push(arena, arena.var(LocalLevel(l)));
    }
    env
}

fn open_ty<'v>(env: &Env<'v>, c: &TyC<'v>, pending: u32) -> &'v TyClo<'v> {
    let want = glen(env) + pending;
    debug_assert!(c.sat <= want, "a type read in a scope shorter than the one it is a type at");
    let mut clo = c.clo;
    let mut sat = c.sat;
    if sat < want {
        clo = weaken_ty_clo(env.arena, clo, want - sat);
        sat = want;
    }
    let stop = sat.saturating_sub(pending).min(glen(env));
    if stop > c.home {
        if let Some((cenv, body)) = clo.as_syn() {
            clo = env.arena.ty(TyClo::new(
                extend_vars(env.arena, *cenv, c.home, stop),
                Rc::clone(body),
            ));
        }
    }
    clo
}

fn open_tm<'v>(env: &Env<'v>, c: &TmC<'v>, pending: u32) -> &'v TmClo<'v> {
    let want = glen(env) + pending;
    debug_assert!(c.sat <= want, "a term read in a scope shorter than the one it is a term at");
    let mut clo = c.clo;
    let mut sat = c.sat;
    if sat < want {
        clo = weaken_tm_clo(env.arena, clo, want - sat);
        sat = want;
    }
    let stop = sat.saturating_sub(pending).min(glen(env));
    if stop > c.home {
        if let Some((cenv, body)) = clo.as_syn() {
            clo = env.arena.tm(TmClo::syn(
                extend_vars(env.arena, *cenv, c.home, stop),
                Rc::clone(body),
            ));
        }
    }
    clo
}

/// Run the machine on the checker's own budget. Fuel is a single shared
/// account (design §6): the evaluator spends from it and hands back what is
/// left, so a reduction step and a comparison node cost one unit each.
///
/// The **depth** budget is shared the same way and for a more literal reason:
/// this call stands on conversion's own native frames, so the machine is told
/// how many there are and counts its re-entries on top of them
/// (docs/kernel/native-depth-budget-design.md). It is not handed back — the frames
/// are gone when the run returns.
fn run<'v, T>(
    cv: &mut Conv<'v, Values>,
    env: &Env<'v>,
    f: impl FnOnce(&mut Eval<'_, 'v>) -> Result<T, crate::reduce::OutOfFuel>,
) -> R<T> {
    let defs = cv.defs(env);
    let mut ev = Eval::new(cv.fuel, defs, env.gamma.base, env.arena);
    ev.set_scope(env.scope_id);
    ev.reserve_depth(cv.depth);
    let out = f(&mut ev);
    cv.fuel = ev.fuel();
    out.map_err(|_| crate::conv::ConvError::OutOfFuel)
}

pub(crate) fn run_r<'v, T>(
    cv: &mut Conv<'v, Values>,
    env: &Env<'v>,
    f: impl FnOnce(&mut Eval<'_, 'v>) -> R<T>,
) -> R<T> {
    let defs = cv.defs(env);
    let mut ev = Eval::new(cv.fuel, defs, env.gamma.base, env.arena);
    ev.set_scope(env.scope_id);
    ev.reserve_depth(cv.depth);
    let out = f(&mut ev);
    cv.fuel = ev.fuel();
    out
}

/// The definition at the head of a δ-stuck spine: at values it is one read,
/// because a glued neutral *is* the answer the syntactic `delta_head` walks a
/// spine to find (design §5).
fn glued<'v>(v: &&'v Val<'v>) -> Option<GlobalVar> {
    match &**v {
        Val::Neutral(n) if n.unfold.is_some() => match &n.head {
            Head::Global { var, .. } => Some(*var),
            _ => None,
        },
        _ => None,
    }
}

/// The neutral with its outermost elimination removed — an application's
/// function, an eliminator's scrutinee. The glued unfolding of the shorter
/// spine is recovered from the longer one's, which was built as exactly that
/// elimination applied to it.
fn spine_head<'v>(arena: &'v ValueArena<'v>, n: &VNeutral<'v>) -> &'v Val<'v> {
    let spine = n.spine.pop();
    if spine.is_empty() {
        match &n.head {
            Head::BoxedGlobalTy(c) => return arena.val(Val::BoxTy(Rc::clone(c))),
            Head::BoxedGlobalTm(c) => return arena.val(Val::BoxTm(Rc::clone(c))),
            Head::Stuck(v) => return *v,
            _ => {}
        }
    }
    let unfold = match n.unfold.map(TmClo::view) {
        Some(value::TmCloView::Elim { head, .. }) => Some(head),
        _ => None,
    };
    arena.val(Val::Neutral(arena.neutral(VNeutral {
        head: n.head.clone(),
        spine,
        unfold,
    })))
}

/// Scoped identity for terms, including bounded congruence of suspended
/// Nat folds and the syntactic closures that use their hypotheses. The
/// same pending binders must be opened on both sides.
fn tm_identity<'v>(
    arena: &'v ValueArena<'v>,
    a: &TmC<'v>,
    b: &TmC<'v>,
    memo: &mut crate::syntax_eq::PairMemo,
) -> bool {
    a.home == b.home && a.sat == b.sat
        && (std::ptr::eq(a.clo, b.clo)
            || match (a.clo.as_syn(), b.clo.as_syn()) {
                (Some((e1, b1)), Some((e2, b2))) => {
                    value::Env::ptr_eq(e1, e2) && (Rc::ptr_eq(b1, b2) || memo.eq_with(b1, b2))
                }
                _ => false,
            }
            || match (a.clo.as_syn(), b.clo.as_syn()) {
                (Some((e1, b1)), Some((e2, b2))) => weakened_identity(e1, b1, e2, b2, a.sat - a.home),
                _ => false,
            }
            // Ordinary closed computations retain the normal fuel/depth
            // path. Look through captures only for a branch with pending
            // binders or for an explicitly suspended elimination.
            || (a.sat > a.home || matches!((a.clo.view(), b.clo.view()), (value::TmCloView::Elim { .. }, value::TmCloView::Elim { .. })))
                && clo_identity(arena, a.clo, b.clo, a.sat - a.home, &mut 64, memo))
}

/// The most entries one environment may extend the other by for
/// [`weakened_identity`] to look: a bound on the prefix walk, far above the
/// handful of binders a predicate's body sits under.
const WEAKENED_IDENTITY_SPAN: u32 = 64;

/// Two syntactic closures that are one closure **weakened**: the longer
/// environment is the shorter one extended by `k` innermost entries, and
/// the longer one's body is the shorter one's shifted past them (above the
/// `pending` binders both bodies still have to open). That is the weakening
/// lemma at values: an environment extended by entries the body does not
/// read — the shift renumbers past exactly them — answers every lookup the
/// body makes as the shorter one does, so the two closures evaluate to the
/// same value, and a verdict about one is a verdict about the other.
///
/// The shape is what a predicate's body holds: `λm. m = w + 1` carries `w`
/// shifted under its binder, so the instance `(λm. m = w + 1)(t)` reads
/// `w↑` in `ρ, t` where the other side of a comparison reads `w` in `ρ`.
/// Without this test the two are compared structurally, and a chain of `∃`
/// projections whose predicates mention the previous witness, as their
/// receivers do, compares each witness once per path to it: twice per link
/// (issues/exists-chain-projection-types-copied.md).
///
/// The test is syntax: the shorter body shifted, against the longer one by
/// `==` (both linear in the shared size, `subst.rs`'s and `syntax_eq.rs`'s
/// memos), after the free-variable bounds have ruled out the pairs that
/// cannot be one shift apart without building anything.
fn weakened_identity<'v>(e1: &value::Env<'v>, b1: &Rc<Term>, e2: &value::Env<'v>, b2: &Rc<Term>, pending: u32) -> bool {
    let ((short, sb), (long, lb)) = match e1.len().cmp(&e2.len()) {
        std::cmp::Ordering::Less => ((e1, b1), (e2, b2)),
        std::cmp::Ordering::Greater => ((e2, b2), (e1, b1)),
        std::cmp::Ordering::Equal => return false,
    };
    let k = long.len() - short.len();
    if k > WEAKENED_IDENTITY_SPAN || !value::Env::ptr_eq(&long.prefix(short.len()), short) {
        return false;
    }
    let (us, ul) = (crate::bounds::term_local_use(sb), crate::bounds::term_local_use(lb));
    let bound = if us.bound > pending { us.bound + k } else { us.bound };
    if ul.bound != bound || ul.has_wk != us.has_wk {
        return false;
    }
    let shifted = sb.shift_local_above(k, pending);
    // `shifted` is a freshly allocated temporary dropped on return, so it
    // must use a local `PairMemo` rather than `Conv::syntax_memo` (ABA guard).
    shifted == **lb
}

// Bounded structural identity of suspended computations. Nat induction
// hypotheses can denote the same fold without forcing its literal scrutinee.
// `pending` binders are in the syntax but not yet in the captured environment.
// A miss always falls back to ordinary conversion.
fn clo_identity<'v>(
    arena: &'v ValueArena<'v>,
    a: &TmClo<'v>,
    b: &TmClo<'v>,
    pending: u32,
    budget: &mut u32,
    memo: &mut crate::syntax_eq::PairMemo,
) -> bool {
    if std::ptr::eq(a, b) { return true; }
    if *budget == 0 { return false; }
    *budget -= 1;
    if pending == 0 {
        if let Some((rho, body)) = a.as_syn()
            && let Term::Var(v) = &**body
            && let value::Lookup::Bound(x) = rho.lookup(arena, v.0)
        { return clo_identity(arena, x, b, 0, budget, memo); }
        if let Some((rho, body)) = b.as_syn()
            && let Term::Var(v) = &**body
            && let value::Lookup::Bound(y) = rho.lookup(arena, v.0)
        { return clo_identity(arena, a, y, 0, budget, memo); }
    }
    match (a.view(), b.view()) {
        (value::TmCloView::Syn { env: e1, body: b1 }, value::TmCloView::Syn { env: e2, body: b2 }) => {
            (Rc::ptr_eq(b1, b2) || memo.eq_with(b1, b2))
                && (value::Env::ptr_eq(e1, e2) || match &**b1 {
                    Term::Var(v) if v.0 < pending => true,
                    Term::Var(v) => match (e1.lookup(arena, v.0 - pending), e2.lookup(arena, v.0 - pending)) {
                        (value::Lookup::Bound(x), value::Lookup::Bound(y)) => clo_identity(arena, x, y, 0, budget, memo),
                        (value::Lookup::Base(x), value::Lookup::Base(y)) => x == y,
                        _ => false,
                    },
                    Term::AppAt { fun, arg } => {
                        // Only the captures this application reads matter;
                        // unused predecessor slots can differ legitimately.
                        clo_identity(arena, &TmClo::syn(*e1, Rc::clone(fun)), &TmClo::syn(*e2, Rc::clone(fun)), pending, budget, memo)
                            && clo_identity(arena, &TmClo::syn(*e1, Rc::clone(arg)), &TmClo::syn(*e2, Rc::clone(arg)), pending, budget, memo)
                    }
                    _ => {
                        let u = crate::bounds::term_local_use(b1);
                        env_identity(arena, e1, e2, u.bound.saturating_sub(pending), u.has_wk, budget, memo)
                    }
                })
        }
        (value::TmCloView::Val(v1), value::TmCloView::Val(v2)) if pending == 0 => Val::ptr_eq(v1, v2) || match (&*v1, &*v2) {
            (Val::Zero, Val::Zero) => true,
            (Val::NatRun { program: p1, tail: t1 }, Val::NatRun { program: p2, tail: t2 }) => {
                value::program::ContextProgram::equivalent_fast(p1, p2)
                    && clo_identity(arena, t1, t2, 0, budget, memo)
            }
            _ => false,
        },
        (value::TmCloView::Elim { head: h1, elim: e1 }, value::TmCloView::Elim { head: h2, elim: e2 }) if pending == 0 => {
            clo_identity(arena, h1, h2, 0, budget, memo) && (std::ptr::eq::<Elim<'v>>(e1, e2) || match (&*e1, &*e2) {
                (Elim::ElimNat(e1), Elim::ElimNat(e2)) => {
                    std::ptr::eq(*e1, *e2) || (e1.level == e2.level
                        && ty_clo_identity(arena, e1.motive, e2.motive, 1, budget, memo)
                        && clo_identity(arena, e1.base, e2.base, 0, budget, memo)
                        && clo_identity(arena, e1.step, e2.step, 2, budget, memo))
                }
                _ => false,
            })
        }
        _ => false,
    }
}

fn ty_clo_identity<'v>(
    arena: &'v ValueArena<'v>,
    a: &TyClo<'v>,
    b: &TyClo<'v>,
    pending: u32,
    budget: &mut u32,
    memo: &mut crate::syntax_eq::PairMemo,
) -> bool {
    if std::ptr::eq(a, b) { return true; }
    match (a.as_syn(), b.as_syn()) {
        (Some((e1, b1)), Some((e2, b2))) => {
            (Rc::ptr_eq(b1, b2) || memo.eq_with(b1, b2))
                && (value::Env::ptr_eq(e1, e2) || {
                    let u = crate::bounds::type_local_use(b1);
                    env_identity(arena, e1, e2, u.bound.saturating_sub(pending), u.has_wk, budget, memo)
                })
        }
        _ => false,
    }
}

// Only the `used` innermost captures are read, so the spines may differ in
// length past them, unless the body holds a weakening `wk^k_g`: it counts
// the whole environment's length (`bounds.rs`), so then the lengths must
// agree too.
fn env_identity<'v>(
    arena: &'v ValueArena<'v>,
    a: &value::Env<'v>,
    b: &value::Env<'v>,
    used: u32,
    tail: bool,
    budget: &mut u32,
    memo: &mut crate::syntax_eq::PairMemo,
) -> bool {
    if a.gshift() != b.gshift() { return false; }
    if a.len() != b.len() && (tail || used > a.len().min(b.len())) { return false; }
    if value::Env::ptr_eq(a, b) { return true; }
    (0..used.min(a.len()).min(b.len())).all(|i| {
        if *budget == 0 { return false; }
        *budget -= 1;
        match (a.lookup(arena, i), b.lookup(arena, i)) {
            (value::Lookup::Bound(x), value::Lookup::Bound(y)) => clo_identity(arena, x, y, 0, budget, memo),
            _ => false,
        }
    })
}

// ---------------------------------------------------------------------------
// The instantiation
// ---------------------------------------------------------------------------

impl<'v> Dom<'v> for Values {
    type Ty = &'v VTy<'v>;
    type Tm = &'v Val<'v>;
    type TyC = TyC<'v>;
    type TmC = TmC<'v>;
    type Subst = VSubst<'v>;
    type RecCtx = RecEnv<'v>;

    // -- reduction ----------------------------------------------------------

    fn whnf_ty(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TyC<'v>) -> R<&'v VTy<'v>> {
        let c = open_ty(env, t, 0);
        if let Some(v) = env.arena.memo_ty(c)
            && !matches!(
                v,
                VTy::Neutral(VNeTy::El { .. })
                    | VTy::Vec { .. }
                    | VTy::Fin { .. }
                    | VTy::DVec { .. }
            )
        {
            return Ok(v);
        }
        run(cv, env, |ev| {
            let v = ev.force_ty(c)?;
            ev.delta_whnf_ty(v)
        })
    }

    fn whnf_ty_root(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &Type) -> R<&'v VTy<'v>> {
        run(cv, env, |ev| ev.eval_ty(t, &env.rho()))
    }

    fn whnf_tm_root(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &Term) -> R<&'v Val<'v>> {
        run(cv, env, |ev| ev.eval_tm_ref(t, &env.rho()))
    }

    fn whnf_tm(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<&'v Val<'v>> {
        let c = open_tm(env, t, 0);
        if env.arena.sealed_glue(c).is_none()
            && let Some(v) = env.arena.memo_tm(c)
            && !matches!(v, Val::Neutral(n) if n.unfold.is_some())
        {
            return Ok(v);
        }
        run(cv, env, |ev| {
            let v = ev.force(c)?;
            ev.delta_whnf(v)
        })
    }

    /// Forcing *is* the δ-opaque reduction: a definition becomes a glued
    /// neutral and its unfolding is a thunk nobody has pulled.
    fn whnf_ty_opaque(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TyC<'v>) -> R<&'v VTy<'v>> {
        let c = open_ty(env, t, 0);
        if let Some(v) = env.arena.memo_ty(c) {
            return Ok(v);
        }
        run(cv, env, |ev| ev.force_ty(c))
    }

    fn whnf_tm_opaque(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<&'v Val<'v>> {
        let c = open_tm(env, t, 0);
        if env.arena.sealed_glue(c).is_none()
            && let Some(v) = env.arena.memo_tm(c)
        {
            return Ok(v);
        }
        run(cv, env, |ev| ev.force(c))
    }

    fn delta_ty(cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &&'v VTy<'v>) -> R<&'v VTy<'v>> {
        let w = *w;
        if !matches!(
            w,
            VTy::Neutral(VNeTy::El { .. })
                | VTy::Vec { .. }
                | VTy::Fin { .. }
                | VTy::DVec { .. }
        ) {
            return Ok(w);
        }
        run(cv, env, |ev| ev.delta_step_ty(w))
    }

    type MemoKey = (usize, u32, u32, usize, u32, u32, usize, u8, u64);
    fn tm_memo_key(env: &Env<'v>, a: &TmC<'v>, b: &TmC<'v>) -> Option<Self::MemoKey> {
        // The arena keeps every closure alive for the whole run, so an
        // address names one closure throughout. Ψ is by length: within a
        // run it only ever grows (a telescope push), so the length names
        // it, where its handle's address does not — the handle is rebuilt
        // along the way, and keying on it makes the same pair miss on
        // nearly every δ-step.
        //
        // The scope is by its id (`Env::scope_id`), and it has to be there:
        // a closure does **not** name the scope it is read in. A binder
        // body (`sat > home`) is one closure whatever its binder is typed
        // at — the type comes from the reader, off a sibling field of the
        // former (`case`'s two branches, a `λ`'s domain) — and the arena
        // makes the bodies of two such fields one closure when they are one
        // shared node (`ValueArena::tm_syn`). A verdict reached at one
        // binder type (at `Unit`, by irrelevance, without reading either
        // side) is not a verdict at another; keyed without the scope it is
        // replayed as one, which gives a closed inhabitant of `Empty`
        // (`issues/conv-verdict-memo-crosses-scopes.md`). A scope id is
        // fresh at every binder or telescope push and at every change of Γ,
        // so one id is one Γ, read under one Ψ.
        // When either closure carries pending binders (`sat > home`), `open_tm`
        // supplies `Γ[home..sat]` from `env`, so only that pending window's
        // binder types can differ between two calls with the exact same pair of
        // `TmClo` pointers (any capture already inside `a.clo`/`b.clo` predates
        // any branch divergence because `ValueArena::tm_syn` keys shared syntax
        // on the full `env.scope_id`). When both are already saturated, only
        // the arena-wide `var(l)` singletons depend on `Γ[0..=l]`.
        let var_depth = |clo: &'v TmClo<'v>| match clo.view() {
            crate::value::TmCloView::Val(Val::Neutral(n)) if n.spine.is_empty() => match n.head {
                crate::value::Head::Var(l) => Some(l.0 + 1),
                _ => None,
            },
            _ => None,
        };
        let max_var = match (var_depth(a.clo), var_depth(b.clo)) {
            (Some(d1), Some(d2)) => Some(d1.max(d2)),
            (Some(d), None) | (None, Some(d)) => Some(d),
            (None, None) => None,
        };
        let scope_key = if a.sat > a.home || b.sat > b.home {
            let min_home = match (a.sat > a.home, b.sat > b.home) {
                (true, true) => a.home.min(b.home),
                (true, false) => a.home,
                (false, true) => b.home,
                (false, false) => unreachable!(),
            };
            let max_sat = match (a.sat > a.home, b.sat > b.home) {
                (true, true) => a.sat.max(b.sat),
                (true, false) => a.sat,
                (false, true) => b.sat,
                (false, false) => unreachable!(),
            };
            match max_var {
                Some(d) => env.scope_at(max_sat.max(d)),
                None => env.pending_scope_id(min_home, max_sat),
            }
        } else {
            match max_var {
                Some(d) => env.scope_at(d),
                None => env.base_scope_id,
            }
        };
        Some((
            a.clo as *const TmClo<'v> as usize,
            a.home,
            a.sat,
            b.clo as *const TmClo<'v> as usize,
            b.home,
            b.sat,
            env.psi.bindings.len(),
            env.layer as u8,
            scope_key,
        ))
    }

    fn delta_tm(cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &&'v Val<'v>) -> R<&'v Val<'v>> {
        let w = *w;
        if !matches!(w, Val::Neutral(n) if n.unfold.is_some()) {
            return Ok(w);
        }
        run(cv, env, |ev| ev.delta_step(w))
    }

    fn delta_tm_ahead(cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &&'v Val<'v>) -> R<&'v Val<'v>> {
        let w = *w;
        if !matches!(w, Val::Neutral(n) if n.unfold.is_some()) {
            return Ok(w);
        }
        run(cv, env, |ev| ev.delta_step_transparent(w))
    }

    fn delta_whnf_tm(cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &'v Val<'v>) -> R<&'v Val<'v>> {
        run(cv, env, |ev| ev.delta_whnf(w))
    }

    fn delta_whnf_ty(cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &&'v VTy<'v>) -> R<&'v VTy<'v>> {
        let w = *w;
        run(cv, env, |ev| ev.delta_whnf_ty(w))
    }

    fn delta_head(_cv: &Conv<'v, Self>, _env: &Env<'v>, w: &&'v Val<'v>) -> Option<GlobalVar> {
        glued(w)
    }

    fn delta_head_ty(_cv: &Conv<'v, Self>, _env: &Env<'v>, w: &&'v VTy<'v>) -> Option<GlobalVar> {
        match &**w {
            VTy::Neutral(VNeTy::El { tm, .. }) => glued(tm),
            VTy::Vec { len, .. } | VTy::Fin { len } | VTy::DVec { len, .. } => glued(len),
            _ => None,
        }
    }

    fn is_pair(w: &&'v Val<'v>) -> bool {
        matches!(&**w, Val::Pair { .. })
    }

    fn is_application_spine(w: &&'v Val<'v>) -> bool {
        match &**w {
            Val::Neutral(n) => n.spine.iter_rev().all(|e| {
                matches!(e, Elim::App { .. } | Elim::UApp { .. } | Elim::CtxApp { .. } | Elim::TyApp { .. })
            }),
            _ => false,
        }
    }

    // -- views --------------------------------------------------------------

    /// Both spellings a vector reaches conversion in: syntax under an
    /// environment, and the unforced tail [`TyClo::Vec`] that `Eval::vec_ty`
    /// leaves at every level of the encoding. The carrier is opened first —
    /// its pending binders resolved against `env`, exactly as a forcing
    /// would — so the children are read **here**, where the vector is.
    fn vec_former(_cv: &Conv<'v, Self>, env: &Env<'v>, t: &TyC<'v>) -> Option<(Level, TyC<'v>, TmC<'v>)> {
        match open_ty(env, t, 0).view() {
            value::TyCloView::Vec { level, elem, len } => {
                Some((level.clone(), TyC::here(env, elem), TmC::here(env, len)))
            }
            value::TyCloView::Syn { env: e, body } => match &**body {
                Type::Vec { level, elem, len } => Some((
                    level.clone(),
                    TyC::here(env, env.arena.ty(TyClo::new(e.clone(), Rc::clone(elem)))),
                    TmC::here(env, env.arena.tm(TmClo::syn(e.clone(), Rc::clone(len)))),
                )),
                _ => None,
            },
            _ => None,
        }
    }

    fn view_ty<'a>(_cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &'a &'v VTy<'v>) -> TyView<'a, 'v, Self> {
        match &**w {
            VTy::Nat => TyView::Nat,
            VTy::Ty(l) => TyView::Ty(l),
            VTy::Unit { level } => TyView::Unit { level },
            VTy::Empty { level } => TyView::Empty { level },
            VTy::SEmpty { level } => TyView::SEmpty { level },
            VTy::Squash { level, ty } => {
                TyView::Squash { level, ty: TyC::here(env, *ty) }
            }
            VTy::Pi { dom_level, cod_level, dom, cod } => TyView::Pi {
                dom_level,
                cod_level,
                dom: TyC::here(env, *dom),
                cod: TyC::under(env, *cod, 1),
            },
            VTy::Sigma { fst_level, snd_level, fst, snd } => TyView::Sigma {
                fst_level,
                snd_level,
                fst: TyC::here(env, *fst),
                snd: TyC::under(env, *snd, 1),
            },
            VTy::W { shape_level, pos_level, shape, pos } => TyView::W {
                shape_level,
                pos_level,
                shape: TyC::here(env, *shape),
                pos: TyC::under(env, *pos, 1),
            },
            VTy::Wf { level, shape, arity } => TyView::Wf {
                level,
                shape: TyC::here(env, *shape),
                arity: TmC::under(env, *arity, 1),
            },
            VTy::IWf { sig, index } => TyView::IWf {
                level: &sig.level,
                idx_level: &sig.idx_level,
                idx: TyC::here(env, sig.idx),
                shape: TyC::here(env, sig.shape),
                arity: TmC::under(env, sig.arity, 1),
                out: TmC::under(env, sig.out, 1),
                child: TmC::under(env, sig.child, 2),
                index: TmC::here(env, *index),
            },
            VTy::M { sig, index } => TyView::M { sig: m_sig_view(env, sig), index: TmC::here(env, *index) },
            VTy::Sum { lhs_level, rhs_level, lhs, rhs } => TyView::Sum {
                lhs_level,
                rhs_level,
                lhs: TyC::here(env, *lhs),
                rhs: TyC::here(env, *rhs),
            },
            VTy::Id { level, ty, lhs, rhs } => TyView::Id {
                level,
                ty: TyC::here(env, *ty),
                lhs: TmC::here(env, *lhs),
                rhs: TmC::here(env, *rhs),
            },
            VTy::SEq { level, ty, lhs, rhs } => TyView::SEq {
                level,
                ty: TyC::here(env, *ty),
                lhs: TmC::here(env, *lhs),
                rhs: TmC::here(env, *rhs),
            },
            VTy::Vec { level, elem, len } => TyView::Vec {
                level,
                elem: TyC::here(env, *elem),
                len: TmC::value(env, *len),
            },
            VTy::Fin { len } => TyView::Fin { len: TmC::value(env, *len) },
            VTy::DVec { level, len, fam } => TyView::DVec {
                level,
                len: TmC::value(env, *len),
                fam: TyC::under(env, *fam, 1),
            },
            VTy::UPi { num_vars, level, body } => TyView::UPi {
                num_vars: *num_vars,
                level,
                body: TyC::here(env, *body),
            },
            VTy::CtxPi { level, body } => {
                TyView::CtxPi { level, body: TyC::here(env, *body) }
            }
            VTy::TyPi { ctx, arg_level, body_level, body } => TyView::TyPi {
                ctx,
                arg_level,
                body_level,
                body: TyC::here(env, *body),
            },
            VTy::CodeTy { ctx, level } => TyView::CodeTy { ctx, level },
            VTy::CodeTm { ctx, ty, level } => TyView::CodeTm { ctx, ty, level },
            VTy::Neutral(VNeTy::Global { var, subst }) => {
                TyView::GlobalTy { var: *var, subst }
            }
            VTy::Neutral(VNeTy::El { level, tm }) => {
                TyView::El { level, tm: TmC::value(env, *tm) }
            }
        }
    }

    fn view_tm<'a>(_cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &'a &'v Val<'v>) -> TmView<'a, 'v, Self> {
        match &**w {
            Val::TmNat => TmView::TmNat,
            Val::TmTy(l) => TmView::TmTy(l),
            Val::TmUnit { level } => TmView::TmUnit { level },
            Val::TmEmpty { level } => TmView::TmEmpty { level },
            Val::TmSEmpty { level } => TmView::TmSEmpty { level },
            Val::TmSquash { level, ty } => {
                TmView::TmSquash { level, ty: TmC::here(env, *ty) }
            }
            Val::TmPi { dom_level, cod_level, dom, cod } => TmView::TmPi {
                dom_level,
                cod_level,
                dom: TmC::here(env, *dom),
                cod: TmC::under(env, *cod, 1),
            },
            Val::TmSigma { fst_level, snd_level, fst, snd } => TmView::TmSigma {
                fst_level,
                snd_level,
                fst: TmC::here(env, *fst),
                snd: TmC::under(env, *snd, 1),
            },
            Val::TmW { shape_level, pos_level, shape, pos } => TmView::TmW {
                shape_level,
                pos_level,
                shape: TmC::here(env, *shape),
                pos: TmC::under(env, *pos, 1),
            },
            Val::TmWf { level, shape, arity } => TmView::TmWf {
                level,
                shape: TmC::here(env, *shape),
                arity: TmC::under(env, *arity, 1),
            },
            Val::TmDVec { level, len, fam } => TmView::TmDVec {
                level,
                len: TmC::here(env, *len),
                fam: TmC::under(env, *fam, 1),
            },
            Val::TmIWf(w) => TmView::TmIWf {
                level: &w.level,
                idx_level: &w.idx_level,
                idx: TmC::here(env, w.idx),
                shape: TmC::here(env, w.shape),
                arity: TmC::under(env, w.arity, 1),
                out: TmC::under(env, w.out, 1),
                child: TmC::under(env, w.child, 2),
                index: TmC::here(env, w.index),
            },
            Val::TmM(m) => TmView::TmM {
                level: &m.level,
                pos_level: &m.pos_level,
                idx_level: &m.idx_level,
                idx: TmC::here(env, m.idx),
                shape: TmC::under(env, m.shape, 1),
                pos: TmC::under(env, m.pos, 2),
                next: TmC::under(env, m.next, 3),
                index: TmC::here(env, m.index),
            },
            Val::TmId { level, ty, lhs, rhs } => TmView::TmId {
                level,
                ty: TmC::here(env, *ty),
                lhs: TmC::here(env, *lhs),
                rhs: TmC::here(env, *rhs),
            },
            Val::TmSEq { level, ty, lhs, rhs } => TmView::TmSEq {
                level,
                ty: TmC::here(env, *ty),
                lhs: TmC::here(env, *lhs),
                rhs: TmC::here(env, *rhs),
            },
            Val::TmSum { lhs_level, rhs_level, lhs, rhs } => TmView::TmSum {
                lhs_level,
                rhs_level,
                lhs: TmC::here(env, *lhs),
                rhs: TmC::here(env, *rhs),
            },
            Val::TmVec { level, elem, len } => TmView::TmVec {
                level,
                elem: TmC::here(env, *elem),
                len: TmC::here(env, *len),
            },
            Val::TmFin { len } => TmView::TmFin { len: TmC::here(env, *len) },

            Val::Zero => TmView::Zero,
            Val::Succ(t) => TmView::Succ(TmC::here(env, *t)),
            Val::NatRun { program, tail } => TmView::Succ(TmC::here(
                env,
                Val::nat_run_pred(env.arena, program, tail),
            )),
            Val::Refl { tm, .. } => TmView::Refl { tm: TmC::here(env, *tm) },
            Val::Inl { val, .. } => TmView::Inl { val: TmC::here(env, *val) },
            Val::Inr { val, .. } => TmView::Inr { val: TmC::here(env, *val) },
            Val::Sup(s) => TmView::Sup {
                label: TmC::here(env, s.label),
                children: TmC::here(env, s.children),
            },
            Val::Supf(s) => TmView::Supf {
                label: TmC::here(env, s.label),
                children: TmC::here(env, s.children),
            },
            Val::Supi { label, children, .. } => TmView::Supi {
                label: TmC::here(env, *label),
                children: TmC::here(env, *children),
            },
            Val::Corec(c) => TmView::Corec {
                sig: m_sig_view(env, &c.sig),
                carrier_level: &c.coalg.carrier_level,
                carrier: TyC::under(env, c.coalg.carrier, 1),
                step: TmC::under(env, c.coalg.step, 2),
                seed: TmC::here(env, c.seed),
            },
            Val::BoxTy(t) => TmView::BoxTy(t),
            Val::BoxTm(t) => TmView::BoxTm(t),

            // A run is a `Vec` value, and `Vec` values are Σ-pairs: opaque
            // exactly as `Val::Pair` is, with the Σ-η arm doing the work
            // (`docs/kernel/native-bitvector-values-design.md` §3.3).
            Val::Lam { .. }
            | Val::WfIh { .. }
            | Val::WIh { .. }
            | Val::IWfIh { .. }
            | Val::BitRun { .. }
            | Val::NatSync { .. }
            | Val::BitFold { .. }
            | Val::ULam { .. }
            | Val::CtxLam { .. }
            | Val::TyLam { .. }
            | Val::Pair { .. }
            | Val::Triv { .. }
            | Val::SRefl { .. }
            | Val::Squash { .. } => TmView::Opaque,

            Val::Neutral(n) => view_neutral(env, n),
        }
    }

    fn head_tm(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<&'v Val<'v>> {
        let c = open_tm(env, t, 0);
        run(cv, env, |ev| ev.force(&c))
    }

    fn as_child_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, w: &&'v VTy<'v>) -> R<TyC<'v>> {
        Ok(TyC::value(env, *w))
    }

    // -- scope --------------------------------------------------------------

    fn push_entry(env: &Env<'v>, ty: &TyC<'v>, level: &Level) -> Env<'v> {
        let vty = open_ty(env, ty, 0);
        env.push_entry(None, vty, level.clone())
    }

    fn push_spec(env: &Env<'v>, tele: &rec::Tele) -> Env<'v> {
        let mut e = env.push_tele(tele.univs, tele.globals.clone());
        for (ty, level) in &tele.locals {
            let vty = e.arena.ty(TyClo::new(e.rho(), Rc::clone(ty)));
            e = e.push_entry(Some(Rc::clone(ty)), vty, level.clone());
        }
        e.tele.2 = tele.locals.len() as u32;
        e
    }

    /// The type of a local, from the domain-object list Γ is carried
    /// alongside for. Weakening it into the variable's own scope is nothing:
    /// a value's variables are levels.
    ///
    /// A variable of the **abstract prefix** has no type here, exactly as it
    /// has none at the syntax domain, and both answer `NotConvertible`.
    fn var_type(_cv: &mut Conv<'v, Self>, env: &Env<'v>, x: LocalVar) -> R<(TyC<'v>, Level)> {
        // Conversion's own binders carry their type as a domain object;
        // everything older is still syntax in Γ, read in the identity
        // environment of the prefix it is scoped in.
        let n = glen(env);
        let Some(i) = n.checked_sub(1 + x.0) else {
            return Err(NC);
        };
        if i >= env.vbase {
            let Some((clo, level)) = env.vtys.nth(x.0) else {
                return Err(NC);
            };
            return Ok((TyC::here(env, clo), level.clone()));
        }
        let Some(e) = env.syntax_entry(x) else {
            return Err(NC);
        };
        let rho = value::Env::identity(i);
        let clo = env.arena.ty(TyClo::new(rho, Rc::clone(&e.ty)));
        Ok((TyC::here(env, clo), e.level.clone()))
    }

    fn weaken_ty(env: &Env<'v>, t: &TyC<'v>, by: u32) -> TyC<'v> {
        TyC {
            clo: weaken_ty_clo(env.arena, t.clo, by),
            home: t.home,
            sat: t.sat + by,
        }
    }

    fn weaken_tm(env: &Env<'v>, t: &TmC<'v>, by: u32) -> TmC<'v> {
        TmC {
            clo: weaken_tm_clo(env.arena, t.clo, by),
            home: t.home,
            sat: t.sat + by,
        }
    }

    // -- embedding ----------------------------------------------------------

    fn embed_ty(env: &Env<'v>, t: Rc<Type>) -> TyC<'v> {
        TyC::here(env, env.arena.ty(TyClo::new(env.rho(), t)))
    }

    fn embed_tm(env: &Env<'v>, t: Rc<Term>) -> TmC<'v> {
        TmC::here(env, env.arena.tm(TmClo::syn(env.rho(), t)))
    }

    /// Raw syntax scoped in Γ-plus-telescope, read in the recursor's own
    /// environment: the stored environment is carried across the telescope
    /// [`Dom::push_spec`] just pushed — weakened in the outer namespaces,
    /// extended by the telescope's local binders.
    fn embed_ty_at(rec: &RecEnv<'v>, env: &Env<'v>, t: Rc<Type>) -> TyC<'v> {
        TyC::here(env, env.arena.ty(TyClo::new(rec_env(rec, env), t)))
    }

    fn embed_tm_at(rec: &RecEnv<'v>, env: &Env<'v>, t: Rc<Term>) -> TmC<'v> {
        TmC::here(env, env.arena.tm(TmClo::syn(rec_env(rec, env), t)))
    }

    // -- instantiation ------------------------------------------------------

    /// Closure application, which is why this could not stay at the call
    /// sites: the identity substitution the syntax domain builds is exactly
    /// the environment the closure already has.
    fn inst_ty(
        _cv: &mut Conv<'v, Self>,
        home: &Env<'v>,
        cur: &Env<'v>,
        m: &TyC<'v>,
        args: &[TmC<'v>],
    ) -> R<TyC<'v>> {
        debug_assert!(glen(home) <= glen(cur), "a motive instantiated outside the scope it binds over");
        let k = args.len() as u32;
        let clo = open_ty(home, m, k);
        let vals: Vec<&'v TmClo<'v>> = args.iter().map(|a| open_tm(cur, a, 0)).collect();
        Ok(TyC::here(cur, apply_ty_clo(cur.arena, clo, &vals)))
    }

    fn inst_tm(
        _cv: &mut Conv<'v, Self>,
        home: &Env<'v>,
        cur: &Env<'v>,
        m: &TmC<'v>,
        args: &[TmC<'v>],
    ) -> R<TmC<'v>> {
        debug_assert!(glen(home) <= glen(cur), "a term instantiated outside the scope it binds over");
        let k = args.len() as u32;
        let clo = open_tm(home, m, k);
        let vals: Vec<&'v TmClo<'v>> = args.iter().map(|a| open_tm(cur, a, 0)).collect();
        Ok(TmC::here(cur, apply_tm_clo(cur.arena, clo, &vals)))
    }

    fn shift_global_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TyC<'v>, by: u32) -> R<TyC<'v>> {
        let o = Outer { arena: env.arena, univs: 0, globals: by };
        Ok(TyC { clo: value::shift::ty_clo(t.clo, o), home: t.home, sat: t.sat })
    }

    /// Instantiating a `ΠΠ` binder leaves the captured environment alone:
    /// `inst_univ` renumbers the outer scope back *down*, so the environment
    /// is already in the post-instantiation scope.
    fn inst_univ_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, body: &TyC<'v>, phi: &[Level]) -> R<TyC<'v>> {
        let Some((benv, bbody)) = body.clo.as_syn() else {
            return Err(NC);
        };
        Ok(TyC::here(
            env,
            env.arena.ty(TyClo::new(*benv, Rc::new(bbody.inst_univ(phi)))),
        ))
    }

    fn inst_ctx_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, body: &TyC<'v>, ctx: &LocalCtx) -> R<TyC<'v>> {
        inst_global_ty(env, body, GlobalSubst::single(GlobalEntry::Ctx(ctx.clone())))
    }

    fn inst_tyarg_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, body: &TyC<'v>, arg: &Rc<Type>) -> R<TyC<'v>> {
        inst_global_ty(env, body, GlobalSubst::single(GlobalEntry::Ty(Rc::clone(arg))))
    }

    fn under_tele_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TyC<'v>, tu: u32, tg: u32) -> R<TyC<'v>> {
        let o = Outer { arena: env.arena, univs: tu, globals: tg };
        Ok(TyC { clo: value::shift::reenv_ty(t.clo, o), home: t.home, sat: t.sat })
    }

    fn under_tele_tm(_cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>, tu: u32, tg: u32) -> R<TmC<'v>> {
        let o = Outer { arena: env.arena, univs: tu, globals: tg };
        Ok(TmC { clo: value::shift::reenv_tm(t.clo, o), home: t.home, sat: t.sat })
    }

    // -- local substitutions ------------------------------------------------

    fn subst_len(d: &VSubst<'v>) -> usize {
        d.terms().len()
    }

    fn subst_term(env: &Env<'v>, d: &VSubst<'v>, k: usize) -> TmC<'v> {
        TmC::value(env, d.terms()[k])
    }

    /// `VTail`'s coarser test: a weakening's source length is dropped,
    /// because an environment machine — having substituted nothing — never
    /// renormalizes it, and it is determined by the scope, which the two
    /// sides of a comparison share. The empty tail
    /// has nothing to drop (`term.rs`, `LocalSubst`).
    fn subst_tails_agree(a: &VSubst<'v>, b: &VSubst<'v>) -> bool {
        a.tail() == b.tail()
    }

    /// `T[δ|ₖ]` — the target-context entry type read under the first `k`
    /// payloads. Those payloads are already values; past them the lookup
    /// falls through to the abstract prefix either way (`eval.rs`'s note on
    /// `global_tm`).
    fn apply_subst_ty(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        d: &VSubst<'v>,
        k: usize,
        t: &Rc<Type>,
    ) -> R<TyC<'v>> {
        let mut e = value::Env::empty();
        for v in &d.terms()[..k] {
            let value = env.arena.tm(TmClo::val(*v));
            e = e.push(env.arena, value);
        }
        Ok(TyC::here(env, env.arena.ty(TyClo::new(e, Rc::clone(t)))))
    }

    // -- synthesized types --------------------------------------------------

    fn nat(env: &Env<'v>) -> TyC<'v> {
        TyC::value(env, env.arena.vty(VTy::Nat))
    }

    fn univ(env: &Env<'v>, level: &Level) -> TyC<'v> {
        TyC::value(env, env.arena.vty(VTy::Ty(level.clone())))
    }

    fn empty(env: &Env<'v>, level: &Level) -> TyC<'v> {
        TyC::value(env, env.arena.vty(VTy::Empty { level: level.clone() }))
    }

    fn sempty(env: &Env<'v>, level: &Level) -> TyC<'v> {
        TyC::value(env, env.arena.vty(VTy::SEmpty { level: level.clone() }))
    }

    fn squash(env: &Env<'v>, level: &Level, ty: &TyC<'v>) -> TyC<'v> {
        TyC::value(
            env,
            env.arena.vty(VTy::Squash { level: level.clone(), ty: ty.clo }),
        )
    }

    fn code_ty(env: &Env<'v>, ctx: &LocalCtx, level: &Level) -> TyC<'v> {
        TyC::value(
            env,
            env.arena.vty(VTy::CodeTy { ctx: Box::new(ctx.clone()), level: level.clone() }),
        )
    }

    fn code_tm(env: &Env<'v>, ctx: &LocalCtx, ty: &Rc<Type>, level: &Level) -> TyC<'v> {
        TyC::value(
            env,
            env.arena.vty(VTy::CodeTm {
                ctx: Box::new(ctx.clone()),
                ty: Rc::clone(ty),
                level: level.clone(),
            }),
        )
    }

    /// `El` is a redex-or-neutral and has no canonical value, so this is the
    /// domain's own lazy `El` — built, like the syntax domain's, without
    /// reducing anything.
    fn el(_cv: &mut Conv<'v, Self>, env: &Env<'v>, level: &Level, tm: &TmC<'v>) -> R<TyC<'v>> {
        let c = open_tm(env, tm, 0);
        Ok(TyC::here(env, env.arena.ty_el(level.clone(), c)))
    }

    fn pi(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        dom_level: &Level,
        cod_level: &Level,
        dom: &TyC<'v>,
        cod: &TyC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::value(
            env,
            env.arena.vty(VTy::Pi {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: open_ty(env, dom, 0),
                cod: open_ty(env, cod, 1),
            }),
        ))
    }

    fn sum(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        lhs_level: &Level,
        rhs_level: &Level,
        lhs: &TyC<'v>,
        rhs: &TyC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::value(
            env,
            env.arena.vty(VTy::Sum {
                lhs_level: lhs_level.clone(),
                rhs_level: rhs_level.clone(),
                lhs: open_ty(env, lhs, 0),
                rhs: open_ty(env, rhs, 0),
            }),
        ))
    }

    fn w(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        shape_level: &Level,
        pos_level: &Level,
        shape: &TyC<'v>,
        pos: &TyC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::value(
            env,
            env.arena.vty(VTy::W {
                shape_level: shape_level.clone(),
                pos_level: pos_level.clone(),
                shape: open_ty(env, shape, 0),
                pos: open_ty(env, pos, 1),
            }),
        ))
    }

    fn wf(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        level: &Level,
        shape: &TyC<'v>,
        arity: &TmC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::value(
            env,
            env.arena.vty(VTy::Wf {
                level: level.clone(),
                shape: open_ty(env, shape, 0),
                arity: open_tm(env, arity, 1),
            }),
        ))
    }

    /// Held unforced, like the syntax domain's `Type::Vec`: at a canonical
    /// length it steps, and whoever whnfs it pays for that.
    fn vec(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        level: &Level,
        elem: &TyC<'v>,
        len: &TmC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::here(
            env,
            env.arena.ty_vec(
                level.clone(),
                open_ty(env, elem, 0),
                open_tm(env, len, 0),
            ),
        ))
    }

    /// The length rides in the closure's environment, as in `Eval::fin_ty`'s
    /// reducts: it is a value with no syntax of its own.
    fn fin(_cv: &mut Conv<'v, Self>, env: &Env<'v>, len: &TmC<'v>) -> R<TyC<'v>> {
        let rho = value::Env::empty().push(env.arena, open_tm(env, len, 0));
        Ok(TyC::here(
            env,
            env.arena.ty(TyClo::new(rho, Rc::new(Type::Fin { len: Rc::new(Term::Var(LocalVar(0))) }))),
        ))
    }

    fn id(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        level: &Level,
        ty: &TyC<'v>,
        lhs: &TmC<'v>,
        rhs: &TmC<'v>,
    ) -> R<TyC<'v>> {
        Ok(TyC::value(
            env,
            env.arena.vty(VTy::Id {
                level: level.clone(),
                ty: open_ty(env, ty, 0),
                lhs: open_tm(env, lhs, 0),
                rhs: open_tm(env, rhs, 0),
            }),
        ))
    }

    // -- synthesized terms --------------------------------------------------

    fn zero(env: &Env<'v>) -> TmC<'v> {
        TmC::value(env, env.arena.val(Val::Zero))
    }

    fn succ(_cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<TmC<'v>> {
        Ok(TmC::value(
            env,
            env.arena.val(Val::Succ(open_tm(env, t, 0))),
        ))
    }

    fn local(env: &Env<'v>, x: LocalVar) -> TmC<'v> {
        let n = glen(env);
        let v = match x.to_level(n) {
            Some(level) => Val::var(env.arena, level),
            None => Val::base_var(env.arena, x.0 - n),
        };
        TmC::value(env, env.arena.val(v))
    }

    fn refl(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        level: &Level,
        ty: &TyC<'v>,
        tm: &TmC<'v>,
    ) -> R<TmC<'v>> {
        Ok(TmC::value(
            env,
            env.arena.val(Val::Refl {
                level: level.clone(),
                ty: open_ty(env, ty, 0),
                tm: open_tm(env, tm, 0),
            }),
        ))
    }

    fn inj(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        left: bool,
        lhs_level: &Level,
        rhs_level: &Level,
        lhs: &TyC<'v>,
        rhs: &TyC<'v>,
        val: &TmC<'v>,
    ) -> R<TmC<'v>> {
        let (ll, rl) = (lhs_level.clone(), rhs_level.clone());
        let (l, r) = (open_ty(env, lhs, 0), open_ty(env, rhs, 0));
        let v = open_tm(env, val, 0);
        let ann = SumAnnRef::Synthesized(env.arena.sum_ann(SumAnn {
            lhs_level: ll,
            rhs_level: rl,
            lhs: l,
            rhs: r,
        }));
        Ok(TmC::value(
            env,
            env.arena.val(if left {
                Val::Inl { ann, val: v }
            } else {
                Val::Inr { ann, val: v }
            }),
        ))
    }

    /// The `W` annotations come from the type, as the rule itself takes them;
    /// `by` is nothing here, since weakening is nothing here.
    fn sup_at(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        w: &TyC<'v>,
        _by: u32,
        label: &TmC<'v>,
        children: &TmC<'v>,
    ) -> R<TmC<'v>> {
        let wv = Self::whnf_ty(cv, env, w)?;
        let VTy::W { shape_level, pos_level, shape, pos } = &*wv else {
            return Err(NC);
        };
        Ok(TmC::value(
            env,
            env.arena.val(env.arena.sup(value::SupVal {
                shape_level: shape_level.clone(),
                pos_level: pos_level.clone(),
                shape_ty: *shape,
                pos_ty: *pos,
                label: open_tm(env, label, 0),
                children: open_tm(env, children, 0),
            })),
        ))
    }

    /// Scoped identity: `false` is always safe. Two sub-structures that are
    /// the same object — or syntactic closures over the *same* environment
    /// with α-equal bodies (evaluation is a function of the pair) — are
    /// definitionally the same type.
    fn ty_eq_fast(a: &TyC<'v>, b: &TyC<'v>, memo: &mut crate::syntax_eq::PairMemo) -> bool {
        a.home == b.home
            && a.sat == b.sat
            && (std::ptr::eq(a.clo, b.clo)
                || match (a.clo.as_syn(), b.clo.as_syn()) {
                    (Some((e1, b1)), Some((e2, b2))) => {
                        value::Env::ptr_eq(e1, e2) && (Rc::ptr_eq(b1, b2) || memo.eq_with(b1, b2))
                    }
                    _ => false,
                })
    }

    const SPELLED: bool = true;

    fn closed_spellings(a: &TyC<'v>, b: &TyC<'v>) -> Option<(Rc<Type>, Rc<Type>)> {
        let ((e1, b1), (e2, b2)) = (a.clo.as_syn()?, b.clo.as_syn()?);
        // A closed body is read as ambient syntax, so at global offset 0
        // only.
        if e1.gshift() != 0 || e2.gshift() != 0 {
            return None;
        }
        (Spelled::of(b1).closed() && Spelled::of(b2).closed()).then(|| (Rc::clone(b1), Rc::clone(b2)))
    }

    fn closed_codes(a: &TmC<'v>, b: &TmC<'v>) -> Option<(Rc<Term>, Rc<Term>)> {
        let ((e1, b1), (e2, b2)) = (a.clo.as_syn()?, b.clo.as_syn()?);
        if e1.gshift() != 0 || e2.gshift() != 0 {
            return None;
        }
        let closed = |c: &Rc<Term>| {
            let u = crate::bounds::term_local_use(c);
            u.bound == 0 && !u.has_wk
        };
        (closed(b1) && closed(b2)).then(|| (Rc::clone(b1), Rc::clone(b2)))
    }

    fn tm_identity_fast(env: &Env<'v>, a: &TmC<'v>, b: &TmC<'v>, memo: &mut crate::syntax_eq::PairMemo) -> bool {
        tm_identity(env.arena, a, b, memo)
    }

    fn cancel_nat_prefix(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
    ) -> R<Option<(TmC<'v>, TmC<'v>)>> {
        let (
            Val::NatRun { program: left, tail: left_tail },
            Val::NatRun { program: right, tail: right_tail },
        ) = (&**a, &**b)
        else {
            return Ok(None);
        };
        let cancelled = value::program::ContextProgram::cancel_matching_prefix(
            Rc::clone(left),
            Rc::clone(right),
            cv.fuel,
        )
        .map_err(|_| {
            cv.fuel = 0;
            crate::conv::ConvError::OutOfFuel
        })?;
        cv.fuel -= cancelled.inspected;
        if !cancelled.changed {
            return Ok(None);
        }
        let arena = env.arena;
        let residual = |program, tail| match program {
            None => tail,
            Some(program) => arena.tm(TmClo::val(arena.val(Val::NatRun { program, tail }))),
        };
        Ok(Some((
            TmC::here(env, residual(cancelled.left, left_tail)),
            TmC::here(env, residual(cancelled.right, right_tail)),
        )))
    }

    fn bit_vec_eq(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
        fst_ty: &TyC<'v>,
        snd_ty: &TyC<'v>,
        snd_level: &Level,
    ) -> R<Option<()>> {
        // That this Σ came from the `Vec` type rule is read off the rule's
        // own output (`Eval::vec_ty`): the tail is the *unforced* `Vec` at
        // the predecessor length over the very element closure the head
        // projects. No definition and no spelling is consulted.
        let value::TyCloView::Vec { elem, .. } = snd_ty.clo.view() else { return Ok(None) };
        if !std::ptr::eq(elem, fst_ty.clo) {
            return Ok(None);
        }
        // At least one side must already be canonical — then the *other*
        // one is projected, which is what η was about to do to it anyway
        // (design §7, "native against structural"). Two stuck spines are
        // left alone: deciding those on their spines is what the
        // neutral-first guard below exists for, and packing them would mean
        // unfolding both.
        if !matches!(&**a, Val::Pair { .. } | Val::BitRun { .. })
            && !matches!(&**b, Val::Pair { .. } | Val::BitRun { .. })
        {
            return Ok(None);
        }
        let (elem, tail_ty) = (elem, snd_ty.clo);
        let (a, b) = (*a, *b);
        let level = snd_level.clone();
        let Some(prefix) =
            run(cv, env, |ev| ev.pack_bit_prefix(&level, elem, tail_ty, a, b))?
        else {
            return Ok(None);
        };
        // Two canonical bits that differ are two different injections at the
        // element type, which the Σ-η walk would have reached and refused —
        // in as many projections as it took to get there.
        if prefix.left_bits != prefix.right_bits {
            return Err(NC);
        }
        let (left, right) = (
            TmC::value(env, prefix.left),
            TmC::value(env, prefix.right),
        );
        cv.tm(env, &left, &right, &TyC::here(env, prefix.ty), snd_level)?;
        Ok(Some(()))
    }

    fn app(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        dom_level: &Level,
        cod_level: &Level,
        dom: &TyC<'v>,
        cod: &TyC<'v>,
        fun: &TmC<'v>,
        arg: &TmC<'v>,
    ) -> R<TmC<'v>> {
        let e = Elim::App {
            ann: Some(env.arena.pi_ann(PiAnn {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: open_ty(env, dom, 0),
                cod: open_ty(env, cod, 1),
            })),
            arg: open_tm(env, arg, 0),
        };
        let f = open_tm(env, fun, 0);
        let v = run(cv, env, |ev| {
            let f = ev.force(&f)?;
            ev.elim(f, e)
        })?;
        Ok(TmC::value(env, v))
    }

    fn proj(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        first: bool,
        fst_level: &Level,
        snd_level: &Level,
        fst_ty: &TyC<'v>,
        snd_ty: &TyC<'v>,
        pair: &TmC<'v>,
    ) -> R<TmC<'v>> {
        let e = proj_elim(env, first, fst_level, snd_level, fst_ty, snd_ty);
        let p = open_tm(env, pair, 0);
        let v = run(cv, env, |ev| {
            let p = ev.force(&p)?;
            ev.elim(p, e)
        })?;
        Ok(TmC::value(env, v))
    }

    fn box_ty(env: &Env<'v>, code: Rc<Type>) -> TmC<'v> {
        TmC::value(env, env.arena.val(Val::BoxTy(code)))
    }

    fn box_tm(env: &Env<'v>, code: Rc<Term>) -> TmC<'v> {
        TmC::value(env, env.arena.val(Val::BoxTm(code)))
    }

    fn box_ty_payload(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<Option<Rc<Type>>> {
        let v = Self::head_tm(cv, env, t)?;
        Ok(match &*v {
            Val::BoxTy(c) => Some(Rc::clone(c)),
            _ => None,
        })
    }

    fn box_tm_payload(cv: &mut Conv<'v, Self>, env: &Env<'v>, t: &TmC<'v>) -> R<Option<Rc<Term>>> {
        let v = Self::head_tm(cv, env, t)?;
        Ok(match &*v {
            Val::BoxTm(c) => Some(Rc::clone(c)),
            _ => None,
        })
    }

    // -- η -----------------------------------------------------------------

    /// Closure application, not syntax: the shift dance the syntax domain
    /// performs to build `w↑ x` is the operation this domain does not have.
    fn eta_app(
        cv: &mut Conv<'v, Self>,
        outer: &Env<'v>,
        inner: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
        dom_level: &Level,
        cod_level: &Level,
        dom: &TyC<'v>,
        cod: &TyC<'v>,
    ) -> R<(TmC<'v>, TmC<'v>)> {
        let e = Elim::App {
            ann: Some(inner.arena.pi_ann(PiAnn {
                dom_level: dom_level.clone(),
                cod_level: cod_level.clone(),
                dom: open_ty(outer, dom, 0),
                cod: open_ty(outer, cod, 1),
            })),
            arg: inner.arena.var(LocalLevel::fresh(glen(outer))),
        };
        let (a, b) = (*a, *b);
        let (x, y) = run(cv, inner, |ev| {
            let x = ev.elim(a, e.clone())?;
            let y = ev.elim(b, e)?;
            Ok((x, y))
        })?;
        Ok((TmC::value(inner, x), TmC::value(inner, y)))
    }

    fn eta_uapp(
        cv: &mut Conv<'v, Self>,
        _outer: &Env<'v>,
        inner: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
        num_vars: u32,
    ) -> R<(TmC<'v>, TmC<'v>)> {
        let o = Outer { arena: inner.arena, univs: num_vars, globals: 0 };
        let (a, b) = (value::shift::val(a, o), value::shift::val(b, o));
        let levels: Box<[Level]> = (0..num_vars).rev().map(rec::lvar).collect::<Vec<_>>().into_boxed_slice();
        let e = Elim::UApp { levels };
        let (x, y) = run(cv, inner, |ev| {
            let x = ev.elim(a, e.clone())?;
            let y = ev.elim(b, e)?;
            Ok((x, y))
        })?;
        Ok((TmC::value(inner, x), TmC::value(inner, y)))
    }

    fn eta_ctxapp(
        cv: &mut Conv<'v, Self>,
        _outer: &Env<'v>,
        inner: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
    ) -> R<(TmC<'v>, TmC<'v>)> {
        let o = Outer { arena: inner.arena, univs: 0, globals: 1 };
        let (a, b) = (value::shift::val(a, o), value::shift::val(b, o));
        let e = Elim::CtxApp { ctx: rec::g_ctx(0) };
        let (x, y) = run(cv, inner, |ev| {
            let x = ev.elim(a, e.clone())?;
            let y = ev.elim(b, e)?;
            Ok((x, y))
        })?;
        Ok((TmC::value(inner, x), TmC::value(inner, y)))
    }

    fn eta_tyapp(
        cv: &mut Conv<'v, Self>,
        _outer: &Env<'v>,
        inner: &Env<'v>,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
        ctx: &LocalCtx,
    ) -> R<(TmC<'v>, TmC<'v>)> {
        let o = Outer { arena: inner.arena, univs: 0, globals: 1 };
        let (a, b) = (value::shift::val(a, o), value::shift::val(b, o));
        let e = Elim::TyApp { arg: Rc::new(rec::gty(0, &ctx.shift_global(1))) };
        let (x, y) = run(cv, inner, |ev| {
            let x = ev.elim(a, e.clone())?;
            let y = ev.elim(b, e)?;
            Ok((x, y))
        })?;
        Ok((TmC::value(inner, x), TmC::value(inner, y)))
    }

    fn eta_proj(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        first: bool,
        a: &&'v Val<'v>,
        b: &&'v Val<'v>,
        fst_level: &Level,
        snd_level: &Level,
        fst_ty: &TyC<'v>,
        snd_ty: &TyC<'v>,
    ) -> R<(TmC<'v>, TmC<'v>)> {
        let e = proj_elim(env, first, fst_level, snd_level, fst_ty, snd_ty);
        let (a, b) = (*a, *b);
        let (x, y) = run(cv, env, |ev| {
            let x = ev.elim(a, e.clone())?;
            let y = ev.elim(b, e)?;
            Ok((x, y))
        })?;
        Ok((TmC::value(env, x), TmC::value(env, y)))
    }

    // -- recursors ----------------------------------------------------------

    /// ch. 04's `(cs, ih, s)`, from the **shared** schema. The closures'
    /// syntax and their common environment are taken apart, the schema builds
    /// three types in that environment's scope plus the three binders
    /// conversion is about to push, and each is embedded with exactly those
    /// binders' neutrals. Rebuilding `nth` out of domain constructors would
    /// need a native closure and another transcription; this needs neither.
    fn wf_step_telescope(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        level: &Level,
        motive_level: &Level,
        shape: &TyC<'v>,
        arity: &TmC<'v>,
        motive: &TyC<'v>,
    ) -> R<(TyC<'v>, TyC<'v>, TyC<'v>)> {
        let (Some((senv, sbody)), Some((aenv, abody)), Some((menv, mbody))) = (
            shape.clo.as_syn(),
            arity.clo.as_syn(),
            motive.clo.as_syn(),
        ) else {
            return Err(NC);
        };
        if senv.len() != aenv.len() || senv.len() != menv.len() {
            return Err(NC);
        }
        let gamma = CtxShape { base: env.gamma.base, len: senv.len() };
        // The three bodies are mixed into one telescope, so they must be
        // read in one scope: each spends its closure's pending global offset
        // here (`docs/kernel/lazy-global-offset-design.md` §5), and the telescope is
        // ambient.
        let (sbody, abody, mbody) =
            (amb_ty(senv, sbody), amb_tm(aenv, abody), amb_ty(menv, mbody));
        let (cs, ih, step) =
            wf_step_telescope(&gamma, level, motive_level, &sbody, &abody, &mbody);
        let l = glen(env);
        let senv = &senv.with_gshift(0);
        let e1 = senv.push(env.arena, env.arena.var(LocalLevel::fresh(l)));
        let e2 = e1.push(env.arena, env.arena.var(LocalLevel::fresh(l + 1)));
        let e3 = e2.push(env.arena, env.arena.var(LocalLevel::fresh(l + 2)));
        Ok((
            TyC { clo: env.arena.ty(TyClo::new(e1, Rc::new(cs))), home: l + 1, sat: l + 1 },
            TyC { clo: env.arena.ty(TyClo::new(e2, Rc::new(ih))), home: l + 2, sat: l + 2 },
            TyC { clo: env.arena.ty(TyClo::new(e3, Rc::new(step))), home: l + 3, sat: l + 3 },
        ))
    }

    /// `IWf`'s telescope as [`Values::wf_step_telescope`] builds `Wf`'s: the
    /// closures' syntax and their common environment taken apart, the shared
    /// schemas run on the syntax, and each result closed over that
    /// environment extended by the binders conversion is about to push.
    fn iwf_telescope(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        sig: &IWfSigC<'_, 'v, Self>,
        motive_level: &Level,
        motive: &TyC<'v>,
    ) -> R<(TyC<'v>, TyC<'v>, TyC<'v>, TyC<'v>)> {
        let Some((senv, sig)) = iwf_sig_syn(sig) else { return Err(NC) };
        let Some((menv, mbody)) = motive.clo.as_syn() else { return Err(NC) };
        if menv.len() != senv.len() {
            return Err(NC);
        }
        let mbody = amb_ty(menv, mbody);
        let mot = iwf_motive_scrut_ty(&sig);
        let (cs, ih, step) = iwf_step_telescope(&sig, motive_level, &mbody);
        let l = glen(env);
        let senv = &senv.with_gshift(0);
        let e1 = senv.push(env.arena, env.arena.var(LocalLevel::fresh(l)));
        let e2 = e1.push(env.arena, env.arena.var(LocalLevel::fresh(l + 1)));
        let e3 = e2.push(env.arena, env.arena.var(LocalLevel::fresh(l + 2)));
        Ok((
            TyC { clo: env.arena.ty(TyClo::new(e1, Rc::new(mot))), home: l + 1, sat: l + 1 },
            TyC { clo: env.arena.ty(TyClo::new(e1, Rc::new(cs))), home: l + 1, sat: l + 1 },
            TyC { clo: env.arena.ty(TyClo::new(e2, Rc::new(ih))), home: l + 2, sat: l + 2 },
            TyC { clo: env.arena.ty(TyClo::new(e3, Rc::new(step))), home: l + 3, sat: l + 3 },
        ))
    }

    /// `out`'s result type, `term::m_out_ty` run on the signature's syntax
    /// and closed over its environment with the index in `j`'s cell, as
    /// [`Values::iwf_children`] closes `cs`.
    fn m_out_ty(_cv: &mut Conv<'v, Self>, env: &Env<'v>, sig: &MSigC<'_, 'v, Self>, index: &TmC<'v>)
        -> R<TyC<'v>> {
        let Some((senv, sig)) = m_sig_syn(sig) else { return Err(NC) };
        let ty = m_out_ty(&sig.shift_local(1), &Term::Var(LocalVar(0)));
        let rho = senv.with_gshift(0).push(env.arena, open_tm(env, index, 0));
        Ok(TyC::here(env, env.arena.ty(TyClo::new(rho, Rc::new(ty)))))
    }

    /// A step's type, `term::m_step_ty` on the signature's and the
    /// carrier's syntax, closed over their environment extended by `i` and
    /// `x`, the two binders conversion is about to push.
    fn m_step_ty(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        sig: &MSigC<'_, 'v, Self>,
        carrier_level: &Level,
        carrier: &TyC<'v>,
    ) -> R<TyC<'v>> {
        let Some((senv, sig)) = m_sig_syn(sig) else { return Err(NC) };
        let Some((cenv, cbody)) = carrier.clo.as_syn() else { return Err(NC) };
        if cenv.len() != senv.len() {
            return Err(NC);
        }
        let ty = m_step_ty(&sig, carrier_level, &amb_ty(cenv, cbody)).shift_local(1);
        let l = glen(env);
        let e1 = senv.with_gshift(0).push(env.arena, env.arena.var(LocalLevel::fresh(l)));
        let e2 = e1.push(env.arena, env.arena.var(LocalLevel::fresh(l + 1)));
        Ok(TyC { clo: env.arena.ty(TyClo::new(e2, Rc::new(ty))), home: l + 2, sat: l + 2 })
    }

    /// The step telescope's `cs` entry, `iwf_children_ty` at `a := x`, closed
    /// over the signature's environment with the label in `x`'s cell.
    fn iwf_children(
        cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        w: &&'v VTy<'v>,
        label: &TmC<'v>,
    ) -> R<TyC<'v>> {
        let wv = Self::whnf_ty(cv, env, &TyC::value(env, *w))?;
        let VTy::IWf { sig, .. } = &*wv else {
            return Err(NC);
        };
        let parts = IWfSigC::<Values> {
            level: &sig.level,
            idx_level: &sig.idx_level,
            idx: &TyC::here(env, sig.idx),
            shape: &TyC::here(env, sig.shape),
            arity: &TmC::under(env, sig.arity, 1),
            out: &TmC::under(env, sig.out, 1),
            child: &TmC::under(env, sig.child, 2),
        };
        let Some((senv, sig)) = iwf_sig_syn(&parts) else { return Err(NC) };
        let cs = iwf_children_ty(&sig.shift_local(1), &Term::Var(LocalVar(0)));
        let rho = senv.with_gshift(0).push(env.arena, open_tm(env, label, 0));
        Ok(TyC::here(env, env.arena.ty(TyClo::new(rho, Rc::new(cs)))))
    }

    /// `M_Typ[l/ℓ, Δ/g, t/x_T]`. The universe and global halves are syntactic
    /// (design §3.1); the local half — `M[…]` at the scrutinee under `id_Γ` —
    /// is one environment cell.
    fn inst_ty_motive(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        rec: &RecEnv<'v>,
        motive: &Rc<Type>,
        code_level: &Level,
        ctx: &LocalCtx,
        scrut: &TmC<'v>,
    ) -> R<TyC<'v>> {
        let body = motive
            .inst_univ(&[code_level.clone()])
            .apply_global(&GlobalSubst::single(GlobalEntry::Ctx(ctx.clone())));
        let e = rec.0.push(env.arena, open_tm(env, scrut, 0));
        Ok(TyC::here(env, env.arena.ty(TyClo::new(e, Rc::new(body)))))
    }

    fn inst_tm_motive(
        _cv: &mut Conv<'v, Self>,
        env: &Env<'v>,
        rec: &RecEnv<'v>,
        motive: &Rc<Type>,
        code_level: &Level,
        ctx: &LocalCtx,
        ty: &Rc<Type>,
        scrut: &TmC<'v>,
    ) -> R<TyC<'v>> {
        let body = motive.inst_univ(&[code_level.clone()]).apply_global(&GlobalSubst {
            entries: vec![
                GlobalEntry::Ctx(ctx.clone()),
                GlobalEntry::Ty(Rc::clone(ty)),
            ],
        });
        let e = rec.0.push(env.arena, open_tm(env, scrut, 0));
        Ok(TyC::here(env, env.arena.ty(TyClo::new(e, Rc::new(body)))))
    }
}

// ---------------------------------------------------------------------------
// Helpers the impl shares
// ---------------------------------------------------------------------------

/// Spend a closure's pending global offset on syntax read out of it
/// (`docs/kernel/lazy-global-offset-design.md` §5).
/// An `IWf` signature's closures taken apart: their common environment and
/// the syntax, each body with its closure's pending global offset spent (see
/// [`Values::wf_step_telescope`]). `None` when a component is not syntactic
/// or the five were not built in one scope.
fn iwf_sig_syn<'v>(sig: &IWfSigC<'_, 'v, Values>) -> Option<(value::Env<'v>, Rc<IWfSig>)> {
    let (ienv, ibody) = sig.idx.clo.as_syn()?;
    let (senv, sbody) = sig.shape.clo.as_syn()?;
    let (aenv, abody) = sig.arity.clo.as_syn()?;
    let (oenv, obody) = sig.out.clo.as_syn()?;
    let (cenv, cbody) = sig.child.clo.as_syn()?;
    let n = senv.len();
    if [ienv.len(), aenv.len(), oenv.len(), cenv.len()].iter().any(|&k| k != n) {
        return None;
    }
    let syn = IWfSig {
        level: sig.level.clone(),
        idx_level: sig.idx_level.clone(),
        idx: amb_ty(ienv, ibody),
        shape: amb_ty(senv, sbody),
        arity: amb_tm(aenv, abody),
        out: amb_tm(oenv, obody),
        child: amb_tm(cenv, cbody),
    };
    Some((senv.clone(), Rc::new(syn)))
}

/// An `M` signature's view: `shape`, `pos` and `next` under one, two and
/// three of its own binders.
fn m_sig_view<'a, 'v>(env: &Env<'v>, sig: &'a VMSig<'v>) -> MSigC<'a, 'v, Values> {
    MSigC {
        level: &sig.level,
        pos_level: &sig.pos_level,
        idx_level: &sig.idx_level,
        idx: TyC::here(env, sig.idx),
        shape: TyC::under(env, sig.shape, 1),
        pos: TyC::under(env, sig.pos, 2),
        next: TmC::under(env, sig.next, 3),
    }
}

/// [`iwf_sig_syn`] for an `M` signature.
fn m_sig_syn<'v>(sig: &MSigC<'_, 'v, Values>) -> Option<(value::Env<'v>, Rc<MSig>)> {
    let (ienv, ibody) = sig.idx.clo.as_syn()?;
    let (senv, sbody) = sig.shape.clo.as_syn()?;
    let (penv, pbody) = sig.pos.clo.as_syn()?;
    let (nenv, nbody) = sig.next.clo.as_syn()?;
    let n = senv.len();
    if [ienv.len(), penv.len(), nenv.len()].iter().any(|&k| k != n) {
        return None;
    }
    let syn = MSig {
        level: sig.level.clone(),
        pos_level: sig.pos_level.clone(),
        idx_level: sig.idx_level.clone(),
        idx: amb_ty(ienv, ibody),
        shape: amb_ty(senv, sbody),
        pos: amb_ty(penv, pbody),
        next: amb_tm(nenv, nbody),
    };
    Some((senv.clone(), Rc::new(syn)))
}

fn amb_ty<'v>(env: &value::Env<'v>, t: &Rc<Type>) -> Rc<Type> {
    match env.gshift() {
        0 => Rc::clone(t),
        k => Rc::new(t.shift_global(k)),
    }
}

fn amb_tm<'v>(env: &value::Env<'v>, t: &Rc<Term>) -> Rc<Term> {
    match env.gshift() {
        0 => Rc::clone(t),
        k => Rc::new(t.shift_global(k)),
    }
}

/// The payload of `sigma` is ambient, and so is the body: a closure under a
/// global binder — which is what every caller of this passes — is built with
/// its offset already spent (`docs/kernel/lazy-global-offset-design.md` §4).
fn inst_global_ty<'v>(env: &Env<'v>, body: &TyC<'v>, sigma: GlobalSubst) -> R<TyC<'v>> {
    let Some((benv, bbody)) = body.clo.as_syn() else {
        return Err(NC);
    };
    debug_assert_eq!(benv.gshift(), 0, "a binder body is materialized (design §4)");
    Ok(TyC::here(
        env,
        env.arena.ty(TyClo::new(*benv, Rc::new(bbody.apply_global(&sigma)))),
    ))
}

fn proj_elim<'v>(
    env: &Env<'v>,
    first: bool,
    fst_level: &Level,
    snd_level: &Level,
    fst_ty: &TyC<'v>,
    snd_ty: &TyC<'v>,
) -> Elim<'v> {
    let (fl, sl) = (fst_level.clone(), snd_level.clone());
    let (ft, st) = (open_ty(env, fst_ty, 0), open_ty(env, snd_ty, 1));
    let ann = Some(env.arena.sig_ann(SigAnn { fst_level: fl, snd_level: sl, fst_ty: ft, snd_ty: st }));
    if first {
        Elim::Fst { ann }
    } else {
        Elim::Snd { ann }
    }
}

/// The environment a recursor's Γ-scoped syntax is read in, carried across
/// the telescope [`Dom::push_spec`] pushed.
fn rec_env<'v>(rec: &RecEnv<'v>, env: &Env<'v>) -> value::Env<'v> {
    let (tu, tg, tl) = env.tele;
    let mut e = value::shift::env(
        &rec.0,
        Outer { arena: env.arena, univs: tu, globals: tg },
    );
    let base = glen(env) - tl;
    for i in 0..tl {
        e = e.push(env.arena, env.arena.var(LocalLevel(base + i)));
    }
    e
}

/// A neutral's view: its outermost elimination, with the shorter spine as the
/// function or scrutinee. The empty spine is the head itself.
fn view_neutral<'a, 'v>(env: &Env<'v>, n: &'a VNeutral<'v>) -> TmView<'a, 'v, Values> {
    let Some(last) = n.spine.last() else {
        return match &n.head {
            // A concrete local's identity is its **level**; the arms want the
            // index the syntax domain would have shown, and `var_type` reads
            // Γ by the same index.
            // A level Γ does not hold (a probe's reserved variable) has no
            // index; it reads as one past every context, which `var_type`
            // misses.
            Head::Var(lvl) => {
                TmView::Var(lvl.to_index(glen(env)).unwrap_or(LocalVar(u32::MAX)))
            }
            // A variable of the abstract prefix: past the concrete entries,
            // so `var_type` misses — which is what the syntax domain does
            // with the same variable.
            Head::BaseVar(d) => TmView::Var(LocalVar(glen(env) + d)),
            Head::Global { var, subst } => TmView::GlobalTm { var: *var, subst },
            _ => TmView::Opaque,
        };
    };
    let head = TmC::value(env, spine_head(env.arena, n));
    match last {
        Elim::App { ann, arg } => TmView::App {
            levels: ann.as_ref().map(|a| (&a.dom_level, &a.cod_level)),
            fun: head,
            arg: TmC::here(env, *arg),
        },
        Elim::UApp { levels } => TmView::UApp { levels, fun: head },
        Elim::CtxApp { ctx } => TmView::CtxApp { ctx, fun: head },
        Elim::TyApp { arg } => TmView::TyApp { arg, fun: head },
        // A value's projection elim always has its levels: the evaluator
        // reads them off the Σ when it builds the elim, whichever spelling
        // the syntax used.
        // A checked projection stores no annotation, so the view has no
        // levels, as at the syntax domain, and the arm in `conv.rs` treats
        // the pair as `Option`.
        Elim::Fst { ann } => TmView::Fst {
            levels: ann.as_ref().map(|a| (&a.fst_level, &a.snd_level)),
            pair: head,
        },
        Elim::Snd { ann } => TmView::Snd {
            levels: ann.as_ref().map(|a| (&a.fst_level, &a.snd_level)),
            pair: head,
        },
        Elim::ElimNat(en) => TmView::ElimNat {
            level: &en.level,
            motive: TyC::under(env, en.motive, 1),
            base: TmC::here(env, en.base),
            // The step is scoped in `(Γ, x, y)`, as in reduce.rs.
            step: TmC::under(env, en.step, 2),
            scrut: head,
        },
        Elim::ElimEmpty { level, scrut_level, motive } => TmView::ElimEmpty {
            level,
            scrut_level,
            motive: TyC::under(env, *motive, 1),
            scrut: head,
        },
        Elim::ElimSEmpty { level, scrut_level, motive } => TmView::ElimSEmpty {
            level,
            scrut_level,
            motive: TyC::under(env, *motive, 1),
            scrut: head,
        },
        Elim::ElimSquash(es) => TmView::ElimSquash {
            src_level: &es.src_level,
            dst_level: &es.dst_level,
            src_ty: TyC::here(env, es.src_ty),
            motive: TyC::under(env, es.motive, 1),
            scrut: head,
        },
        Elim::UnsquashEmpty { level } => TmView::UnsquashEmpty { level },
        Elim::Case(c) => TmView::Case {
            lhs_level: &c.lhs_level,
            rhs_level: &c.rhs_level,
            motive_level: &c.motive_level,
            lhs: TyC::here(env, c.lhs),
            rhs: TyC::here(env, c.rhs),
            motive: TyC::under(env, c.motive, 1),
            case_l: TmC::under(env, c.case_l, 1),
            case_r: TmC::under(env, c.case_r, 1),
            scrut: head,
        },
        Elim::ElimW(ew) => TmView::ElimW {
            shape_level: &ew.shape_level,
            pos_level: &ew.pos_level,
            motive_level: &ew.motive_level,
            shape: TyC::here(env, ew.shape),
            pos: TyC::under(env, ew.pos, 1),
            motive: TyC::under(env, ew.motive, 1),
            // `(Γ, a, f, ih)`.
            step: TmC::under(env, ew.step, 3),
            scrut: head,
        },
        Elim::ElimWf(ewf) => TmView::ElimWf {
            level: &ewf.level,
            motive_level: &ewf.motive_level,
            shape: TyC::here(env, ewf.shape),
            arity: TmC::under(env, ewf.arity, 1),
            motive: TyC::under(env, ewf.motive, 1),
            // `(Γ, a, cs, ih)`.
            step: TmC::under(env, ewf.step, 3),
            scrut: head,
        },
        Elim::ElimIWf(eiwf) => TmView::ElimIWf {
            level: &eiwf.sig.level,
            idx_level: &eiwf.sig.idx_level,
            motive_level: &eiwf.motive_level,
            idx: TyC::here(env, eiwf.sig.idx),
            shape: TyC::here(env, eiwf.sig.shape),
            arity: TmC::under(env, eiwf.sig.arity, 1),
            out: TmC::under(env, eiwf.sig.out, 1),
            child: TmC::under(env, eiwf.sig.child, 2),
            // `(Γ, j, z)`.
            motive: TyC::under(env, eiwf.motive, 2),
            // `(Γ, a, cs, ih)`.
            step: TmC::under(env, eiwf.step, 3),
            index: TmC::here(env, eiwf.index),
            scrut: head,
        },
        Elim::Out { sig, index } => {
            TmView::Out { sig: m_sig_view(env, sig), index: TmC::here(env, *index), scrut: head }
        }
        Elim::J(j) => TmView::J {
            ty_level: &j.ty_level,
            motive_level: &j.motive_level,
            ty: TyC::here(env, j.ty),
            lhs: TmC::here(env, j.lhs),
            // `(Γ, y, p)`.
            motive: TyC::under(env, j.motive, 2),
            case: TmC::here(env, j.case),
            rhs: TmC::here(env, j.rhs),
            proof: head,
        },
        Elim::LetBoxTy(lb) => TmView::LetBoxTy {
            motive_level: &lb.motive_level,
            code_level: &lb.code_level,
            ctx: &lb.ctx,
            motive: TyC::under(env, lb.motive, 1),
            // The body binds a *global*, not a local: no pending local
            // binder, and `under_tele_tm` is what moves it.
            body: TmC::here(env, lb.body),
            scrut: head,
        },
        Elim::LetBoxTm(lb) => TmView::LetBoxTm {
            motive_level: &lb.motive_level,
            code_level: &lb.code_level,
            ctx: &lb.ctx,
            ty: &lb.ty,
            motive: TyC::under(env, lb.motive, 1),
            body: TmC::here(env, lb.body),
            scrut: head,
        },
        Elim::ElimCodeTy(ec) => TmView::ElimCodeTy {
            ty_motive_level: &ec.ty_motive_level,
            tm_motive_level: &ec.tm_motive_level,
            motives: Rc::clone(&ec.motives),
            branches: Rc::clone(&ec.branches),
            code_level: &ec.code_level,
            ctx: &ec.ctx,
            scrut: head,
            rec: RecEnv(ec.env),
        },
        Elim::ElimCodeTm(ec) => TmView::ElimCodeTm {
            ty_motive_level: &ec.ty_motive_level,
            tm_motive_level: &ec.tm_motive_level,
            motives: Rc::clone(&ec.motives),
            branches: Rc::clone(&ec.branches),
            code_level: &ec.code_level,
            ctx: &ec.ctx,
            ty: &ec.ty,
            scrut: head,
            rec: RecEnv(ec.env),
        },
    }
}

// ---------------------------------------------------------------------------
// Deferred types (docs/elaborator/intro-by-type-design.md §3.3)
// ---------------------------------------------------------------------------

/// Evaluate a checker description into this query's arena.
///
/// `depth` is the Γ-length the description denotes in; a `Sel` carries its
/// own, so only the top-level call has to supply one. Nothing here weakens
/// anything: a value's variables are de Bruijn **levels**, so a type formed
/// in a prefix of Γ evaluates in the identity environment of *that* prefix
/// and is already correct in the longer scope. That is what makes a
/// description arena-free — the alternative was a closure, and a closure
/// needs an arena that outlives the query that made it.
///
/// `delta_final` is the one policy bit. Selecting a component must expose a
/// former, so every *intermediate* step unfolds definitions; the result is
/// unfolded only when the caller is `Tc::view`, whose contract is the
/// rewriter's δ-transparent whnf. `Conv::ity_root` passes `false` and leaves
/// δ where conversion's own arms decide it.
pub(crate) fn eval_ity<'v>(
    cv: &mut Conv<'v, Values>,
    env: &Env<'v>,
    t: &ITy,
    depth: u32,
    delta_final: bool,
) -> R<&'v VTy<'v>> {
    run_r(cv, env, |ev| eval_ity_in(ev, env, t, depth, delta_final))
}

/// [`eval_ity`] inside an existing [`Eval`] run so a deep [`ITy::Sel`] chain
/// reuses one evaluator and its stacks instead of borrowing/returning stacks
/// at every selection node.
pub(crate) fn eval_ity_in<'v>(
    ev: &mut Eval<'_, 'v>,
    env: &Env<'v>,
    t: &ITy,
    depth: u32,
    delta_final: bool,
) -> R<&'v VTy<'v>> {
    match t {
        ITy::Owned(s) => eval_ity_syn_in(ev, s, depth, delta_final),
        ITy::Syn(s) => eval_ity_syn_in(ev, s, depth, delta_final),
        ITy::At { ty, depth } => eval_ity_syn_in(ev, ty, *depth, delta_final),
        ITy::Sel { of, sel, at_depth } => {
            crate::stats::sel_evals(1);
            let w = eval_ity_in(ev, env, of, sel.of_depth(*at_depth), true)?;
            select_ity_in(ev, env, w, sel, *at_depth, delta_final)
        }
    }
}

/// One selection from an already viewed type inside an existing [`Eval`] run.
pub(crate) fn select_ity_in<'v>(
    ev: &mut Eval<'_, 'v>,
    env: &Env<'v>,
    w: &'v VTy<'v>,
    sel: &Sel,
    at_depth: u32,
    delta_final: bool,
) -> R<&'v VTy<'v>> {
    let c: &'v TyClo<'v> = match (&*w, sel) {
        (VTy::Sigma { fst, .. }, Sel::Fst) => fst,
        (VTy::Sigma { snd, .. }, Sel::Snd(_)) => snd,
        (VTy::Sum { lhs, .. }, Sel::Lhs) => lhs,
        (VTy::Sum { rhs, .. }, Sel::Rhs) => rhs,
        (VTy::Pi { dom, .. }, Sel::Dom) => dom,
        (VTy::Pi { cod, .. }, Sel::Cod) => cod,
        (VTy::Pi { cod, .. }, Sel::App(_)) => cod,
        // The description was formed by a rule that had already
        // viewed `of` and found the former; a different head here
        // means the two disagree, which is a mismatch and not a
        // panic.
        _ => return Err(NC),
    };
    let arg: Option<&'v TmClo<'v>> = match sel {
        // Unevaluated: a component that does not mention the binder never
        // asks for it, and one that does shares the spine below it.
        Sel::Snd(a) | Sel::App(a) => Some(env.arena.subject(a, at_depth)),
        Sel::Cod => Some(env.arena.var(LocalLevel(at_depth.saturating_sub(1)))),
        _ => None,
    };
    let v = match arg {
        Some(a) => ev.apply_ty(c, &[a]).map_err(|_| crate::conv::ConvError::OutOfFuel)?,
        None => ev.force_ty(c).map_err(|_| crate::conv::ConvError::OutOfFuel)?,
    };
    if delta_final {
        ev.delta_whnf_ty(v).map_err(|_| crate::conv::ConvError::OutOfFuel)
    } else {
        Ok(v)
    }
}

/// [`eval_ity`] on the syntax case inside an existing [`Eval`] run.
fn eval_ity_syn_in<'v>(
    ev: &mut Eval<'_, 'v>,
    s: &Type,
    depth: u32,
    delta_final: bool,
) -> R<&'v VTy<'v>> {
    let rho = value::Env::identity(depth);
    let v = ev.eval_ty(s, &rho).map_err(|_| crate::conv::ConvError::OutOfFuel)?;
    if delta_final {
        ev.delta_whnf_ty(v).map_err(|_| crate::conv::ConvError::OutOfFuel)
    } else {
        Ok(v)
    }
}
