//! Unit tests and negative soundness controls for `K0` (`heather-core-kernel`).

use heather_core_kernel::check::{CheckConfig, Ctx, DeclStatus, Error, check_env, infer};
use heather_core_kernel::conv::{is_def_eq, is_def_eq_ty};
use heather_core_kernel::expr::{
    Decl, Env, Expr, Node, app, fst, konst, lam, mk_fin, mk_nth, mk_vec, pair, pi, rc, sigma, snd,
    var,
};
use heather_core_kernel::reduce::{Budget, whnf};
use heather_core_kernel::subst::{lift, subst, subst2, subst3};
use heather_core_kernel::wire::{MAX_WIRE_DEPTH, WireError, decode, encode, encode_bin, prune};

fn nat() -> Expr {
    rc(Node::Nat)
}

fn zero() -> Expr {
    rc(Node::Zero)
}

fn succ(n: Expr) -> Expr {
    rc(Node::Succ(n))
}

fn num(n: u64) -> Expr {
    let mut e = zero();
    for _ in 0..n {
        e = succ(e);
    }
    e
}

#[test]
fn substitution_budget_is_bounded_even_with_large_step_limits() {
    use heather_core_kernel::reduce::{MAX_SUBST_FUEL, SUBST_FUEL_PER_STEP};

    assert_eq!(Budget::new(1).subst_fuel, SUBST_FUEL_PER_STEP);
    assert_eq!(Budget::new(u64::MAX).subst_fuel, MAX_SUBST_FUEL);
}

#[test]
fn substitution_limit_exhaustion_blocks_dependents() {
    use heather_core_kernel::check::check_env_with_subst_limit;

    let decls = [
        Decl {
            name: "id_zero".into(),
            ty: rc(Node::Id(nat(), zero(), zero())),
            body: Some(app(lam(nat(), rc(Node::Refl(nat(), var(0)))), zero())),
        },
        Decl {
            name: "copy".into(),
            ty: rc(Node::Id(nat(), zero(), zero())),
            body: Some(konst(0)),
        },
    ];
    let cfg = CheckConfig::default();
    assert_eq!(check_env(&decls, cfg).verified_count(), 2);
    let report = check_env_with_subst_limit(&decls, cfg, 0);
    assert!(matches!(report.statuses[0], DeclStatus::SkippedFuel));
    assert_eq!(report.verified_count(), 0);
}

#[test]
fn expose_blocked_eliminator_before_unfolding_its_result() {
    // An older index selects a newer, expensive word. Both directions should
    // meet at the folded definition, even with too little fuel to evaluate it.
    let ty = pi(nat(), nat());
    let word = (0..80).fold(lam(nat(), var(0)), |x, _| app(lam(ty.clone(), var(0)), x));
    let decls = [
        Decl { name: "index".into(), ty: nat(), body: Some(zero()) },
        Decl { name: "word".into(), ty: ty.clone(), body: Some(word) },
    ];
    let report = check_env(&decls, CheckConfig::default());
    assert_eq!(report.verified_count(), 2);
    let lookup = rc(Node::ElimNat(ty.clone(), konst(1), var(0), konst(0)));
    for (a, b) in [(&lookup, &konst(1)), (&konst(1), &lookup)] {
        let eq = is_def_eq(&report.env, &mut Ctx::new(), a, b, &ty, &mut Budget::new(32));
        assert!(eq.unwrap());
    }
}

#[test]
fn memoized_results_follow_the_global_environment() {
    let define = |body| {
        let decl = Decl { name: "T".into(), ty: rc(Node::Sort(0)), body: Some(body) };
        let report = check_env(&[decl], CheckConfig::default());
        assert_eq!(report.verified_count(), 1);
        report.env
    };
    let first = define(nat());
    let second = define(rc(Node::Unit(0)));
    let t = konst(0);
    let n = nat();
    let term = app(lam(t.clone(), var(0)), zero());
    let mut ctx = Ctx::new();
    let mut budget = Budget::new(1000);
    assert_eq!(whnf(&first, &t, true, &mut budget), Ok(n.clone()));
    assert_eq!(is_def_eq_ty(&first, &mut ctx, &t, &n, &mut budget), Ok(true));
    assert!(infer(&first, &mut ctx, &term, &mut budget).is_ok());

    // Same expression pointers and local scope, different meaning of @0.
    assert_eq!(whnf(&second, &t, true, &mut budget), Ok(rc(Node::Unit(0))));
    assert_eq!(is_def_eq_ty(&second, &mut ctx, &t, &n, &mut budget), Ok(false));
    assert!(matches!(infer(&second, &mut ctx, &term, &mut budget), Err(Error::TypeMismatch { .. })));
}

#[test]
fn simultaneous_substitution_respects_binder_depth_and_argument_order() {
    use heather_core_kernel::subst::subst_many_b;
    let shared = app(var(1), var(0));
    let body = app(shared.clone(), lam(shared.clone(), app(shared, var(3))));
    let mut budget = Budget::new(100);
    let result = subst_many_b(&body, &[var(7), var(2)], &mut budget).unwrap();
    let outside = app(var(7), var(2));
    assert_eq!(result, app(outside.clone(), lam(outside, app(app(var(3), var(0)), var(1)))));
}

#[test]
fn subst_simultaneous_laws() {
    // Under 2 binders (Var(1) = outer, Var(0) = inner, Var(2) = ambient #0):
    let e = app(app(var(2), var(1)), var(0));
    let out = subst2(&e, &var(10), &var(20));
    assert_eq!(out, app(app(var(0), var(10)), var(20)));

    // Under 3 binders (Var(2), Var(1), Var(0), Var(3) = ambient #0):
    let e3 = app(app(app(var(3), var(2)), var(1)), var(0));
    let out3 = subst3(&e3, &var(10), &var(20), &var(30));
    assert_eq!(out3, app(app(app(var(0), var(10)), var(20)), var(30)));

    // Lifting and immediately substituting cancels on closed/open terms.
    let t = app(var(0), var(3));
    assert_eq!(subst(&lift(&t, 1, 0), &num(5)), t);
}

#[test]
fn nat_add_and_proof_by_induction() {
    // decl 0: add : Nat -> Nat -> Nat
    // add = λ(m : Nat). λ(n : Nat). elim_Nat(_. Nat, n, _ ih. S ih, m)
    let add_ty = pi(nat(), pi(nat(), nat()));
    let add_body = lam(
        nat(),
        lam(
            nat(),
            rc(Node::ElimNat(nat(), var(0), succ(var(0)), var(1))),
        ),
    );

    // decl 1: add_two_three : Id(Nat, add 2 3, 5) := refl(Nat, 5)
    let two_plus_three = app(app(konst(0), num(2)), num(3));
    let eq_ty = rc(Node::Id(nat(), two_plus_three, num(5)));
    let eq_body = rc(Node::Refl(nat(), num(5)));

    // decl 2: add_zero_left : Π(n : Nat). Id(Nat, add 0 n, n) := λn. refl(Nat, n)
    let azl_ty = pi(nat(), rc(Node::Id(nat(), app(app(konst(0), zero()), var(0)), var(0))));
    let azl_body = lam(nat(), rc(Node::Refl(nat(), var(0))));

    // decl 3: add_zero_right : Π(n : Nat). Id(Nat, add n 0, n)
    // proved by ElimNat + J (congruence of S).
    let azr_motive = rc(Node::Id(nat(), app(app(konst(0), var(0)), zero()), var(0)));
    let azr_base = rc(Node::Refl(nat(), zero()));
    // Under (k : Nat, ih : Id(Nat, add k 0, k)):
    // J(y p. Id(Nat, S(add k 0), S y), refl(Nat, S(add k 0)), ih)
    let add_k_0 = app(app(konst(0), var(1)), zero());
    let j_motive = rc(Node::Id(
        nat(),
        succ(lift(&add_k_0, 2, 0)),
        succ(var(1)),
    ));
    let j_base = rc(Node::Refl(nat(), succ(add_k_0)));
    let azr_step = rc(Node::J(j_motive, j_base, var(0)));
    let azr_ty = pi(nat(), azr_motive.clone());
    let azr_body = lam(nat(), rc(Node::ElimNat(azr_motive, azr_base, azr_step, var(0))));

    let decls = vec![
        Decl { name: "add".into(), ty: add_ty, body: Some(add_body) },
        Decl { name: "add_2_3".into(), ty: eq_ty, body: Some(eq_body) },
        Decl { name: "add_zero_left".into(), ty: azl_ty, body: Some(azl_body) },
        Decl { name: "add_zero_right".into(), ty: azr_ty, body: Some(azr_body) },
    ];

    // Round-trip through the wire format before checking.
    let encoded = encode(&decls);
    let decoded = decode(&encoded).expect("wire decode");
    let report = check_env(&decoded, CheckConfig::default());
    assert_eq!(report.statuses, vec![DeclStatus::Verified; 4]);
}

#[test]
fn pi_sigma_unit_eta_and_irrelevance() {
    // Pi η: Π(f : Nat -> Nat). Id(Nat -> Nat, f, λx. f x)
    let f_ty = pi(nat(), nat());
    let pi_eta_ty = pi(
        f_ty.clone(),
        rc(Node::Id(f_ty.clone(), var(0), lam(nat(), app(var(1), var(0))))),
    );
    let pi_eta_body = lam(f_ty, rc(Node::Refl(pi(nat(), nat()), var(0))));

    // Sigma η: Π(p : Σ(_ : Nat). Nat). Id(Σ(_ : Nat). Nat, p, ⟨fst p, snd p⟩)
    let p_ty = sigma(nat(), nat());
    let reconstructed = pair(nat(), nat(), fst(var(0)), snd(var(0)));
    let sig_eta_ty = pi(p_ty.clone(), rc(Node::Id(p_ty.clone(), var(0), reconstructed)));
    let sig_eta_body = lam(p_ty.clone(), rc(Node::Refl(p_ty, var(0))));

    // Unit η: Π(x y : Unit^1). Id(Unit^1, x, y) := λx y. refl(Unit^1, x)
    let u1 = rc(Node::Unit(1));
    let unit_eta_ty = pi(
        u1.clone(),
        pi(u1.clone(), rc(Node::Id(u1.clone(), var(1), var(0)))),
    );
    let unit_eta_body = lam(u1.clone(), lam(u1.clone(), rc(Node::Refl(u1, var(1)))));

    // sEq irrelevance: Π(p q : sEq(Nat, 0, 0)). Id(sEq(Nat, 0, 0), p, q)
    let seq_ty = rc(Node::SEq(nat(), zero(), zero()));
    let seq_uip_ty = pi(
        seq_ty.clone(),
        pi(seq_ty.clone(), rc(Node::Id(seq_ty.clone(), var(1), var(0)))),
    );
    let seq_uip_body = lam(
        seq_ty.clone(),
        lam(seq_ty.clone(), rc(Node::Refl(seq_ty, var(1)))),
    );

    // Squash irrelevance: Π(a b : Nat). Id(∥Nat∥, squash a, squash b)
    let sq_nat = rc(Node::Squash(nat()));
    let sq_irr_ty = pi(
        nat(),
        pi(
            nat(),
            rc(Node::Id(
                sq_nat.clone(),
                rc(Node::MkSquash(nat(), var(1))),
                rc(Node::MkSquash(nat(), var(0))),
            )),
        ),
    );
    let sq_irr_body = lam(
        nat(),
        lam(nat(), rc(Node::Refl(sq_nat, rc(Node::MkSquash(nat(), var(1)))))),
    );

    let decls = vec![
        Decl { name: "pi_eta".into(), ty: pi_eta_ty, body: Some(pi_eta_body) },
        Decl { name: "sig_eta".into(), ty: sig_eta_ty, body: Some(sig_eta_body) },
        Decl { name: "unit_eta".into(), ty: unit_eta_ty, body: Some(unit_eta_body) },
        Decl { name: "seq_uip".into(), ty: seq_uip_ty, body: Some(seq_uip_body) },
        Decl { name: "squash_irr".into(), ty: sq_irr_ty, body: Some(sq_irr_body) },
    ];
    let report = check_env(&decls, CheckConfig::default());
    assert_eq!(report.statuses, vec![DeclStatus::Verified; 5]);
}

#[test]
fn wf_and_derived_vec_fin_nth_eta() {
    // Binary trees of Nats via Wf^0(x : Unit^0 + Nat). case(0, 2, x):
    //   leaf = inl ⟨⟩ (arity 0), node(n) = inr n (arity 2).
    let shape = rc(Node::Sum(rc(Node::Unit(0)), nat()));
    let arity = rc(Node::Case(nat(), zero(), num(2), var(0)));
    let tree = rc(Node::Wf(0, shape.clone(), arity.clone()));

    // Verify `sup_f(inr n, cs)` converts with `sup_f(inr n, ⟨nth cs 0, ⟨nth cs 1, ⟨⟩⟩⟩)`
    // at an OPEN `cs : Vec^0(Tree, 2)` — the defining feature of Wf!
    let vec2 = mk_vec(0, &tree, &num(2));
    let fin0 = rc(Node::Inl(rc(Node::Unit(0)), mk_fin(&num(1)), rc(Node::Triv(0))));
    let fin1 = rc(Node::Inr(
        rc(Node::Unit(0)),
        mk_fin(&num(1)),
        rc(Node::Inl(rc(Node::Unit(0)), mk_fin(&zero()), rc(Node::Triv(0)))),
    ));
    let c0 = mk_nth(0, &tree, &num(2), &var(0), &fin0);
    let c1 = mk_nth(0, &tree, &num(2), &var(0), &fin1);
    let tail_ty = mk_vec(0, &tree, &num(1));
    let rebuilt_cs = pair(
        tree.clone(),
        tail_ty.clone(),
        c0,
        pair(tree.clone(), rc(Node::Unit(0)), c1, rc(Node::Triv(0))),
    );
    let lhs = rc(Node::Supf(
        0,
        shape.clone(),
        arity.clone(),
        rc(Node::Inr(rc(Node::Unit(0)), nat(), var(1))),
        var(0),
    ));
    let rhs = rc(Node::Supf(
        0,
        shape,
        arity,
        rc(Node::Inr(rc(Node::Unit(0)), nat(), var(1))),
        rebuilt_cs,
    ));

    let thm_ty = pi(nat(), pi(vec2.clone(), rc(Node::Id(tree.clone(), lhs.clone(), rhs))));
    let thm_body = lam(nat(), lam(vec2, rc(Node::Refl(tree, lhs))));

    let decls = vec![Decl { name: "wf_children_eta".into(), ty: thm_ty, body: Some(thm_body) }];
    let decoded = decode(&encode(&decls)).expect("wire roundtrip");
    let report = check_env(&decoded, CheckConfig::default());
    assert_eq!(report.statuses, vec![DeclStatus::Verified]);
}

#[test]
fn negative_soundness_controls() {
    // 1. Id has NO K / UIP: Π(x : Nat)(p : Id(Nat, x, x)). Id(Id(Nat, x, x), p, refl x) := refl p
    let id_xx = rc(Node::Id(nat(), var(0), var(0)));
    let bad_k_ty = pi(
        nat(),
        pi(
            id_xx.clone(),
            rc(Node::Id(
                rc(Node::Id(nat(), var(1), var(1))),
                var(0),
                rc(Node::Refl(nat(), var(1))),
            )),
        ),
    );
    let bad_k_body = lam(
        nat(),
        lam(
            id_xx,
            rc(Node::Refl(rc(Node::Id(nat(), var(1), var(1))), var(0))),
        ),
    );
    let r = check_env(
        &[Decl { name: "uip".into(), ty: bad_k_ty, body: Some(bad_k_body) }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::TypeMismatch { .. })));

    // 2. Non-cumulativity: ⟨⟩^0 does NOT inhabit Unit^1.
    let r = check_env(
        &[Decl { name: "bad_level".into(), ty: rc(Node::Unit(1)), body: Some(rc(Node::Triv(0))) }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::TypeMismatch { .. })));

    // 3. srefl(Nat, 0) does NOT inhabit sEq(Nat, 0, 1).
    let r = check_env(
        &[Decl {
            name: "bad_seq".into(),
            ty: rc(Node::SEq(nat(), zero(), num(1))),
            body: Some(rc(Node::SRefl(nat(), zero()))),
        }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::TypeMismatch { .. })));

    // 4. Bodyless axioms are rejected when allow_axioms = false.
    let r = check_env(
        &[Decl { name: "false_ax".into(), ty: rc(Node::Empty(0)), body: None }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::AxiomDisallowed(_))));

    // 5. Forward / self Const reference is rejected.
    let r = check_env(
        &[Decl { name: "self_ref".into(), ty: nat(), body: Some(konst(0)) }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::UnknownConst(0))));

    // 6. Unbound variable in declaration is rejected.
    let r = check_env(
        &[Decl { name: "open".into(), ty: nat(), body: Some(var(0)) }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::UnboundVar(0))));

    // 7. Eliminating Squash into a non-Squash type is rejected.
    let bad_sq_ty = pi(rc(Node::Squash(nat())), nat());
    let bad_sq_body = lam(
        rc(Node::Squash(nat())),
        rc(Node::ElimSquash(nat(), rc(Node::MkSquash(nat(), var(0))), var(0))),
    );
    let r = check_env(
        &[Decl { name: "bad_squash".into(), ty: bad_sq_ty, body: Some(bad_sq_body) }],
        CheckConfig::default(),
    );
    assert!(matches!(r.statuses[0], DeclStatus::Rejected(Error::TypeMismatch { .. })));
}

#[test]
fn sound_fuel_skipping_poisons_dependents_only() {
    // decl 0: add : Nat -> Nat -> Nat (tiny, succeeds)
    let add_ty = pi(nat(), pi(nat(), nat()));
    let add_body = lam(
        nat(),
        lam(nat(), rc(Node::ElimNat(nat(), var(0), succ(var(0)), var(1)))),
    );
    // decl 1: expensive : Id(Nat, add 200 200, 400) := refl 400 (exceeds tiny fuel)
    let big_ty = rc(Node::Id(nat(), app(app(konst(0), num(200)), num(200)), num(400)));
    let big_body = rc(Node::Refl(nat(), num(400)));
    // decl 2: uses_expensive : Id(Nat, add 200 200, 400) := @1 (depends on skipped decl 1)
    let dep_ty = big_ty.clone();
    let dep_body = konst(1);
    // decl 3: independent : Id(Nat, add 1 1, 2) := refl 2 (depends only on decl 0)
    let ind_ty = rc(Node::Id(nat(), app(app(konst(0), num(1)), num(1)), num(2)));
    let ind_body = rc(Node::Refl(nat(), num(2)));

    let decls = vec![
        Decl { name: "add".into(), ty: add_ty, body: Some(add_body) },
        Decl { name: "expensive".into(), ty: big_ty, body: Some(big_body) },
        Decl { name: "uses_expensive".into(), ty: dep_ty, body: Some(dep_body) },
        Decl { name: "independent".into(), ty: ind_ty, body: Some(ind_body) },
    ];
    let report = check_env(
        &decls,
        CheckConfig {
            fuel_per_decl: 300,
            allow_axioms: false,
            max_level: None,
        },
    );
    assert_eq!(report.statuses[0], DeclStatus::Verified);
    assert_eq!(report.statuses[1], DeclStatus::SkippedFuel);
    assert_eq!(report.statuses[2], DeclStatus::SkippedDependsOn(vec![1]));
    assert_eq!(report.statuses[3], DeclStatus::Verified);

    // Verify skipped decl 1 is genuinely absent from the trusted Env.
    assert!(report.env.get(1).is_none());
    assert!(report.env.get(2).is_none());
    let mut budget = Budget::new(1000);
    let mut ctx = Ctx::new();
    assert_eq!(
        infer(&report.env, &mut ctx, &konst(1), &mut budget),
        Err(Error::UnknownConst(1))
    );
}

#[test]
fn whnf_and_conv_smoke() {
    let env = Env::new();
    let mut ctx = Ctx::new();
    let mut b = Budget::new(1000);
    let id_fn = lam(nat(), var(0));
    let redex = app(id_fn, num(3));
    assert_eq!(whnf(&env, &redex, true, &mut b).unwrap(), num(3));
    assert!(is_def_eq(&env, &mut ctx, &redex, &num(3), &nat(), &mut b).unwrap());
    assert!(!is_def_eq(&env, &mut ctx, &num(2), &num(3), &nat(), &mut b).unwrap());
}

#[test]
fn depth_limits_and_hash_consing_and_pruning() {
    // 1. Wire decode rejects adversarial deep chains before building deep Rc trees.
    let mut deep_wire = String::from("k0 1\nn zero\n");
    for i in 0..=MAX_WIRE_DEPTH {
        deep_wire.push_str(&format!("n succ {i}\n"));
    }
    assert!(matches!(
        decode(&deep_wire),
        Err(WireError::DepthLimit { max, .. }) if max == MAX_WIRE_DEPTH
    ));

    // 2. Runtime Budget depth cap rejects overly nested terms cleanly without overflow,
    //    while iterative `Succ`/`NatLit` peeling handles large unary naturals in O(1) depth.
    let env = Env::new();
    let mut ctx = Ctx::new();
    let mut tight = Budget::with_max_depth(100_000, 16);
    let mut deep_lam = var(0);
    for _ in 0..30 {
        deep_lam = lam(nat(), deep_lam);
    }
    assert_eq!(infer(&env, &mut ctx, &deep_lam, &mut tight), Err(Error::DepthLimit));
    let mut nat_budget = Budget::with_max_depth(100_000, 16);
    let big_unary = num(2500);
    let big_lit = rc(Node::NatLit(2500));
    assert_eq!(infer(&env, &mut ctx, &big_unary, &mut nat_budget), Ok(nat()));
    assert_eq!(
        is_def_eq(&env, &mut ctx, &big_lit, &big_unary, &nat(), &mut nat_budget),
        Ok(true)
    );

    // 3. Structural hash-consing deduplicates identical independently allocated subterms.
    let a = Decl { name: "a".into(), ty: nat(), body: Some(num(5)) };
    let b = Decl { name: "b".into(), ty: nat(), body: Some(num(5)) };
    let wire = encode(&[a, b]);
    // Only one `nat`, one `zero`, and five `succ` lines = 7 `n ` lines total!
    let node_lines = wire.lines().filter(|l| l.starts_with("n ")).count();
    assert_eq!(node_lines, 7, "expected structural dedup to 7 nodes:\n{wire}");

    // 4. Cone pruning drops unreachable declarations and remaps Const indices cleanly.
    let decls = vec![
        Decl { name: "unused".into(), ty: nat(), body: Some(num(1)) },
        Decl { name: "base".into(), ty: nat(), body: Some(num(2)) },
        Decl { name: "also_unused".into(), ty: nat(), body: Some(konst(0)) },
        Decl { name: "target".into(), ty: nat(), body: Some(succ(konst(1))) },
    ];
    let pruned = prune(&decls, &[3]);
    assert_eq!(pruned.len(), 2);
    assert_eq!(pruned[0].name, "base");
    assert_eq!(pruned[1].name, "target");
    let report = check_env(&pruned, CheckConfig::default());
    assert_eq!(report.statuses, vec![DeclStatus::Verified; 2]);
}

#[test]
fn sigma_eta_chases_newer_defined_head() {
    // decl 0: p : Σ(_ : Nat). Nat := ⟨1, 2⟩
    let sig = sigma(nat(), nat());
    let p_body = pair(nat(), nat(), num(1), num(2));
    // decl 1: wrap : Σ(_ : Nat). Nat := @0
    // decl 2: eq : Id(Σ(_ : Nat). Nat, @1, @0) := refl @0
    let decls = vec![
        Decl { name: "p".into(), ty: sig.clone(), body: Some(p_body) },
        Decl { name: "wrap".into(), ty: sig.clone(), body: Some(konst(0)) },
        Decl {
            name: "eq".into(),
            ty: rc(Node::Id(sig.clone(), konst(1), konst(0))),
            body: Some(rc(Node::Refl(sig, konst(0)))),
        },
    ];
    let report = check_env(&decls, CheckConfig::default());
    assert_eq!(report.statuses, vec![DeclStatus::Verified; 3]);
}

#[test]
fn metered_subst_prevents_dag_blowup_and_wf_guards_u64_max() {
    // 1a. A 40-deep shared diamond DAG (2^40 tree nodes, 41 DAG nodes) under a
    //     β-redex reduces cleanly in O(DAG size) steps via DAG-memoized `subst_b`.
    let mut dag = var(0);
    for _ in 0..40 {
        dag = pair(nat(), nat(), dag.clone(), dag);
    }
    let body = app(lam(nat(), dag), zero());
    let mut b = Budget::new(500);
    let res = whnf(&Env::new(), &body, true, &mut b).expect("DAG-memoized subst handles diamond");
    assert_eq!(res.loose_bvars(), 0);
    assert!(b.subst_fuel > 500 * 64 - 200, "diamond DAG should stay O(40) subst steps");

    // 1b. A 200-deep distinct open chain still meters every open node against
    //     `Budget::subst_fuel` and returns `OutOfFuel` on tiny fuel.
    let mut chain = var(0);
    for _ in 0..200 {
        chain = rc(Node::Succ(chain));
    }
    let big_body = app(lam(nat(), chain), zero());
    let mut b_tiny = Budget::new(1);
    b_tiny.fuel = 100;
    assert_eq!(whnf(&Env::new(), &big_body, true, &mut b_tiny), Err(Error::OutOfFuel));

    // 2. `Wf(u64::MAX, ...)` is rejected with `LevelOverflow` so `mk_vec` never
    //    forms an `ElimNat` motive at universe-top `Sort(u64::MAX)`.
    let wf_max = rc(Node::Wf(u64::MAX, rc(Node::Unit(u64::MAX)), zero()));
    let report = check_env(
        &[Decl {
            name: "wf_max".into(),
            ty: rc(Node::Sort(u64::MAX)),
            body: Some(wf_max),
        }],
        CheckConfig::default(),
    );
    // Checking `d.ty = Sort(u64::MAX)` fails first with `LevelOverflow`; also
    // verify `infer` directly on `Wf(u64::MAX, ...)` returns `LevelOverflow`.
    assert_eq!(report.statuses[0], DeclStatus::Rejected(Error::LevelOverflow));
    let mut b2 = Budget::new(1000);
    let mut ctx = Ctx::new();
    assert_eq!(
        infer(&Env::new(), &mut ctx, &rc(Node::Wf(u64::MAX, rc(Node::Unit(u64::MAX)), zero())), &mut b2),
        Err(Error::LevelOverflow)
    );
    // 3. `Refl(Sort(u64::MAX), Sort(u64::MAX - 1))` must still reject with
    //    `LevelOverflow` even though `infer(Sort(u64::MAX - 1)) == Sort(u64::MAX)`.
    assert_eq!(
        infer(
            &Env::new(),
            &mut ctx,
            &rc(Node::Refl(rc(Node::Sort(u64::MAX)), rc(Node::Sort(u64::MAX - 1)))),
            &mut b2,
        ),
        Err(Error::LevelOverflow)
    );
}

#[test]
fn encode_bin_header_arena_and_decls_match_k0_5_layout() {
    let decls = vec![
        Decl { name: "id_nat".into(), ty: pi(nat(), nat()), body: Some(lam(nat(), var(0))) },
        Decl { name: "zero_ax".into(), ty: nat(), body: None },
        Decl { name: "dup_zero".into(), ty: nat(), body: Some(zero()) },
    ];
    let text = encode(&decls);
    let text_nodes = text.lines().filter(|l| l.starts_with("n ")).count() as u64;

    let bin = encode_bin(&decls, 1_234_567, true);
    let u64_at = |off: usize| u64::from_le_bytes(bin[off..off + 8].try_into().unwrap());
    let n_nodes = u64_at(0);
    let max_depth = u64_at(8);
    let n_decls = u64_at(16);
    let fuel = u64_at(24);
    let mode = u64_at(32);

    assert_eq!(n_nodes, text_nodes);
    assert_eq!(max_depth, MAX_WIRE_DEPTH as u64);
    assert_eq!(n_decls, decls.len() as u64);
    assert_eq!(fuel, 1_234_567);
    assert_eq!(mode, 3);
    assert_eq!(bin.len(), 40 + 64 * n_nodes as usize + 24 * n_decls as usize);

    let decls_off = 40 + 64 * n_nodes as usize;
    // decl 0 (defined): ty < n_nodes, body < n_nodes, reserved == 0
    assert!(u64_at(decls_off) < n_nodes);
    assert!(u64_at(decls_off + 8) < n_nodes);
    assert_eq!(u64_at(decls_off + 16), 0);
    // decl 1 (axiom): ty < n_nodes, body == u64::MAX
    assert!(u64_at(decls_off + 24) < n_nodes);
    assert_eq!(u64_at(decls_off + 32), u64::MAX);
    // decl 2 (defined): shares the exact same `Nat` ty_id as decl 1 via hash-consing
    assert_eq!(u64_at(decls_off + 48), u64_at(decls_off + 24));
    assert!(u64_at(decls_off + 56) < n_nodes);

    // mode == 0 when allow_axioms is false
    let strict_bin = encode_bin(&decls, 42, false);
    assert_eq!(u64::from_le_bytes(strict_bin[32..40].try_into().unwrap()), 0);
}

#[test]
fn max_level_3_accepts_le2_and_rejects_above() {
    let cfg = CheckConfig {
        max_level: Some(3),
        ..CheckConfig::default()
    };

    // Accepted under `--max-level 3`:
    //   - `sort 1 : sort 2` (levels `< 3` on `sort`),
    //   - `triv 3 : unit 3` (levels `≤ 3` on `unit`/`triv`),
    //   - `wf 2 (unit 2) 0 : sort 2` (level `< 3` on `wf`),
    //   - `sort 2 : sort 3` would put `sort 3` in `d.ty`, which is NOT allowed by
    //     `declLevelsWithin 3` (since `d.ty` must itself be typed in `sort 3`, i.e., `l < 3`).
    let ok_decls = vec![
        Decl {
            name: "s1".into(),
            ty: rc(Node::Sort(2)),
            body: Some(rc(Node::Sort(1))),
        },
        Decl {
            name: "u3".into(),
            ty: rc(Node::Unit(3)),
            body: Some(rc(Node::Triv(3))),
        },
        Decl {
            name: "wf2".into(),
            ty: rc(Node::Sort(2)),
            body: Some(rc(Node::Wf(2, rc(Node::Unit(2)), zero()))),
        },
    ];
    let ok_report = check_env(&ok_decls, cfg);
    assert_eq!(
        ok_report.statuses,
        vec![DeclStatus::Verified, DeclStatus::Verified, DeclStatus::Verified]
    );

    // Rejected with `Error::LevelOverflow` under `--max-level 3`:
    //   - `sort 3` in `d.ty` (`sort 2 : sort 3`),
    //   - `unit 4` (`triv 4 : unit 4`),
    //   - `wf 3 (unit 3) 0 : sort 3`.
    let bad_decls = vec![
        Decl {
            name: "bad_sort3".into(),
            ty: rc(Node::Sort(3)),
            body: Some(rc(Node::Sort(2))),
        },
        Decl {
            name: "bad_unit4".into(),
            ty: rc(Node::Unit(4)),
            body: Some(rc(Node::Triv(4))),
        },
        Decl {
            name: "bad_wf3".into(),
            ty: rc(Node::Sort(3)),
            body: Some(rc(Node::Wf(3, rc(Node::Unit(3)), zero()))),
        },
    ];
    let bad_report = check_env(&bad_decls, cfg);
    assert_eq!(
        bad_report.statuses,
        vec![
            DeclStatus::Rejected(Error::LevelOverflow),
            DeclStatus::Rejected(Error::LevelOverflow),
            DeclStatus::Rejected(Error::LevelOverflow),
        ]
    );
}

#[test]
fn parallel_wire_matches_serial_on_verified_rejected_and_poisoned() {
    use heather_core_kernel::check::{check_env_with_subst_limit, check_wire_parallel};
    use heather_core_kernel::reduce::MAX_SUBST_FUEL;
    use heather_core_kernel::wire::{decode_wire, encode};
    let cnst = |i: u32| rc(Node::Const(i));

    // Case 1: All verified chain of declarations.
    let ok_decls = vec![
        Decl {
            name: "z".into(),
            ty: nat(),
            body: Some(zero()),
        },
        Decl {
            name: "one".into(),
            ty: nat(),
            body: Some(succ(cnst(0))),
        },
        Decl {
            name: "two".into(),
            ty: nat(),
            body: Some(succ(cnst(1))),
        },
        Decl {
            name: "id_nat".into(),
            ty: pi(nat(), nat()),
            body: Some(lam(nat(), var(0))),
        },
        Decl {
            name: "two_again".into(),
            ty: nat(),
            body: Some(app(cnst(3), cnst(2))),
        },
        Decl {
            name: "two_eq".into(),
            ty: rc(Node::Id(nat(), cnst(4), cnst(2))),
            body: Some(rc(Node::Refl(nat(), cnst(2)))),
        },
    ];
    let wire_ok = encode(&ok_decls);
    let prog_ok = decode_wire(&wire_ok).expect("decode ok wire");
    let cfg = CheckConfig {
        fuel_per_decl: 10_000,
        allow_axioms: false,
        max_level: Some(3),
    };
    let serial_ok = check_env_with_subst_limit(&ok_decls, cfg, MAX_SUBST_FUEL);
    let par1_ok = check_wire_parallel(&prog_ok, cfg, MAX_SUBST_FUEL, 1, false);
    let par4_ok = check_wire_parallel(&prog_ok, cfg, MAX_SUBST_FUEL, 4, false);
    assert_eq!(par1_ok.statuses, serial_ok.statuses);
    assert_eq!(par4_ok.statuses, serial_ok.statuses);
    assert_eq!(par4_ok.fuel_used, serial_ok.fuel_used);
    assert_eq!(par4_ok.subst_used, serial_ok.subst_used);
    assert_eq!(par4_ok.verified_count(), ok_decls.len());
    assert!(prog_ok.format_decl_type(5, 8, 200).contains("two_again"));

    // Case 2: Middle declaration rejected, later declaration poisoned (`SkippedDependsOn`),
    // plus an independent later declaration that still verifies.
    let mixed_decls = vec![
        Decl {
            name: "a_ok".into(),
            ty: nat(),
            body: Some(zero()),
        },
        Decl {
            name: "b_bad".into(),
            ty: nat(),
            body: Some(rc(Node::Triv(0))), // ill-typed!
        },
        Decl {
            name: "c_dep".into(),
            ty: nat(),
            body: Some(succ(cnst(1))), // depends on b_bad -> SkippedDependsOn([1])
        },
        Decl {
            name: "d_indep".into(),
            ty: nat(),
            body: Some(succ(cnst(0))), // independent of b_bad -> Verified
        },
        Decl {
            name: "e_trans".into(),
            ty: nat(),
            body: Some(succ(cnst(2))), // depends on c_dep -> SkippedDependsOn([2])
        },
    ];
    let wire_mixed = encode(&mixed_decls);
    let prog_mixed = decode_wire(&wire_mixed).expect("decode mixed wire");
    let serial_mixed = check_env_with_subst_limit(&mixed_decls, cfg, MAX_SUBST_FUEL);
    let par4_mixed = check_wire_parallel(&prog_mixed, cfg, MAX_SUBST_FUEL, 4, false);
    assert_eq!(par4_mixed.statuses, serial_mixed.statuses);
    assert_eq!(par4_mixed.fuel_used, serial_mixed.fuel_used);
    assert_eq!(par4_mixed.subst_used, serial_mixed.subst_used);
    assert!(matches!(par4_mixed.statuses[0], DeclStatus::Verified));
    assert!(matches!(par4_mixed.statuses[1], DeclStatus::Rejected(_)));
    assert_eq!(par4_mixed.statuses[2], DeclStatus::SkippedDependsOn(vec![1]));
    assert!(matches!(par4_mixed.statuses[3], DeclStatus::Verified));
    assert_eq!(par4_mixed.statuses[4], DeclStatus::SkippedDependsOn(vec![2]));
    assert!(par4_mixed.env.get(0).is_some());
    assert!(par4_mixed.env.get(1).is_none());
    assert!(par4_mixed.env.get(2).is_none());
    assert!(par4_mixed.env.get(3).is_some());
    assert!(par4_mixed.env.get(4).is_none());
}
