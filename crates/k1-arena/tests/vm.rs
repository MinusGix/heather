#![forbid(unsafe_code)]
//! Parity, soundness, and regression tests for the `k1-arena` bytecode VM.
mod build;
use build::*;
use k1::{CtorDecl, Decl, Env, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr as L, Node::*};
use k1_arena::Arena;

fn elim_nat(m: Expr, b: Expr, s: Expr, n: Expr) -> Expr { ElimNat(m, b, s, n).expr() }
fn add_expr(a: Expr, b: Expr) -> Expr { elim_nat(lam(nat(), nat()), b, lam(nat(), lam(nat(), succ(v(0)))), a) }
fn id_eq(ty: Expr, a: Expr, b: Expr) -> Expr { Id(ty, a, b).expr() }
fn refl(ty: Expr, a: Expr) -> Expr { Refl(ty, a).expr() }

/// Run declarations on both `k1::Env` and `k1_arena::Arena` (with `doubts` enabled)
/// and assert that `Arena::doubts` exercised the VM (`vm_checks > 0`) with zero disagreements.
#[track_caller]
fn check_parity_with_doubts(decls: &[Decl], expect_vm: bool) -> Arena {
    let mut small = Env::default();
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    for (i, d) in decls.iter().enumerate() {
        assert_eq!(small.add(d, GAS).err(), None, "small kernel rejected decl {i}");
        assert_eq!(insert(&mut db, d, GAS).err(), None, "arena kernel rejected decl {i}");
    }
    if expect_vm {
        let d = db.doubts.as_ref().unwrap();
        assert!(d.vm_checks > 0, "expected VM to run and be rechecked under doubts, got vm_checks=0");
    }
    db
}

/// Standard `add`, `mul`, `pow`, `sub` (paired countdown), `NatBig`, and `CallDef` fast path.
#[test]
fn vm_nat_arithmetic_and_paired_countdown_parity() {
    let add_def = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    let mul_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), con(0).apps([v(2), v(0)]))), v(1)))),
    );
    let pow_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), con(1).apps([v(3), v(0)]))), v(0)))),
    );
    // Subtraction via paired countdown (`PairedStep`):
    let sub_step = lam(nat(), lam(pi(nat(), nat()), lam(nat(), elim_nat(
        lam(nat(), nat()),
        succ(v(2)),
        lam(nat(), lam(nat(), v(3).app(v(1)))),
        v(0),
    ))));
    let sub_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), pi(nat(), nat())), lam(nat(), lit(0)), sub_step, v(1)).app(v(0)))),
    );
    // Repeated `add_step` (non-FastOp wrapper multiplying by 7 plus 3).
    let mul7_def = def(
        pi(nat(), nat()),
        lam(nat(), elim_nat(lam(nat(), nat()), lit(3), lam(nat(), lam(nat(), con(0).apps([lit(7), v(0)]))), v(0))),
    );
    // Small-kernel-friendly closed check: (mul7 20) + (pow 3 5) - (mul 11 7) = 143 + 243 - 77 = 309.
    let lhs = con(3).apps([
        con(0).apps([con(4).app(lit(20)), con(2).apps([lit(3), lit(5)])]),
        con(1).apps([lit(11), lit(7)]),
    ]);
    let eq_thm = theorem(id_eq(nat(), lhs, lit(309)), refl(nat(), lit(309)));
    let mut db = check_parity_with_doubts(&[add_def, mul_def, pow_def, sub_def, mul7_def, eq_thm], true);
    assert!(db.shortcut(1), "mul should be recognized");
    assert!(db.shortcut(2), "pow should be recognized");

    // Larger fast-kernel closed check (still verified against NbE via `doubts`):
    // (mul7 100) + (pow 3 12) - (mul 17 23) = 703 + 531441 - 391 = 531753.
    let big_fast = con(3).apps([
        con(0).apps([con(4).app(lit(100)), con(2).apps([lit(3), lit(12)])]),
        con(1).apps([lit(17), lit(23)]),
    ]);
    assert_eq!(same(&mut db, &big_fast, &lit(531753)), Ok(true));

    // Large Nat (> 2^64, `TAG_NAT_BIG`): 2^70 + 2^70 - 2^70 = 2^70.
    let big_lhs = con(3).apps([
        con(0).apps([con(2).apps([lit(2), lit(70)]), con(2).apps([lit(2), lit(70)])]),
        con(2).apps([lit(2), lit(70)]),
    ]);
    let big_rhs = con(2).apps([lit(2), lit(70)]);
    assert_eq!(same(&mut db, &big_lhs, &big_rhs), Ok(true));
    assert_eq!(same(&mut db, &big_lhs, &con(2).apps([lit(2), lit(69)])), Ok(false));

    // Two single-limb inputs can produce a carry or a full second limb.
    let square = con(1).apps([lit(u64::MAX), lit(u64::MAX)]);
    assert_eq!(same(&mut db, &square, &NatBig(vec![1, u64::MAX - 1]).expr()), Ok(true));
    assert_eq!(same(&mut db, &square, &lit(1)), Ok(false));
    let sum = con(0).apps([lit(u64::MAX), lit(1)]);
    assert_eq!(same(&mut db, &sum, &NatBig(vec![0, 1]).expr()), Ok(true));
    assert_eq!(same(&mut db, &sum, &lit(0)), Ok(false));
}

/// Regression for `fire_paired_second` when `n2 == 0 && m2 == 0 && rest_y.is_none()`
/// leaves an unforced residual thunk `rest_x` (must force `rest_x`, never leave it unforced!).
#[test]
fn vm_paired_step_forces_residual_thunk() {
    let sub_step = lam(nat(), lam(pi(nat(), nat()), lam(nat(), elim_nat(
        lam(nat(), nat()),
        succ(v(2)),
        lam(nat(), lam(nat(), v(3).app(v(1)))),
        v(0),
    ))));
    let sub_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), pi(nat(), nat())), lam(nat(), lit(0)), sub_step, v(1)).app(v(0)))),
    );
    let id_nat = def(
        pi(nat(), nat()),
        lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), succ(v(1)))), v(0))),
    );
    let expr = con(0).apps([succ(con(1).app(lit(5))), lit(1)]);
    let ok_thm = theorem(id_eq(nat(), expr.clone(), lit(5)), refl(nat(), lit(5)));
    let mut db = check_parity_with_doubts(&[sub_def, id_nat, ok_thm], true);
    assert_eq!(same(&mut db, &expr, &lit(5)), Ok(true));
    assert_eq!(same(&mut db, &expr, &lit(4)), Ok(false));
    let expr0 = con(0).apps([succ(con(1).app(lit(0))), lit(1)]);
    assert_eq!(same(&mut db, &expr0, &lit(0)), Ok(true));
}

/// `BranchRec` (non-recursive inductive), stuck `BranchRec` with extra args,
/// universe-polymorphic nullary constructors, and `StructProj` with extra args.
#[test]
fn vm_branch_rec_struct_proj_and_poly_ctors() {
    // 0..=3: `PairBox` eta struct with 2 Nat fields: type=0, ctor=1, proj0=2, proj1=3.
    let pair_box = block(true, vec![], vec![(vec![FieldDecl::Plain(nat()), FieldDecl::Plain(nat())], vec![])]);
    // 4..=8: `Choice` non-recursive inductive: c0 (0 fields), c1 (2 Nat fields), c2 (1 Nat->Nat field).
    // type=4, c0=5, c1=6, c2=7, rec=8.
    let choice = block(
        false,
        vec![],
        vec![
            (vec![], vec![]),
            (vec![FieldDecl::Plain(nat()), FieldDecl::Plain(nat())], vec![]),
            (vec![FieldDecl::Plain(pi(nat(), nat()))], vec![]),
        ],
    );
    // 9: `eval_choice : Choice -> Nat -> Nat` returning a function so `BranchRec` has extra args.
    let eval_choice = def(
        pi(con(4), pi(nat(), nat())),
        lam(
            con(4),
            lam(
                nat(),
                Const(8, vec![L::zero()]).expr().apps([
                    lam(con(4), pi(nat(), nat())),
                    lam(nat(), v(0)),
                    lam(nat(), lam(nat(), lam(nat(), add_expr(v(2), add_expr(v(1), v(0)))))),
                    lam(pi(nat(), nat()), lam(nat(), v(1).app(succ(v(0))))),
                    v(1),
                    v(0),
                ]),
            ),
        ),
    );
    // 10: `proj_sum : PairBox -> Nat` exercising `StructProj` (and verifying distinct fields 0 vs 1).
    let proj_sum = def(
        pi(con(0), nat()),
        lam(con(0), add_expr(con(2).app(v(0)), add_expr(con(3).app(v(0)), con(3).app(v(0))))),
    );
    // 11..=14: universe-polymorphic `Opt.{u} (A : Sort u)` with `none` (nullary poly ctor) and `some (x : A)`.
    // type=11, none=12, some=13, rec=14.
    let opt = Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 1,
        params: vec![Sort(L::param(0)).expr()],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::param(0),
            ctors: vec![
                CtorDecl { fields: vec![], result_indices: vec![] },
                CtorDecl { fields: vec![FieldDecl::Plain(v(0))], result_indices: vec![] },
            ],
        }],
    });
    // 15: `unwrap_or.{u} : (A : Sort u) -> A -> Opt.{u} A -> A`
    let unwrap_or = Decl::Def {
        univ_params: 1,
        ty: pi(Sort(L::param(0)).expr(), pi(v(0), pi(Const(11, vec![L::param(0)]).expr().app(v(1)), v(2)))),
        body: lam(
            Sort(L::param(0)).expr(),
            lam(
                v(0),
                lam(
                    Const(11, vec![L::param(0)]).expr().app(v(1)),
                    Const(14, vec![L::param(0), L::param(0)]).expr().apps([
                        v(2),
                        lam(Const(11, vec![L::param(0)]).expr().app(v(2)), v(3)),
                        v(1),
                        lam(v(2), v(0)),
                        v(0),
                    ]),
                ),
            ),
        ),
        reducible: true,
    };
    // 16: opaque `secret_choice : Choice` (tests stuck `BranchRec` with extra arg).
    let secret_choice = theorem(con(4), con(5));
    // 17..=19: `BoxFn` eta struct holding `(Nat -> Nat)` (type=17, ctor=18, proj0=19).
    let box_fn = block(true, vec![], vec![(vec![FieldDecl::Plain(pi(nat(), nat()))], vec![])]);
    // 20: opaque `secret_box : BoxFn`
    let secret_box = theorem(con(17), con(18).app(lam(nat(), v(0))));

    let t_c0 = theorem(id_eq(nat(), con(9).apps([con(5), lit(10)]), lit(10)), refl(nat(), lit(10)));
    let t_c1 = theorem(id_eq(nat(), con(9).apps([con(6).apps([lit(3), lit(4)]), lit(10)]), lit(17)), refl(nat(), lit(17)));
    let t_c2 = theorem(
        id_eq(nat(), con(9).apps([con(7).app(lam(nat(), add_expr(v(0), lit(20)))), lit(10)]), lit(31)),
        refl(nat(), lit(31)),
    );
    let t_proj = theorem(id_eq(nat(), con(10).app(con(1).apps([lit(2), lit(5)])), lit(12)), refl(nat(), lit(12)));
    let t_none = theorem(
        id_eq(nat(), Const(15, vec![L::zero()]).expr().apps([nat(), lit(42), Const(12, vec![L::zero()]).expr().app(nat())]), lit(42)),
        refl(nat(), lit(42)),
    );
    let t_some = theorem(
        id_eq(nat(), Const(15, vec![L::zero()]).expr().apps([nat(), lit(42), Const(13, vec![L::zero()]).expr().apps([nat(), lit(99)])]), lit(99)),
        refl(nat(), lit(99)),
    );
    let stuck_rec_10 = con(9).apps([con(16), lit(10)]);
    let stuck_rec_11 = con(9).apps([con(16), lit(11)]);
    let t_stuck_rec = theorem(id_eq(nat(), stuck_rec_10.clone(), stuck_rec_10.clone()), refl(nat(), stuck_rec_10.clone()));
    let stuck_proj_7 = con(19).apps([con(20), lit(7)]);
    let stuck_proj_8 = con(19).apps([con(20), lit(8)]);
    let t_stuck_proj = theorem(id_eq(nat(), stuck_proj_7.clone(), stuck_proj_7.clone()), refl(nat(), stuck_proj_7.clone()));

    let mut db = check_parity_with_doubts(
        &[
            pair_box, choice, eval_choice, proj_sum, opt, unwrap_or, secret_choice, box_fn, secret_box,
            t_c0, t_c1, t_c2, t_proj, t_none, t_some, t_stuck_rec, t_stuck_proj,
        ],
        true,
    );
    // Negative checks catching mutant field/arm confusion and universe erasure.
    assert_eq!(same(&mut db, &con(10).app(con(1).apps([lit(2), lit(5)])), &lit(6)), Ok(false));
    assert_eq!(same(&mut db, &con(9).apps([con(6).apps([lit(3), lit(4)]), lit(10)]), &lit(10)), Ok(false));
    assert_eq!(same(&mut db, &stuck_rec_10, &stuck_rec_11), Ok(false));
    assert_eq!(same(&mut db, &stuck_proj_7, &stuck_proj_8), Ok(false));
    // Universe-polymorphic `CallDef` fast-path check: `poly_sort.{u} (_ : Nat) := Sort(u)`,
    // `call_poly.{u} (n : Nat) := poly_sort.{u} n`. Warm `u=0` first so `def_to_unit` is populated,
    // then verify `call_poly.{1} 0 = Sort(1)` (would fail if `CallDef` dropped `ls`!).
    let poly_sort = Decl::Def {
        univ_params: 1,
        ty: pi(nat(), Sort(L::param(0).succ().unwrap()).expr()),
        body: lam(nat(), Sort(L::param(0)).expr()),
        reducible: true,
    };
    let ps = insert(&mut db, &poly_sort, GAS).unwrap().start;
    let call_poly = Decl::Def {
        univ_params: 1,
        ty: pi(nat(), Sort(L::param(0).succ().unwrap()).expr()),
        body: lam(nat(), Const(ps, vec![L::param(0)]).expr().app(v(0))),
        reducible: true,
    };
    let cp = insert(&mut db, &call_poly, GAS).unwrap().start;
    assert_eq!(same(&mut db, &Const(cp, vec![L::zero()]).expr().app(lit(0)), &Sort(L::zero()).expr()), Ok(true));
    assert_eq!(same(&mut db, &Const(cp, vec![L::constant(1)]).expr().app(lit(0)), &Sort(L::constant(1)).expr()), Ok(true));
    assert_eq!(same(&mut db, &Const(cp, vec![L::zero()]).expr().app(lit(0)), &Const(cp, vec![L::constant(1)]).expr().app(lit(0))), Err(k1::Error::Mismatch));
}

/// Higher-order recursive inductive (`!tele.is_empty()`, like `Acc::rec` used by Heather loops).
#[test]
fn vm_higher_order_rec_acc_style() {
    let tree = block(
        false,
        vec![],
        vec![
            (vec![FieldDecl::Plain(nat())], vec![]),
            (vec![FieldDecl::Rec { member: 0, tele: vec![nat()], indices: vec![] }], vec![]),
        ],
    );
    let sum_at = def(
        pi(con(0), nat()),
        lam(
            con(0),
            Const(3, vec![L::zero()]).expr().apps([
                lam(con(0), nat()),
                lam(nat(), v(0)),
                lam(pi(nat(), con(0)), lam(pi(nat(), nat()), add_expr(v(0).app(lit(0)), v(0).app(lit(1))))),
                v(0),
            ]),
        ),
    );
    let mk_tree = def(
        pi(nat(), con(0)),
        lam(
            nat(),
            elim_nat(
                lam(nat(), con(0)),
                con(1).app(lit(1)),
                lam(nat(), lam(con(0), con(2).app(lam(nat(), v(1))))),
                v(0),
            ),
        ),
    );
    let expr = con(4).app(con(5).app(lit(5)));
    let thm = theorem(id_eq(nat(), expr.clone(), lit(32)), refl(nat(), lit(32)));
    let mut db = check_parity_with_doubts(&[tree, sum_at, mk_tree, thm], true);
    assert_eq!(same(&mut db, &expr, &lit(31)), Ok(false));
}

/// Laziness, head-strictness, DAG sharing, and opaque terms in non-demanded vs demanded positions.
#[test]
fn vm_laziness_opaque_and_sharing() {
    let const_first = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), v(1))));
    let const_second = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), v(0))));
    // `expensive n` takes 2^n steps if forced (blows GAS at n=30).
    let expensive = def(
        pi(nat(), nat()),
        lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), add_expr(v(0), v(0)))), v(0))),
    );
    let op_nat = theorem(nat(), lit(7));
    // Discarded `expensive 1000` in lazy position MUST NOT blow fuel!
    let t1 = theorem(id_eq(nat(), con(0).apps([lit(42), con(2).app(lit(1000))]), lit(42)), refl(nat(), lit(42)));
    let t2 = theorem(id_eq(nat(), con(1).apps([con(2).app(lit(1000)), lit(99)]), lit(99)), refl(nat(), lit(99)));
    let t3 = theorem(id_eq(nat(), con(0).apps([lit(13), con(3)]), lit(13)), refl(nat(), lit(13)));
    // Small-kernel-friendly 10-step shared let chain = 2^10 = 1024.
    let make_chain = |steps: usize| {
        let mut c = v(0);
        for _ in 0..steps {
            c = lam(nat(), c).app(add_expr(v(0), v(0)));
        }
        lam(nat(), c).app(lit(1))
    };
    let t_dag10 = theorem(id_eq(nat(), make_chain(10), lit(1 << 10)), refl(nat(), lit(1 << 10)));

    let mut db = check_parity_with_doubts(&[const_first, const_second, expensive, op_nat, t1, t2, t3, t_dag10], true);
    // 20-step shared let chain = 2^20 = 1,048,576 on VM (exponential without sharing!).
    assert_eq!(same(&mut db, &make_chain(20), &lit(1 << 20)), Ok(true));
    assert_eq!(same(&mut db, &con(3), &lit(7)), Ok(false));
    assert_eq!(same(&mut db, &con(0).apps([con(3), lit(1)]), &lit(7)), Ok(false));
}

/// A partial application keeps the part of a calculation that depends
/// only on the arguments already supplied. Like the rows in `lets.hthr`,
/// these two entries must be computed once per round.
#[test]
fn a_partial_application_shares_its_table() {
    let fun = pi(nat(), nat());
    let add = def(pi(nat(), fun.clone()), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    // row(0)(i) = i, row(n + 1) = keep(row(n)).
    let step = lam(nat(), lam(fun.clone(), con(1).app(v(0))));
    let row = def(pi(nat(), fun.clone()), lam(nat(), elim_nat(lam(nat(), fun.clone()), lam(nat(), v(0)), step, v(0))));
    let at = |n, i| con(2).apps([lit(n), lit(i)]);
    let small = theorem(id_eq(nat(), at(4, 2), lit(17)), refl(nat(), lit(17)));
    // keep(f)(i) = i + (f(0) + f(1)), then the same sum with the
    // table in the first argument of a call inside a returned lambda.
    let table = con(0).apps([v(1).app(lit(0)), v(1).app(lit(1))]);
    let partial = lam(nat(), con(0).apps([v(0), table.clone()]));
    let returned = lam(fun.clone(), v(0)).app(lam(nat(), con(0).apps([table, v(0)])));
    for body in [partial, returned] {
        let keep = def(pi(fun.clone(), fun.clone()), lam(fun.clone(), body));
        let mut db = check_parity_with_doubts(&[add.clone(), keep, row.clone(), small.clone()], true);
        let checks = db.doubts.as_ref().unwrap().vm_checks;
        assert_eq!(same(&mut db, &at(24, 0), &lit((1 << 24) - 1)), Ok(true));
        assert_eq!(same(&mut db, &at(24, 1), &lit((1 << 24) - 1)), Ok(false));
        let doubts = db.doubts.unwrap();
        assert!(doubts.vm_checks > checks);
        assert_eq!(doubts.unfinished, 0);
    }
}

/// A branch can return the very call inspected by its condition. Making
/// another thunk for the arm doubles the work at every recursive step.
#[test]
fn an_arm_can_be_the_shared_call_itself() {
    let bit = block(false, vec![], vec![(vec![], vec![]), (vec![], vec![])]);
    let fun = pi(nat(), nat());
    let rest = v(1).app(v(0));
    let test = elim_nat(lam(nat(), con(0)), con(1), lam(nat(), lam(con(0), con(2))), rest.clone());
    // On zero return 7. On a successor return the value already tested.
    let choose = Const(3, vec![L::zero()]).expr().apps([lam(con(0), nat()), lit(7), rest, test]);
    let step = lam(nat(), lam(fun.clone(), lam(nat(), choose)));
    let run = def(pi(nat(), fun.clone()), lam(nat(), elim_nat(lam(nat(), fun), lam(nat(), v(0)), step, v(0))));
    let at = |n, i| con(4).apps([lit(n), lit(i)]);
    let small = theorem(id_eq(nat(), at(4, 2), lit(2)), refl(nat(), lit(2)));
    let mut db = check_parity_with_doubts(&[bit, run, small], true);
    let before = db.doubts.unwrap().vm_checks;
    assert_eq!(same(&mut db, &at(24, 5), &lit(5)), Ok(true));
    assert_eq!(same(&mut db, &at(24, 0), &lit(7)), Ok(true));
    assert_eq!(same(&mut db, &at(24, 5), &lit(7)), Ok(false));
    let doubts = db.doubts.unwrap();
    assert!(doubts.vm_checks > before);
    assert_eq!(doubts.unfinished, 0);
}

/// The residual function uses its first and third captures in different
/// positions. The gap must neither renumber them nor force its argument.
#[test]
fn partial_captures_keep_their_indices() {
    let fun = pi(nat(), nat());
    let add = def(pi(nat(), fun.clone()), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    // keep(a, _, b)(i) = (a + a) + (b + i).
    let body = con(0).apps([con(0).apps([v(3), v(3)]), con(0).apps([v(1), v(0)])]);
    let keep = def(
        pi(nat(), pi(nat(), pi(nat(), fun.clone()))),
        lam(nat(), lam(nat(), lam(nat(), lam(nat(), body)))),
    );
    let use_at = def(pi(fun.clone(), nat()), lam(fun, v(0).app(lit(3))));
    let skipped = elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), add_expr(v(0), v(0)))), lit(1000));
    let at = |a, b| con(2).app(con(1).apps([lit(a), skipped.clone(), lit(b)]));
    let check = theorem(id_eq(nat(), at(5, 7), lit(20)), refl(nat(), lit(20)));
    let mut db = check_parity_with_doubts(&[add, keep, use_at, check], true);
    let checks = db.doubts.as_ref().unwrap().vm_checks;
    assert_eq!(same(&mut db, &at(7, 5), &lit(20)), Ok(false));
    assert_eq!(same(&mut db, &at(7, 5), &lit(22)), Ok(true));
    let doubts = db.doubts.unwrap();
    assert!(doubts.vm_checks > checks);
    assert_eq!(doubts.unfinished, 0);
}

/// Machine words (`BitVec`): inline (<=48), 64-bit (`TAG_WORD64`), >64-bit (`TAG_WORD_BIG`),
/// width-0 short-circuit, `FastCall`, `WordOp::Zip` `gate_memo` across distinct gates, and `WholeWord` packing.
#[test]
fn vm_words_widths_and_gate_memo() {
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let halves = Halving::new(&mut db);
    let bit = halves.bit;
    let b0 = con(bit + 1);
    let b1 = con(bit + 2);
    let bit_rec = Const(bit + 3, vec![L::zero()]).expr();
    let digit_id = insert(&mut db, &halves.digit(halves.make(lit(0), 0)), GAS).unwrap().start;
    assert!(db.shortcut(digit_id));

    let vec_decl = block(
        false,
        vec![nat()],
        vec![
            (vec![], vec![lit(0)]),
            (
                vec![
                    FieldDecl::Plain(nat()),
                    FieldDecl::Plain(con(bit)),
                    FieldDecl::Rec { member: 0, tele: vec![], indices: vec![v(1)] },
                ],
                vec![succ(v(2))],
            ),
        ],
    );
    let vec_id = insert(&mut db, &vec_decl, GAS).unwrap().start;
    let nil = con(vec_id + 1);
    let cons = con(vec_id + 2);
    let vec_rec = Const(vec_id + 3, vec![L::zero()]).expr();
    let vec_ty = |n: Expr| con(vec_id).app(n);

    // `of_nat (n x : Nat) : Vec n`
    let half_d = con(halves.pair + 2).app(con(digit_id).app(v(0)));
    let bit_d = con(halves.pair + 3).app(con(digit_id).app(v(0)));
    let of_nat_body = lam(
        nat(),
        elim_nat(
            lam(nat(), pi(nat(), vec_ty(v(1)))),
            lam(nat(), nil.clone()),
            lam(nat(), lam(pi(nat(), vec_ty(v(1))), lam(nat(), cons.apps([v(2), bit_d, v(1).app(half_d)])))),
            v(0),
        ),
    );
    let of_nat = insert(&mut db, &def(pi(nat(), pi(nat(), vec_ty(v(1)))), of_nat_body), GAS).unwrap().start;
    assert!(db.word_shortcut(of_nat), "of_nat should get word shortcut");

    // `to_nat (n : Nat) (w : Vec n) : Nat`
    let bit_to_nat = |b: Expr| bit_rec.apps([lam(con(bit), nat()), lit(0), lit(1), b]);
    let to_nat_body = lam(
        nat(),
        lam(
            vec_ty(v(0)),
            vec_rec.apps([
                lam(nat(), lam(vec_ty(v(0)), nat())),
                lit(0),
                lam(nat(), lam(con(bit), lam(vec_ty(v(1)), lam(nat(), add_expr(bit_to_nat(v(2)), add_expr(v(0), v(0))))))),
                v(1),
                v(0),
            ]),
        ),
    );
    let to_nat = insert(&mut db, &def(pi(nat(), pi(vec_ty(v(0)), nat())), to_nat_body), GAS).unwrap().start;
    assert!(db.word_shortcut(to_nat), "to_nat should get word shortcut");

    let head = insert(
        &mut db,
        &def(
            pi(nat(), pi(vec_ty(v(0)), con(bit))),
            lam(
                nat(),
                lam(
                    vec_ty(v(0)),
                    vec_rec.apps([
                        lam(nat(), lam(vec_ty(v(0)), con(bit))),
                        b0.clone(),
                        lam(nat(), lam(con(bit), lam(vec_ty(v(1)), lam(con(bit), v(2))))),
                        v(1),
                        v(0),
                    ]),
                ),
            ),
        ),
        GAS,
    ).unwrap().start;
    let tail_ty = |m: Expr| vec_ty(elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), v(1))), m));
    let tail = insert(
        &mut db,
        &def(
            pi(nat(), pi(vec_ty(v(0)), tail_ty(v(1)))),
            lam(
                nat(),
                lam(
                    vec_ty(v(0)),
                    vec_rec.apps([
                        lam(nat(), lam(vec_ty(v(0)), tail_ty(v(1)))),
                        nil.clone(),
                        lam(nat(), lam(con(bit), lam(vec_ty(v(1)), lam(tail_ty(v(2)), v(1))))),
                        v(1),
                        v(0),
                    ]),
                ),
            ),
        ),
        GAS,
    ).unwrap().start;
    let gate_ty = pi(con(bit), pi(con(bit), con(bit)));
    let zip_body = lam(
        nat(),
        lam(
            gate_ty.clone(),
            lam(
                vec_ty(v(1)),
                vec_rec.apps([
                    lam(nat(), lam(vec_ty(v(0)), pi(vec_ty(v(1)), vec_ty(v(2))))),
                    lam(vec_ty(lit(0)), nil.clone()),
                    lam(
                        nat(),
                        lam(
                            con(bit),
                            lam(
                                vec_ty(v(1)),
                                lam(
                                    pi(vec_ty(v(2)), vec_ty(v(3))),
                                    lam(
                                        vec_ty(succ(v(3))),
                                        cons.apps([
                                            v(4),
                                            v(6).apps([v(3), con(head).apps([succ(v(4)), v(0)])]),
                                            v(1).app(con(tail).apps([succ(v(4)), v(0)])),
                                        ]),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    v(2),
                    v(0),
                ]),
            ),
        ),
    );
    let zip = insert(
        &mut db,
        &def(pi(nat(), pi(gate_ty.clone(), pi(vec_ty(v(1)), pi(vec_ty(v(2)), vec_ty(v(3)))))), zip_body),
        GAS,
    ).unwrap().start;
    assert!(db.word_shortcut(zip), "zip should get word shortcut");

    // Two distinct gates: `xor` and `and` (tests `gate_memo` hit AND zero cross-gate aliasing!).
    let bit_not = |x: Expr| bit_rec.apps([lam(con(bit), con(bit)), b1.clone(), b0.clone(), x]);
    let bit_xor = insert(
        &mut db,
        &def(
            gate_ty.clone(),
            lam(con(bit), lam(con(bit), bit_rec.apps([lam(con(bit), con(bit)), v(0), bit_not(v(0)), v(1)]))),
        ),
        GAS,
    ).unwrap().start;
    let bit_and = insert(
        &mut db,
        &def(
            gate_ty.clone(),
            lam(con(bit), lam(con(bit), bit_rec.apps([lam(con(bit), con(bit)), b0.clone(), v(0), v(1)]))),
        ),
        GAS,
    ).unwrap().start;

    // `mix n x y = to_nat n (zip n xor (zip n and (of_nat n x) (of_nat n y)) (zip n xor (of_nat n x) (of_nat n y)))`
    // Note: `(x & y) ^ (x ^ y) == x | y`. Also exercises `FastCall(Zip)` hitting `gate_memo` repeatedly!
    let mix_body = lam(
        nat(),
        lam(
            nat(),
            lam(
                nat(),
                con(to_nat).apps([
                    v(2),
                    con(zip).apps([
                        v(2),
                        con(bit_xor),
                        con(zip).apps([v(2), con(bit_and), con(of_nat).apps([v(2), v(1)]), con(of_nat).apps([v(2), v(0)])]),
                        con(zip).apps([v(2), con(bit_xor), con(of_nat).apps([v(2), v(1)]), con(of_nat).apps([v(2), v(0)])]),
                    ]),
                ]),
            ),
        ),
    );
    let mix = insert(&mut db, &def(pi(nat(), pi(nat(), pi(nat(), nat()))), mix_body), GAS).unwrap().start;

    // Strict sequencing helper (`seq_nat a b := ElimNat (λ _ => Nat) b (λ _ _ => b) a`)
    // forces `a` completely inside the same `vm_eval_root` before entering `b`.
    let seq_nat_id = insert(
        &mut db,
        &def(
            pi(nat(), pi(nat(), nat())),
            lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), v(0), lam(nat(), lam(nat(), v(2))), v(1)))),
        ),
        GAS,
    ).unwrap().start;
    let seq_nat = |a: Expr, b: Expr| con(seq_nat_id).apps([a, b]);
    let bit_to_nat = |x: Expr| bit_rec.apps([lam(con(bit), nat()), lit(0), lit(1), x]);

    // Test partial-case `gate_memo` fill directly on `VmOp::FastCall(Zip)`:
    // first `zip` only sees `(0,0)`, then `wa` and `wb` are strictly forced to `TAG_WORD`
    // in the same VM run BEFORE the second `zip` executes `VmOp::FastCall(Zip)`!
    let xor_lam = lam(con(bit), lam(con(bit), bit_rec.apps([lam(con(bit), con(bit)), v(0), bit_not(v(0)), v(1)])));
    let and_lam = lam(con(bit), lam(con(bit), bit_rec.apps([lam(con(bit), con(bit)), b0.clone(), v(0), v(1)])));
    let xor2 = insert(
        &mut db,
        &def(
            pi(vec_ty(lit(8)), pi(vec_ty(lit(8)), pi(vec_ty(lit(8)), nat()))),
            lam(
                vec_ty(lit(8)),
                lam(
                    vec_ty(lit(8)),
                    lam(
                        vec_ty(lit(8)),
                        seq_nat(
                            con(to_nat).apps([lit(8), con(zip).apps([lit(8), con(bit_xor), v(2), v(2)])]),
                            seq_nat(
                                con(to_nat).apps([lit(8), v(1)]),
                                seq_nat(
                                    con(to_nat).apps([lit(8), v(0)]),
                                    con(to_nat).apps([lit(8), con(zip).apps([lit(8), con(bit_xor), v(1), v(0)])]),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        GAS,
    ).unwrap().start;
    let w8_0 = con(of_nat).apps([lit(8), lit(0)]);
    let w8_a = con(of_nat).apps([lit(8), lit(0xa5)]);
    let w8_b = con(of_nat).apps([lit(8), lit(0x3c)]);
    assert_eq!(same(&mut db, &con(xor2).apps([w8_0.clone(), w8_a.clone(), w8_b.clone()]), &lit(0xa5 ^ 0x3c)), Ok(true));
    assert_eq!(same(&mut db, &con(xor2).apps([w8_0, w8_a.clone(), w8_b.clone()]), &lit(0)), Ok(false));

    // Inline closure gates (`TAG_CLOSURE` -> `GateKey::Closure`): force `g1` (`xor_lam`) and `g2`
    // (`and_lam`) to `Done(TAG_CLOSURE)` before `zip` runs so both hit `GateKey::Closure`,
    // proving two distinct closure gates never alias in `gate_memo`.
    let closure_mix = insert(
        &mut db,
        &def(
            pi(gate_ty.clone(), pi(gate_ty, pi(vec_ty(lit(8)), pi(vec_ty(lit(8)), nat())))),
            lam(
                pi(con(bit), pi(con(bit), con(bit))),
                lam(
                    pi(con(bit), pi(con(bit), con(bit))),
                    lam(
                        vec_ty(lit(8)),
                        lam(
                            vec_ty(lit(8)),
                            seq_nat(
                                con(to_nat).apps([lit(8), v(1)]),
                                seq_nat(
                                    con(to_nat).apps([lit(8), v(0)]),
                                    seq_nat(
                                        bit_to_nat(v(2).apps([b0.clone(), b0.clone()])),
                                        seq_nat(
                                            con(to_nat).apps([lit(8), con(zip).apps([lit(8), v(3), v(1), v(0)])]),
                                            con(to_nat).apps([lit(8), con(zip).apps([lit(8), v(2), v(1), v(0)])]),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        GAS,
    ).unwrap().start;
    assert_eq!(same(&mut db, &con(closure_mix).apps([xor_lam.clone(), and_lam.clone(), w8_a.clone(), w8_b.clone()]), &lit(0xa5 & 0x3c)), Ok(true));
    assert_eq!(same(&mut db, &con(closure_mix).apps([xor_lam, and_lam, w8_a, w8_b]), &lit(0xa5 ^ 0x3c)), Ok(false));

    for (w, a, b) in [
        (0u64, 0x1234u64, 0x5678u64),
        (1, 1, 0),
        (8, 0xa5, 0x3c),
        (48, 0xdead_beef_cafe, 0x1234_5678_9abc),
        (64, 0xf0e1_d2c3_b4a5_9687, 0x0123_4567_89ab_cdef),
    ] {
        let mask = if w == 0 { 0 } else if w == 64 { !0u64 } else { (1u64 << w) - 1 };
        let expect = (a | b) & mask;
        assert_eq!(same(&mut db, &con(mix).apps([lit(w), lit(a), lit(b)]), &lit(expect)), Ok(true), "width {w}");
        if w > 0 {
            assert_eq!(same(&mut db, &con(mix).apps([lit(w), lit(a), lit(b)]), &lit((a & b) & mask)), Ok(false), "gate alias width {w}");
        }
    }
    // Width 70 (`TAG_WORD_BIG`): `(2^68 + 5) | (2^69 + 3) = 2^69 + 2^68 + 7`.
    let big_pow = insert(
        &mut db,
        &def(
            pi(nat(), nat()),
            lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), add_expr(v(0), v(0)))), v(0))),
        ),
        GAS,
    ).unwrap().start;
    let a70 = add_expr(con(big_pow).app(lit(68)), lit(5));
    let b70 = add_expr(con(big_pow).app(lit(69)), lit(3));
    let expect70 = add_expr(con(big_pow).app(lit(69)), add_expr(con(big_pow).app(lit(68)), lit(7)));
    assert_eq!(same(&mut db, &con(mix).apps([lit(70), a70, b70]), &expect70), Ok(true));

    // Mask high bits before zipping. A missing limb of a shorter input
    // is zero even when the other operand has two more limbs.
    let checks = db.doubts.as_ref().unwrap().vm_checks;
    let x = NatBig(vec![2, 3, u64::MAX]).expr();
    for (width, expected) in [
        (65, NatBig(vec![7, 1]).expr()),
        (128, NatBig(vec![7, 3]).expr()),
        (129, NatBig(vec![7, 3, 1]).expr()),
    ] {
        let z = con(mix).apps([lit(width), x.clone(), lit(5)]);
        assert_eq!(same(&mut db, &z, &expected), Ok(true));
        assert_eq!(same(&mut db, &z, &lit(7)), Ok(false));
    }
    let z = con(mix).apps([lit(65), NatBig(vec![0, 2]).expr(), lit(0)]);
    assert_eq!(same(&mut db, &z, &lit(0)), Ok(true));
    assert!(db.doubts.as_ref().unwrap().vm_checks > checks);

    // The gate used to check that a clause is covered. A shared high
    // limb cancels, but an unmatched one must survive the same gate.
    let checks = db.doubts.as_ref().unwrap().vm_checks;
    let difference = lam(con(bit), lam(con(bit), bit_rec.apps([lam(con(bit), con(bit)), b0.clone(), bit_not(v(0)), v(1)])));
    let uncovered = |a, b| {
        let word = |x| con(of_nat).apps([lit(129), x]);
        con(to_nat).apps([lit(129), con(zip).apps([lit(129), difference.clone(), word(a), word(b)])])
    };
    let a = NatBig(vec![5, 1]).expr();
    let b = NatBig(vec![1, 3]).expr();
    assert_eq!(same(&mut db, &uncovered(a.clone(), a.clone()), &lit(0)), Ok(true));
    assert_eq!(same(&mut db, &uncovered(a.clone(), b), &lit(4)), Ok(true));
    let rem = uncovered(a, lit(1));
    assert_eq!(same(&mut db, &rem, &NatBig(vec![4, 1]).expr()), Ok(true));
    assert_eq!(same(&mut db, &rem, &lit(4)), Ok(false));
    assert!(db.doubts.as_ref().unwrap().vm_checks > checks);

    // Unpacked `cons`-chain word packing (`WholeWord`): `to_nat 2 (cons 1 1 (cons 0 1 nil)) = 3`.
    let manual_w = cons.apps([lit(1), b1.clone(), cons.apps([lit(0), b1.clone(), nil.clone()])]);
    assert_eq!(same(&mut db, &con(to_nat).apps([lit(2), manual_w]), &lit(3)), Ok(true));

    // Opening packed word (`open_vm_word`): `head 8 (of_nat 8 5) = 1` and `head 8 (of_nat 8 4) = 0`.
    assert_eq!(same(&mut db, &con(head).apps([lit(8), con(of_nat).apps([lit(8), lit(5)])]), &b1), Ok(true));
    assert_eq!(same(&mut db, &con(head).apps([lit(8), con(of_nat).apps([lit(8), lit(4)])]), &b0), Ok(true));

    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// `Arena::open`/`close` and `Arena::rollback_batch` must evict stale compiled VM code.
#[test]
fn vm_cache_eviction_on_open_close_and_rollback() {
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let f = insert(&mut db, &def(nat(), lit(10)), GAS).unwrap().start;
    assert_eq!(same(&mut db, &con(f), &lit(10)), Ok(true));
    let cp = db.checkpoint();
    let bad_ty = db.import(&nat()).unwrap();
    let bad_body = db.import(&Sort(L::zero()).expr()).unwrap();
    assert!(db.add_checked(cp, 0, k1_arena::check::Decl::Def(bad_ty, bad_body), GAS).is_err());
    let g = insert(&mut db, &def(nat(), add_expr(con(f), lit(5))), GAS).unwrap().start;
    assert_eq!(same(&mut db, &con(g), &lit(15)), Ok(true));
    assert_eq!(same(&mut db, &con(g), &lit(14)), Ok(false));

    // `Arena::leave` / `open` / `close` on a late-filled slot!
    let slot = db.len() as u32;
    db.leave(slot + 1);
    let h = insert(&mut db, &def(nat(), lit(12)), GAS).unwrap().start;
    assert_eq!(same(&mut db, &con(h), &lit(12)), Ok(true));
    db.open(slot).unwrap();
    assert_eq!(insert(&mut db, &def(nat(), lit(77)), GAS), Ok(slot..slot + 1));
    db.close().unwrap();
    assert_eq!(same(&mut db, &con(slot), &lit(77)), Ok(true));
    assert_eq!(same(&mut db, &con(h), &lit(12)), Ok(true));
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// Deep list readback (`List::replicate 1500 7`) must not overflow Rust stack or hit `Error::Depth`.
#[test]
fn vm_deep_list_readback_no_depth_error() {
    // 0: NatList, 1: nil, 2: cons (head : Nat) (tail : NatList), 3: rec
    let list_decl = block(
        false,
        vec![],
        vec![
            (vec![], vec![]),
            (
                vec![
                    FieldDecl::Plain(nat()),
                    FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] },
                ],
                vec![],
            ),
        ],
    );
    // 4: `replicate (n x : Nat) : NatList`
    let replicate = def(
        pi(nat(), pi(nat(), con(0))),
        lam(
            nat(),
            lam(
                nat(),
                elim_nat(
                    lam(nat(), con(0)),
                    con(1),
                    lam(nat(), lam(con(0), con(2).apps([v(2), v(0)]))),
                    v(1),
                ),
            ),
        ),
    );
    // 5: `length (xs : NatList) : Nat`
    let length = def(
        pi(con(0), nat()),
        lam(
            con(0),
            Const(3, vec![L::zero()]).expr().apps([
                lam(con(0), nat()),
                lit(0),
                lam(nat(), lam(con(0), lam(nat(), succ(v(0))))),
                v(0),
            ]),
        ),
    );
    let mut db = check_parity_with_doubts(&[list_decl, replicate, length], false);
    let big_list = con(4).apps([lit(1500), lit(7)]);
    assert_eq!(same(&mut db, &big_list, &con(4).apps([lit(1500), lit(7)])), Ok(true));
    assert_eq!(same(&mut db, &con(5).app(big_list), &lit(1500)), Ok(true));
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// `evaluate_with` must quote a VM-forced 4096-element list (such as a Linux
/// path page carried alongside a result in a pair) without hitting `Error::Depth`.
#[test]
fn evaluate_with_deep_list_in_pair_no_depth_error() {
    // 0: NatList, 1: nil, 2: cons, 3: rec
    let list_decl = block(
        false,
        vec![],
        vec![
            (vec![], vec![]),
            (
                vec![
                    FieldDecl::Plain(nat()),
                    FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] },
                ],
                vec![],
            ),
        ],
    );
    let replicate = def(
        pi(nat(), pi(nat(), con(0))),
        lam(
            nat(),
            lam(
                nat(),
                elim_nat(
                    lam(nat(), con(0)),
                    con(1),
                    lam(nat(), lam(con(0), con(2).apps([v(2), v(0)]))),
                    v(1),
                ),
            ),
        ),
    );
    let length = def(
        pi(con(0), nat()),
        lam(
            con(0),
            Const(3, vec![L::zero()]).expr().apps([
                lam(con(0), nat()),
                lit(0),
                lam(nat(), lam(con(0), lam(nat(), succ(v(0))))),
                v(0),
            ]),
        ),
    );
    let mut db = check_parity_with_doubts(&[list_decl, replicate, length], false);
    let sigma = Sigma(nat(), con(0)).expr();
    let page = con(4).apps([lit(4096), lit(0)]);
    let expr = lam(
        con(0),
        elim_nat(
            lam(nat(), sigma.clone()),
            Pair(sigma.clone(), lit(0), v(0)).expr(),
            lam(nat(), lam(sigma.clone(), Pair(sigma.clone(), succ(v(1)), v(2)).expr())),
            con(5).app(v(0)),
        ),
    )
    .app(page);
    let mut fuel = k1::Fuel::new(10 * GAS);
    let head = db
        .evaluate_with(
            0,
            &mut fuel,
            &mut (),
            |(), db| Ok((vec![], db.import(&expr)?)),
            |(), db, e| db.export(e),
        )
        .expect("evaluate_with should quote a 4096-element list without Error::Depth");
    let Pair(_, fst, _) = &*head else { panic!("expected pair, got {head:?}") };
    assert_eq!(same(&mut db, fst, &lit(4096)), Ok(true));
}

/// The two recursive arguments are separated by an ordinary field. Their
/// hypotheses share a prefix but must still read different children. Both
/// hypotheses escape unevaluated in the constructor returned by mirror.
#[test]
fn recursive_fields_share_only_the_recursor_prefix() {
    let child = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] };
    let tree = block(false, vec![], vec![
        (vec![FieldDecl::Plain(nat())], vec![]),
        (vec![child.clone(), FieldDecl::Plain(nat()), child], vec![]),
    ]);
    let leaf = |n| con(1).app(lit(n));
    let fork = |a, n, b| con(2).apps([a, lit(n), b]);
    // mirror(k, leaf(n)) = leaf(k + n)
    // mirror(k, fork(l, n, r)) = fork(mirror(k, r), n, mirror(k, l))
    let branch = con(2).apps([v(0), v(3), v(1)]);
    let step = lam(con(0), lam(nat(), lam(con(0), lam(con(0), lam(con(0), branch)))));
    let mirror = def(
        pi(nat(), pi(con(0), con(0))),
        lam(nat(), lam(con(0), Const(3, vec![L::zero()]).expr().apps([
            lam(con(0), con(0)), lam(nat(), con(1).app(add_expr(v(2), v(0)))), step, v(0),
        ]))),
    );
    let input = fork(leaf(1), 9, fork(leaf(2), 8, leaf(3)));
    let answer = fork(fork(leaf(7), 8, leaf(6)), 9, leaf(5));
    let at = |n| con(4).apps([lit(n), input.clone()]);
    let check = theorem(id_eq(con(0), at(4), answer.clone()), refl(con(0), answer.clone()));
    let mut db = check_parity_with_doubts(&[tree, mirror, check], true);
    let checks = db.doubts.as_ref().unwrap().vm_checks;
    assert_eq!(same(&mut db, &at(4), &answer), Ok(true));
    assert_eq!(same(&mut db, &at(5), &answer), Ok(false));
    assert_eq!(same(&mut db, &at(4), &fork(leaf(5), 9, leaf(5))), Ok(false));
    let doubts = db.doubts.unwrap();
    assert!(doubts.vm_checks > checks);
    assert_eq!(doubts.unfinished, 0);
}

/// A plain match can discard its induction hypotheses. The minor here
/// still captures a field and a variable from outside the match, even
/// under a further lambda. A stuck match must retain the entire prefix.
#[test]
fn a_match_on_a_tree_keeps_the_right_binders() {
    let child = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] };
    let tree = block(false, vec![], vec![
        (vec![FieldDecl::Plain(nat())], vec![]),
        (vec![child.clone(), FieldDecl::Plain(nat()), child], vec![]),
    ]);
    let leaf = |n| con(1).app(lit(n));
    let branch = lam(nat(), add_expr(v(7), add_expr(v(4), v(0))));
    let arrow = pi(nat(), nat());
    let right = lam(con(0), lam(nat(), lam(con(0), lam(arrow.clone(), lam(arrow.clone(), branch)))));
    let select = def(
        pi(nat(), pi(con(0), arrow.clone())),
        lam(nat(), lam(con(0), Const(3, vec![L::zero()]).expr().apps([
            lam(con(0), arrow), lam(nat(), lam(nat(), add_expr(v(1), v(0)))), right, v(0),
        ]))),
    );
    let input = con(2).apps([leaf(5), lit(9), leaf(13)]);
    let at = |k, t| con(4).apps([lit(k), t, lit(2)]);
    let claim = theorem(id_eq(nat(), at(10, input.clone()), lit(21)), refl(nat(), lit(21)));
    let mut db = check_parity_with_doubts(&[tree, select, claim], true);
    assert_eq!(same(&mut db, &at(9, input), &lit(21)), Ok(false));
    assert_eq!(same(&mut db, &at(9, leaf(5)), &lit(7)), Ok(true));
    let stuck = |n| lam(con(0), at(n, v(0)));
    assert_eq!(same(&mut db, &stuck(3), &stuck(4)), Ok(false));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

#[test]
fn a_shared_branch_can_return_a_function() {
    // As for the coefficients of a word sum, each subtree returns a
    // function of a position. The two positions can differ.
    let child = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] };
    let tree = block(false, vec![], vec![
        (vec![FieldDecl::Plain(nat())], vec![]),
        (vec![child.clone(), child], vec![]),
    ]);
    let leaf = |n| con(1).app(lit(n));
    let both = |x, y| con(2).apps([x, y]);
    let copies = |height| (0..height).fold(leaf(1), |t, _| both(t.clone(), t));
    let fun = pi(nat(), nat());
    let fold = |at| {
        let base = lam(nat(), lam(nat(), add_expr(v(1), v(0))));
        let add = add_expr(v(2).app(v(0)), v(1).app(at));
        let step = lam(con(0), lam(con(0), lam(fun.clone(), lam(fun.clone(), lam(nat(), add)))));
        let read = Const(3, vec![L::zero()]).expr().apps([lam(con(0), fun.clone()), base, step, v(0), lit(0)]);
        def(pi(nat(), pi(con(0), nat())), lam(nat(), lam(con(0), read)))
    };
    let claim = |i, t, n| theorem(
        pi(nat(), id_eq(nat(), con(i).apps([v(0), t]), lit(n))),
        lam(nat(), refl(nat(), lit(n))),
    );
    // Each node contains its two predecessors. No node has identical
    // children, but its two branches share the smaller predecessor.
    let overlap = |height| {
        let (mut x, mut y) = (leaf(1), leaf(2));
        for _ in 1..height {
            let next = both(x, y.clone());
            (x, y) = (y, next);
        }
        y
    };
    let decls = [
        tree, fold(v(0)), fold(succ(v(0))),
        claim(4, copies(4), 16),
        claim(4, overlap(4), 8),
        claim(5, overlap(4), 15),
        claim(4, both(leaf(3), leaf(7)), 10),
        claim(5, both(leaf(3), leaf(3)), 7),
    ];
    let mut db = check_parity_with_doubts(&decls, true);
    let mut small = Env::default();
    for d in &decls[..3] { small.add(d, GAS).unwrap(); }
    for bad in [
        claim(4, overlap(4), 7),
        claim(5, overlap(4), 8),
        claim(4, both(leaf(3), leaf(7)), 6),
        claim(5, both(leaf(3), leaf(3)), 6),
    ] {
        assert_eq!(small.add(&bad, GAS).err(), Some(k1::Error::Mismatch));
        assert_eq!(insert(&mut db, &bad, GAS).err(), Some(k1::Error::Mismatch));
    }
    let before = db.steps;
    insert(&mut db, &claim(4, copies(12), 4096), GAS).unwrap();
    let spent = db.steps - before;
    assert!(spent < 3000, "shared tree took {spent} steps");
    let before = db.steps;
    insert(&mut db, &claim(4, overlap(16), 2584), GAS).unwrap();
    let spent = db.steps - before;
    assert!(spent < 5000, "overlapping branches took {spent} steps");
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

/// Under two binders the same syntax can capture different variables. A
/// constructor stores the open call lazily and returns it to NbE untouched.
#[test]
fn open_calls_keep_their_environment() {
    let wrap = block(false, vec![], vec![(vec![FieldDecl::Plain(nat())], vec![])]);
    let arrow = pi(nat(), nat());
    let apply = def(
        pi(arrow.clone(), pi(nat(), con(0))),
        lam(arrow.clone(), lam(nat(), con(1).app(v(1).app(v(0))))),
    );
    let body = |arg| {
        let open = lam(nat(), v(3).app(v(0))).app(arg);
        con(3).apps([lam(nat(), succ(v(0))), open])
    };
    let claim = |arg| {
        pi(arrow.clone(), pi(nat(), pi(nat(), id_eq(con(0), body(arg), con(1).app(succ(v(2).app(v(1))))))))
    };
    let proof = lam(arrow.clone(), lam(nat(), lam(nat(), refl(con(0), con(1).app(succ(v(2).app(v(1))))))));
    let good = theorem(claim(v(1)), proof.clone());
    let bad = theorem(claim(v(0)), proof);
    let mut db = check_parity_with_doubts(&[wrap.clone(), apply.clone(), good], true);
    let mut small = Env::default();
    small.add(&wrap, GAS).unwrap();
    small.add(&apply, GAS).unwrap();
    assert_eq!(small.add(&bad, GAS).err(), Some(k1::Error::Mismatch));
    assert_eq!(insert(&mut db, &bad, GAS).err(), Some(k1::Error::Mismatch));
    let d = db.doubts.unwrap();
    assert_eq!(d.unfinished, 0);
}

/// The uncompiled head of a long application can be local. Only one
/// argument contributes to the answer. The other arguments stay lazy.
#[test]
fn long_spine_under_binders_preserves_argument_order() {
    let n = 24;
    let ty = (0..n).fold(nat(), |t, _| pi(nat(), t));
    let body = (0..n).fold(v(3), |t, _| lam(nat(), t));
    let select = def(ty, body);
    let apply = |x: Expr| con(0).apps((0..n).map(|i| if i == n - 4 { x.clone() } else { v(0) }));
    let equality = pi(nat(), pi(nat(), id_eq(nat(), apply(v(1)), v(1))));
    let proof = lam(nat(), lam(nat(), refl(nat(), v(1))));
    let mut db = check_parity_with_doubts(&[select, theorem(equality, proof)], true);
    let wrap = |e| lam(nat(), lam(nat(), e));
    assert_eq!(same(&mut db, &wrap(apply(v(1))), &wrap(v(0))), Ok(false));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

/// A query returns a head to the elaborator. Its local arguments should
/// agree with the same call in a declaration, also when built as arena IDs.
#[test]
fn open_queries_preserve_the_selected_local() {
    use k1::Fuel;
    for n in [1, 3, 4, 7] {
        let ty = (0..n).fold(nat(), |t, _| pi(nat(), t));
        let body = (0..n).fold(v(n - 1), |t, _| lam(nat(), t));
        let select = def(ty, body);
        let mut small = Env::default();
        small.add(&select, GAS).unwrap();
        let mut db = check_parity_with_doubts(&[select], false);
        let ctx = [nat(), nat()];
        let wrap = |x| lam(nat(), lam(nat(), x));
        for local in [1, 0] {
            let call = con(0).apps((0..n).map(|i| if i == 0 { v(local) } else { lit(i as u64) }));
            let head = small.whnf_in(0, &ctx, &call, GAS).unwrap();
            assert_eq!(head, v(local));
            assert_eq!(db.evaluate(0, &ctx, &call, &mut Fuel::new(GAS)), Ok(head.clone()));
            let via_ids = db.evaluate_with(0, &mut Fuel::new(GAS), &mut (), |_, db| {
                Ok((vec![db.import(&nat())?; 2], db.import(&call)?))
            }, |_, db, h| db.export(h));
            assert_eq!(via_ids, Ok(head));
            let eq = small.def_eq(0, &wrap(call.clone()), &wrap(v(1)), GAS);
            assert_eq!(eq, Ok(local == 1));
            assert_eq!(db.agree(0, &ctx, &call, &v(1), &mut Fuel::new(GAS)), eq);
            assert_eq!(db.agree_with(0, &mut Fuel::new(GAS), &mut (), |_, db| {
                Ok((vec![db.import(&nat())?; 2], db.import(&call)?, db.import(&v(1))?))
            }), eq);
        }
        let closed = con(0).apps((0..n).map(|i| lit(8 + i as u64)));
        assert_eq!(db.evaluate(0, &ctx, &closed, &mut Fuel::new(GAS)), Ok(lit(8)));
        let d = db.doubts.unwrap();
        assert!(d.vm_checks > 0);
        assert_eq!(d.unfinished, 0);
    }
}

/// Under-applied `FastOp` (`pow 2`) must evaluate to a `Lam` in WHNF, never a stuck `App(Const(pow), 2)`.
#[test]
fn vm_underapplied_fast_op_whnf_is_lam() {
    let add_def = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    let mul_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), con(0).apps([v(2), v(0)]))), v(1)))),
    );
    let pow_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), con(1).apps([v(3), v(0)]))), v(0)))),
    );
    let mut db = check_parity_with_doubts(&[add_def, mul_def, pow_def], false);
    assert!(db.shortcut(2), "pow should be recognized as FastOp");
    let mut fuel = k1::Fuel::new(GAS);
    let whnf = db.evaluate(0, &[], &con(2).app(lit(2)), &mut fuel).unwrap();
    assert!(matches!(&*whnf, Lam(_, _)), "expected Lam WHNF for under-applied FastOp, got {whnf:?}");
    assert_eq!(same(&mut db, &whnf.app(lit(5)), &lit(32)), Ok(true));
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// Over-applied 1-arg `PairedStep` `Def` (`sub(100_000_000)(99_999_995) = 5`) must take zero unary Nat steps.
#[test]
fn vm_overapplied_paired_step_def_zero_unary() {
    let sub_step = lam(nat(), lam(pi(nat(), nat()), lam(nat(), elim_nat(
        lam(nat(), nat()),
        succ(v(2)),
        lam(nat(), lam(nat(), v(3).app(v(1)))),
        v(0),
    ))));
    // Curried arity-1 Def: `sub (a : Nat) : Nat -> Nat := elim_nat ... a`
    let sub_curried = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), elim_nat(lam(nat(), pi(nat(), nat())), lam(nat(), lit(0)), sub_step, v(0))),
    );
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let sub = insert(&mut db, &sub_curried, GAS).unwrap().start;
    assert_eq!(same(&mut db, &con(sub).apps([lit(100_000_000), lit(99_999_995)]), &lit(5)), Ok(true));
    assert_eq!(same(&mut db, &con(sub).apps([lit(100_000_000), lit(99_999_995)]), &lit(4)), Ok(false));
    assert_eq!(db.unary_nat_steps, 0, "expected PairedStep fast path with zero unary Nat steps");
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// Deferred `MakeLazyAst` (>24-node open subexpressions) both unforced (readback) and forced (on-demand compile).
#[test]
fn vm_lazy_ast_deferred_unforced_and_forced() {
    // Build a >24-node open expression referencing `v(0)`: `add(v(0), add(v(0), ...))` 10 times (= 10 * v(0)).
    let mut big_open = v(0);
    for _ in 0..9 {
        big_open = add_expr(v(0), big_open);
    }
    // 0: `pick_first (a b : Nat) := a`
    let pick_first = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), v(1))));
    // 1: `pick_second (a b : Nat) := b`
    let pick_second = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), v(0))));
    // 2: `use_unforced (x : Nat) := pick_first x <big_open>`
    let use_unforced = def(pi(nat(), nat()), lam(nat(), con(0).apps([v(0), big_open.clone()])));
    // 3: `use_forced (x : Nat) := pick_second x <big_open>`
    let use_forced = def(pi(nat(), nat()), lam(nat(), con(1).apps([v(0), big_open.clone()])));
    // 4: `box_it (x : Nat) := lam (y : Nat) => add(y, <big_open[v(0)->v(1)]>)` (captures `x`, read back unforced, then applied!)
    let mut big_open_shifted = v(1);
    for _ in 0..9 {
        big_open_shifted = add_expr(v(1), big_open_shifted);
    }
    let box_fn = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(0), big_open_shifted))));

    let t1 = theorem(id_eq(nat(), con(2).app(lit(7)), lit(7)), refl(nat(), lit(7)));
    let t2 = theorem(id_eq(nat(), con(3).app(lit(7)), lit(70)), refl(nat(), lit(70)));
    let t3 = theorem(id_eq(nat(), con(4).apps([lit(6), lit(5)]), lit(65)), refl(nat(), lit(65)));
    let mut db = check_parity_with_doubts(&[pick_first, pick_second, use_unforced, use_forced, box_fn, t1, t2, t3], true);
    // Also force `box_fn 6` alone to WHNF so the deferred lambda body is read back to NbE without forcing it, then applied.
    let mut fuel = k1::Fuel::new(GAS);
    let clo = db.evaluate(0, &[], &con(4).app(lit(6)), &mut fuel).unwrap();
    assert!(matches!(&*clo, Lam(_, _)));
    assert_eq!(same(&mut db, &clo.app(lit(3)), &lit(63)), Ok(true));
}

/// Curried over-applied `call_memo` (`arity == 1`, called with 2 args like `Native::reads`/`comes_to`)
/// and in-place `WholeWord` packing when an unpacked `cons`-chain `Word` is bound to a `Var`.
#[test]
fn vm_curried_overapplied_call_memo_and_var_word_packing() {
    // 0: arity-1 curried Def returning a lambda (`arity == 1`, called with 2 args).
    let curried_cost = def(
        pi(nat(), pi(nat(), nat())),
        lam(
            nat(),
            elim_nat(
                lam(nat(), pi(nat(), nat())),
                lam(nat(), v(0)),
                lam(nat(), lam(pi(nat(), nat()), lam(nat(), succ(v(1).app(v(0)))))),
                v(0),
            ),
        ),
    );
    // 1: calls `curried_cost 200 1` repeatedly in a loop so over-applied `call_memo` promotes and hits.
    let sum_many = def(
        pi(nat(), nat()),
        lam(
            nat(),
            elim_nat(
                lam(nat(), nat()),
                lit(0),
                lam(nat(), lam(nat(), add_expr(con(0).apps([lit(200), lit(1)]), v(0)))),
                v(0),
            ),
        ),
    );
    let t_small = theorem(id_eq(nat(), con(1).app(lit(5)), lit(1005)), refl(nat(), lit(1005)));
    let mut db = check_parity_with_doubts(&[curried_cost, sum_many, t_small], true);
    assert_eq!(same(&mut db, &con(1).app(lit(40)), &lit(8040)), Ok(true));
    assert_eq!(same(&mut db, &con(1).app(lit(40)), &lit(8039)), Ok(false));

    // Also test in-place `WholeWord` packing when an unpacked `cons`-chain word is bound to a `Var` and used twice!
    let halves = Halving::new(&mut db);
    let bit = halves.bit;
    let b0 = con(bit + 1);
    let b1 = con(bit + 2);
    let bit_rec = Const(bit + 3, vec![L::zero()]).expr();
    let vec_decl = block(
        false,
        vec![nat()],
        vec![
            (vec![], vec![lit(0)]),
            (
                vec![
                    FieldDecl::Plain(nat()),
                    FieldDecl::Plain(con(bit)),
                    FieldDecl::Rec { member: 0, tele: vec![], indices: vec![v(1)] },
                ],
                vec![succ(v(2))],
            ),
        ],
    );
    let vec_id = insert(&mut db, &vec_decl, GAS).unwrap().start;
    let nil = con(vec_id + 1);
    let cons = con(vec_id + 2);
    let vec_rec = Const(vec_id + 3, vec![L::zero()]).expr();
    let vec_ty = |n: Expr| con(vec_id).app(n);
    let bit_to_nat = |b: Expr| bit_rec.apps([lam(con(bit), nat()), lit(0), lit(1), b]);
    let to_nat = insert(
        &mut db,
        &def(
            pi(nat(), pi(vec_ty(v(0)), nat())),
            lam(
                nat(),
                lam(
                    vec_ty(v(0)),
                    vec_rec.apps([
                        lam(nat(), lam(vec_ty(v(0)), nat())),
                        lit(0),
                        lam(nat(), lam(con(bit), lam(vec_ty(v(1)), lam(nat(), add_expr(bit_to_nat(v(2)), add_expr(v(0), v(0))))))),
                        v(1),
                        v(0),
                    ]),
                ),
            ),
        ),
        GAS,
    ).unwrap().start;
    assert!(db.word_shortcut(to_nat), "to_nat should get word shortcut");
    // `double_word (w : Vec 3) := to_nat 3 w + to_nat 3 w` — forces `w` twice via `Want::Word` `Var`!
    let double_word = insert(
        &mut db,
        &def(
            pi(vec_ty(lit(3)), nat()),
            lam(vec_ty(lit(3)), add_expr(con(to_nat).apps([lit(3), v(0)]), con(to_nat).apps([lit(3), v(0)]))),
        ),
        GAS,
    ).unwrap().start;
    // Unpacked 3-bit cons chain representing binary `101` (LSB first: 1, 0, 1 -> 5).
    let unpacked_5 = cons.apps([lit(2), b1.clone(), cons.apps([lit(1), b0, cons.apps([lit(0), b1, nil])])]);
    assert_eq!(same(&mut db, &con(double_word).app(unpacked_5.clone()), &lit(10)), Ok(true));
    assert_eq!(same(&mut db, &con(double_word).app(unpacked_5), &lit(9)), Ok(false));
}

/// Scratch and rewound `ExprId`s reused across transactions must never hit stale `Arena::vm_open_code`.
#[test]
fn vm_open_code_evicts_rewound_and_scratch_nodes() {
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    // 0: `apply_fn (f : Nat -> Nat) (x : Nat) := f x`
    let apply_fn = insert(
        &mut db,
        &def(pi(pi(nat(), nat()), pi(nat(), nat())), lam(pi(nat(), nat()), lam(nat(), v(1).app(v(0))))),
        GAS,
    ).unwrap().start;
    // Take checkpoint, import an anonymous lambda `lam x => x + 1` (compiling its body into `vm_open_code`),
    // evaluate it via `def_eq`, rewind so the exact same `ExprId`s are freed, then import `lam x => x + 2`!
    let cp = db.checkpoint();
    let e1 = db.import(&con(apply_fn).apps([lam(nat(), add_expr(v(0), lit(1))), lit(10)])).unwrap();
    let target1 = db.import(&lit(11)).unwrap();
    assert_eq!(db.def_eq(0, e1, target1, GAS), Ok(true));
    db.rewind(cp).unwrap();

    let cp2 = db.checkpoint();
    let e2 = db.import(&con(apply_fn).apps([lam(nat(), add_expr(v(0), lit(2))), lit(10)])).unwrap();
    let target2 = db.import(&lit(12)).unwrap();
    assert_eq!(db.def_eq(0, e2, target2, GAS), Ok(true));
    let wrong = db.import(&lit(11)).unwrap();
    assert_eq!(db.def_eq(0, e2, wrong, GAS), Ok(false));
    db.rewind(cp2).unwrap();
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// Repeated `VmOp::CallDef` fast-path calls to a universe-polymorphic `Def` must pass `ls` intact.
#[test]
fn vm_calldef_fast_path_preserves_universe_levels() {
    let mut db = Arena::new(true);
    db.doubts = Some(Default::default());
    let u0 = L::param(0);
    let u1 = L::param(1);
    // 0: `poly_unit<u>(x : Nat) : Sort(u) := Unit(u)`
    let poly_unit = insert(
        &mut db,
        &Decl::Def {
            univ_params: 1,
            ty: pi(nat(), Sort(u0.clone()).expr()),
            body: lam(nat(), Unit(u0.clone()).expr()),
            reducible: true,
        },
        GAS,
    ).unwrap().start;
    // 1: `use_twice<u, v>(x : Nat) : Sort(v)` calls `poly_unit<v>(x)` via `VmOp::CallDef`.
    let pair_ty = Sigma(Sort(u0.clone()).expr(), Sort(u1.clone()).expr()).expr();
    let use_twice = insert(
        &mut db,
        &Decl::Def {
            univ_params: 2,
            ty: pi(nat(), Sort(u1.clone()).expr()),
            body: lam(
                nat(),
                Snd(
                    Pair(
                        pair_ty,
                        Const(poly_unit, vec![u0]).expr().app(v(0)),
                        Const(poly_unit, vec![u1]).expr().app(v(0)),
                    ).expr(),
                ).expr(),
            ),
            reducible: true,
        },
        GAS,
    ).unwrap().start;
    let l1 = L::zero().succ().unwrap();
    let both_ty = Sigma(Sort(L::zero()).expr(), Sort(l1.clone()).expr()).expr();
    let both_lhs = Pair(
        both_ty.clone(),
        Const(poly_unit, vec![L::zero()]).expr().app(lit(0)),
        Const(use_twice, vec![L::zero(), l1.clone()]).expr().app(lit(0)),
    ).expr();
    let both_rhs = Pair(both_ty.clone(), Unit(L::zero()).expr(), Unit(l1.clone()).expr()).expr();
    let both_wrong = Pair(both_ty, Unit(L::zero()).expr(), Empty(l1).expr()).expr();
    assert_eq!(same(&mut db, &both_lhs, &both_rhs), Ok(true));
    assert_eq!(same(&mut db, &both_lhs, &both_wrong), Ok(false));
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// Regression for `Op::Mul` stuck path (`mul (n + rest) m` with known `m > 0`):
/// the residual `mul rest m` thunk must keep `mul` as an unforced AST thunk,
/// never a settled `TAG_NULLARY(id)` that stops NbE from unfolding `mul` after readback.
#[test]
fn vm_stuck_mul_readback_unfolds_def() {
    // 0: add, 1: mul (Op::Mul), 2: ax : Nat (stuck neutral), 3: pred_or_zero, 4..6: Wrap(Nat)
    let add_def = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    let mul_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), con(0).apps([v(2), v(0)]))), v(1)))),
    );
    let ax = Decl::Axiom { univ_params: 0, ty: nat() };
    let wrap = block(false, vec![], vec![(vec![FieldDecl::Plain(nat())], vec![])]);
    // 3 = Wrap, 4 = Wrap::mk, 5 = Wrap::rec; 6 = wrap_pred (mirrors Int::neg_of_nat):
    // matches k { Zero => Wrap::mk(0), Succ(p) => Wrap::mk(p) } — returns Wrap::mk(base)
    // WITHOUT forcing `base`, so `base = mul rest m` is read back to NbE unforced!
    let wrap_pred = def(
        pi(nat(), con(3)),
        lam(nat(), elim_nat(lam(nat(), con(3)), con(4).app(lit(0)), lam(nat(), lam(con(3), con(4).app(v(1)))), v(0))),
    );
    let lhs = con(6).app(con(1).apps([succ(con(2)), succ(lit(0))]));
    let rhs = con(4).app(con(1).apps([con(2), succ(lit(0))]));
    let thm1 = theorem(id_eq(con(3), lhs.clone(), rhs.clone()), refl(con(3), rhs.clone()));
    // Also under a lambda binder (mirrors `Int::mul` `NegSucc(m)` arm checked under `recheck_calls`).
    let open_lhs = lam(nat(), con(6).app(con(1).apps([succ(v(0)), succ(lit(0))])));
    let open_rhs = lam(nat(), con(4).app(con(1).apps([v(0), succ(lit(0))])));
    let thm2 = theorem(id_eq(pi(nat(), con(3)), open_lhs, open_rhs.clone()), refl(pi(nat(), con(3)), open_rhs));
    // Also `mul (Succ ax) 3 = Succ (Succ (Succ (mul ax 3)))`.
    let mul3_lhs = con(1).apps([succ(con(2)), lit(3)]);
    let mul3_rhs = succ(succ(succ(con(1).apps([con(2), lit(3)]))));
    let thm3 = theorem(id_eq(nat(), mul3_lhs, mul3_rhs.clone()), refl(nat(), mul3_rhs));
    let db = check_parity_with_doubts(&[add_def, mul_def, ax, wrap, wrap_pred, thm1, thm2, thm3], true);
    assert!(db.shortcut(1), "mul should be recognized as Op::Mul");
}

/// Regression for `growth`'s `numbers of a range`: bare `TAG_PLUS` chains built
/// by `MakeSucc` must collapse in place in `gather_vm_nat` so repeated
/// `PairedStep` comparisons stay linear rather than re-walking `O(n^2)` chains,
/// while preserving `whnf(Succ(0)) == Succ(0)` parity.
#[test]
fn vm_gather_collapses_bare_plus_chain_in_place() {
    // 0: sub (PairedStep)
    let sub_step = lam(
        nat(),
        lam(
            pi(nat(), nat()),
            lam(
                nat(),
                elim_nat(lam(nat(), nat()), succ(v(2)), lam(nat(), lam(nat(), v(3).app(v(1)))), v(0)),
            ),
        ),
    );
    let sub_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), elim_nat(lam(nat(), pi(nat(), nat())), lam(nat(), lit(0)), sub_step, v(0))),
    );
    // 1: add (SuccStep)
    let add_def = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    // 2: mul (Op::Mul)
    let mul_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), con(1).apps([v(2), v(0)]))), v(1)))),
    );
    // 3: `walk (n x : Nat) : Nat := match n generalizing x { 0 => 0, S m => add (add (add (sub x 500) (sub x 500)) (mul x 3)) (walk m (Succ x)) }`
    // Evaluating `sub x 500` first collapses bare `TAG_PLUS` chain `x` in place via `PLUS_EXACT`;
    // `mul x 3` then consumes that collapsed `TAG_PLUS` through `Op::Mul` (verifying `step_fast_op`/`nat_*` unwrap `PLUS_EXACT`).
    let walk_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(
            nat(),
            elim_nat(
                lam(nat(), pi(nat(), nat())),
                lam(nat(), lit(0)),
                lam(
                    nat(),
                    lam(
                        pi(nat(), nat()),
                        lam(
                            nat(),
                            con(1).apps([
                                con(1).apps([
                                    con(1).apps([con(0).apps([v(0), lit(500)]), con(0).apps([v(0), lit(500)])]),
                                    con(2).apps([v(0), lit(3)]),
                                ]),
                                v(1).app(succ(v(0))),
                            ]),
                        ),
                    ),
                ),
                v(0),
            ),
        ),
    );
    let mut db = check_parity_with_doubts(&[sub_def, add_def, mul_def, walk_def], false);
    assert!(db.shortcut(2), "mul should be recognized as Op::Mul");
    // `whnf(Succ(0))` must still quote as `Succ(0)`.
    let mut f0 = k1::Fuel::new(GAS);
    assert_eq!(db.evaluate(0, &[], &succ(lit(0)), &mut f0).unwrap(), succ(lit(0)));
    // Linear fuel scaling between n=100 and n=200 (would be ~4x without in-place TAG_PLUS collapse)
    // and exact sum `3 * (0 + 1 + ... + (n-1))`.
    let mut f1 = k1::Fuel::new(GAS);
    let lhs1 = con(3).apps([lit(100), lit(0)]);
    assert_eq!(db.agree(0, &[], &lhs1, &lit(3 * 99 * 100 / 2), &mut f1), Ok(true));
    let spent_100 = GAS - f1.remaining();
    let mut f2 = k1::Fuel::new(GAS);
    let lhs2 = con(3).apps([lit(200), lit(0)]);
    assert_eq!(db.agree(0, &[], &lhs2, &lit(3 * 199 * 200 / 2), &mut f2), Ok(true));
    let spent_200 = GAS - f2.remaining();
    assert!(
        spent_200 * 10 <= spent_100 * 24,
        "expected linear scaling across TAG_PLUS chain, got {spent_100} -> {spent_200}",
    );
    assert!(db.doubts.as_ref().unwrap().vm_checks > 0);
}

/// A tail call can use the predecessor and the previous accumulator.
/// Changing the base, or using the recursive function again in the
/// argument, must keep the full recursor.
#[test]
fn a_tail_call_keeps_the_index_and_the_recursive_argument() {
    let state = pi(nat(), nat());
    let motive = lam(nat(), state.clone());
    let make = |base, body, n| {
        let step = lam(nat(), lam(state.clone(), lam(nat(), v(1).apps([body]))));
        let fold = elim_nat(motive.clone(), lam(nat(), base), step, lit(n));
        fold.apps([lit(1)])
    };
    let body = add_expr(v(2), add_expr(v(0), v(0)));
    let plain = make(v(0), body.clone(), 8);
    let extra = make(succ(v(0)), body, 8);
    let repeated = make(v(0), v(1).apps([succ(v(0))]), 8);
    let captured = make(v(0), add_expr(v(3), add_expr(v(2), v(0))), 64);
    let captured = lam(nat(), captured).apps([lit(3)]);
    let expected = (0..8).rev().fold(1, |a, i| 2 * a + i);
    for (call, answer) in [(plain, expected), (extra, expected + 1), (repeated, 256), (captured, 2209)] {
        let body = def(nat(), call);
        let statement = |x| theorem(id_eq(nat(), con(0), lit(x)), refl(nat(), lit(x)));
        let mut db = check_parity_with_doubts(&[body.clone(), statement(answer)], true);
        let wrong = statement(answer + 1);
        let mut small = Env::default();
        small.add(&body, GAS).unwrap();
        let refusal = small.add(&wrong, GAS).unwrap_err();
        assert_eq!(refusal, k1::Error::Mismatch);
        assert_eq!(insert(&mut db, &wrong, GAS).unwrap_err(), refusal);
        assert_eq!(db.doubts.unwrap().unfinished, 0);
    }
}

/// Parameterized `StructProj` via `ProjSite`:
/// - On a constructor hit, extracts the right field, forwards extra arguments, and
///   never forces type-parameter arguments (checked by fuel consumption on an expensive type family).
/// - On a stuck open variable under binders, reconstructs the exact `TAG_PAP` with its
///   captured type parameters via `ProjSite::stuck_chunk`, distinguishing distinct parameter choices.
#[test]
fn polymorphic_struct_proj_skips_params_on_hit_and_keeps_them_when_stuck() {
    let type0 = Sort(L::zero()).expr();
    let arrow = pi(nat(), nat());
    // 0..=3: `BoxPair (A B : Sort 0)` eta struct with fields `(fst : A, snd : B)`:
    // 0 = BoxPair, 1 = mk, 2 = fst, 3 = snd (params = 2).
    let box_pair = Decl::IndBlock(IndBlock {
        eta: true,
        univ_params: 0,
        params: vec![type0.clone(), type0.clone()],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: vec![CtorDecl {
                fields: vec![FieldDecl::Plain(v(1)), FieldDecl::Plain(v(1))],
                result_indices: vec![],
            }],
        }],
    });
    // 4: `slow_nat_ty (n : Nat) : Sort 0 := elim_nat (λ _ => Sort 0) Nat (λ _ ih => ih) n`
    // Forcing `slow_nat_ty 500` takes >500 unary steps.
    let slow_nat_ty = def(
        pi(nat(), type0.clone()),
        lam(
            nat(),
            elim_nat(lam(nat(), type0.clone()), nat(), lam(nat(), lam(type0, v(0))), v(0)),
        ),
    );
    // 5: `sample_pair : BoxPair (Nat -> Nat) (slow_nat_ty 500)`
    let b_ty_500 = con(4).app(lit(500));
    let pair_ty_500 = con(0).apps([arrow.clone(), b_ty_500.clone()]);
    let add3 = lam(nat(), add_expr(v(0), lit(3)));
    let sample_pair = def(
        pair_ty_500.clone(),
        con(1).apps([arrow.clone(), b_ty_500.clone(), add3, lit(99)]),
    );
    // 6: `project_hit (p : BoxPair (Nat -> Nat) (slow_nat_ty 500)) (x : Nat) : Nat := BoxPair.fst (Nat -> Nat) (slow_nat_ty 500) p x`
    let project_hit = def(
        pi(pair_ty_500, pi(nat(), nat())),
        lam(
            con(0).apps([arrow.clone(), b_ty_500.clone()]),
            lam(nat(), con(2).apps([arrow.clone(), b_ty_500, v(1), v(0)])),
        ),
    );
    // 7: `project_snd (x y : Nat) : Nat := BoxPair.snd Nat Nat (BoxPair.mk Nat Nat x y)`
    let project_snd = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), con(3).apps([nat(), nat(), con(1).apps([nat(), nat(), v(1), v(0)])]))),
    );
    let ok1 = theorem(
        id_eq(nat(), con(6).apps([con(5), lit(7)]), lit(10)),
        refl(nat(), lit(10)),
    );
    let ok2 = theorem(
        id_eq(nat(), con(7).apps([lit(11), lit(29)]), lit(29)),
        refl(nat(), lit(29)),
    );
    let mut db = check_parity_with_doubts(
        &[
            box_pair.clone(),
            slow_nat_ty.clone(),
            sample_pair.clone(),
            project_hit.clone(),
            project_snd.clone(),
            ok1.clone(),
            ok2.clone(),
        ],
        true,
    );

    // Reject swapped field or wrong answer in both kernels.
    let mut small = Env::default();
    for d in [&box_pair, &slow_nat_ty, &sample_pair, &project_hit, &project_snd, &ok1, &ok2] {
        small.add(d, GAS).unwrap();
    }
    let bad = theorem(
        id_eq(nat(), con(7).apps([lit(11), lit(29)]), lit(11)),
        refl(nat(), lit(11)),
    );
    assert_eq!(small.add(&bad, GAS).err(), Some(k1::Error::Mismatch));
    assert_eq!(insert(&mut db, &bad, GAS).err(), Some(k1::Error::Mismatch));

    // Constructor hit must NOT force `slow_nat_ty 500` (succeeds within 80 fuel ticks)!
    let mut fuel = k1::Fuel::new(80);
    assert_eq!(db.agree(0, &[], &con(6).apps([con(5), lit(19)]), &lit(22), &mut fuel), Ok(true));

    // Stuck `ProjSite::stuck_chunk` under binders:
    // `stuck_proj (n : Nat) (p : BoxPair (Nat -> Nat) (slow_nat_ty n)) (x : Nat) := BoxPair.fst (Nat -> Nat) (slow_nat_ty n) p x`
    let stuck_proj = def(
        pi(nat(), pi(con(0).apps([arrow.clone(), con(4).app(v(0))]), pi(nat(), nat()))),
        lam(
            nat(),
            lam(
                con(0).apps([arrow.clone(), con(4).app(v(0))]),
                lam(nat(), con(2).apps([arrow.clone(), con(4).app(v(2)), v(1), v(0)])),
            ),
        ),
    );
    let sp = insert(&mut db, &stuck_proj, GAS).unwrap().start;
    small.add(&stuck_proj, GAS).unwrap();
    // Same open term agrees; different parameter/target or extra arg disagrees in both kernels!
    let p1_ty = con(0).apps([arrow.clone(), nat()]);
    let p2_ty = con(0).apps([arrow.clone(), arrow.clone()]);
    let ctx = [p1_ty.clone(), p2_ty.clone(), nat()];
    let wrap = |x| lam(p1_ty.clone(), lam(p2_ty.clone(), lam(nat(), x)));
    let open_same_a = con(sp).apps([lit(0), v(2), v(0)]);
    let open_same_b = con(2).apps([arrow.clone(), nat(), v(2), v(0)]);
    assert_eq!(small.def_eq(0, &wrap(open_same_a.clone()), &wrap(open_same_b.clone()), GAS), Ok(true));
    assert_eq!(db.agree(0, &ctx, &open_same_a, &open_same_b, &mut k1::Fuel::new(GAS)), Ok(true));
    let open_diff_param = con(2).apps([arrow.clone(), arrow, v(1), v(0)]);
    assert_eq!(small.def_eq(0, &wrap(open_same_a.clone()), &wrap(open_diff_param.clone()), GAS), Ok(false));
    assert_eq!(db.agree(0, &ctx, &open_same_a, &open_diff_param, &mut k1::Fuel::new(GAS)), Ok(false));
    let open_diff_extra = con(sp).apps([lit(0), v(2), succ(v(0))]);
    assert_eq!(small.def_eq(0, &wrap(open_same_a.clone()), &wrap(open_diff_extra.clone()), GAS), Ok(false));
    assert_eq!(db.agree(0, &ctx, &open_same_a, &open_diff_extra, &mut k1::Fuel::new(GAS)), Ok(false));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

/// Inline `FastCall` `Op::Pow` (including `0^0 = 1` with unforced base, `0^k = 0`,
/// and multi-limb bases/results) and `LoadForce` repeated shared-slot writeback.
#[test]
fn inline_fastcall_pow_and_loadforce_slot_writeback() {
    let add_def = def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), add_expr(v(1), v(0)))));
    let mul_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), con(0).apps([v(2), v(0)]))), v(1)))),
    );
    let pow_def = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), con(1).apps([v(3), v(0)]))), v(0)))),
    );
    // 3: `slow_zero (n : Nat) : Nat := elim_nat (λ _ => Nat) 0 (λ _ ih => ih) n`
    let slow_zero = def(
        pi(nat(), nat()),
        lam(nat(), elim_nat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), v(0))), v(0))),
    );
    // 4: `pow_suite (x e : Nat) : Nat := let p := pow x e; add p (add p p)`
    // Uses DAG-shared `pow x e` 3 times inside one chunk to exercise `StoreShared` + `LoadForce` writeback!
    let pow_suite = def(
        pi(nat(), pi(nat(), nat())),
        lam(
            nat(),
            lam(
                nat(),
                {
                    let p = con(2).apps([v(1), v(0)]);
                    con(0).apps([p.clone(), con(0).apps([p.clone(), p])])
                },
            ),
        ),
    );
    let ok_zero_exp = theorem(
        id_eq(nat(), con(4).apps([lit(0), lit(0)]), lit(3)),
        refl(nat(), lit(3)),
    );
    let ok_zero_base = theorem(
        id_eq(nat(), con(4).apps([lit(0), lit(5)]), lit(0)),
        refl(nat(), lit(0)),
    );
    let ok_val = theorem(
        id_eq(nat(), con(4).apps([lit(3), lit(4)]), lit(243)),
        refl(nat(), lit(243)),
    );
    let mut db = check_parity_with_doubts(&[add_def, mul_def, pow_def, slow_zero, pow_suite, ok_zero_exp, ok_zero_base, ok_val], true);
    assert!(db.shortcut(2), "pow must use Op::Pow shortcut");

    // Exponent 0 must NOT force an expensive base (`slow_zero 100_000`)!
    let mut small_budget = k1::Fuel::new(300);
    assert_eq!(
        db.agree(0, &[], &con(4).apps([con(3).app(lit(100_000)), lit(0)]), &lit(3), &mut small_budget),
        Ok(true),
    );
    // Multi-limb base & result through inline `FastCall(Op::Pow)`: `(2^64 + 1)^2 = 2^128 + 2^65 + 1`.
    let base_big = NatBig(vec![1, 1]).expr();
    let expected_sq = NatBig(vec![1, 2, 1]).expr();
    assert_eq!(same(&mut db, &con(2).apps([base_big.clone(), lit(2)]), &expected_sq), Ok(true));
    assert_eq!(same(&mut db, &con(2).apps([base_big, lit(2)]), &NatBig(vec![1, 1, 1]).expr()), Ok(false));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

/// Inline `FastCall` `Op::DivMod` for `u64` (`b != 0`, `a == 0`, `u64::MAX`), fallback on
/// `b == 0`, lazy divisor on `a == 0`, multi-limb `NatBig`, and parameterized pair constructors.
#[test]
fn inline_fastcall_divmod_and_zero_divisor_parity() {
    // 0..=3: Bit (0 = Bit, 1 = no, 2 = yes, 3 = Bit::rec)
    let bit_decl = bits();
    // 4..=7: DM eta struct (4 = DM, 5 = mk, 6 = quot, 7 = rem)
    let dm_decl = block(true, vec![], vec![(vec![FieldDecl::Plain(nat()), FieldDecl::Plain(nat())], vec![])]);
    // 8: `le_bool (a b : Nat) : Bit`
    let le_step = lam(
        nat(),
        lam(
            pi(nat(), con(0)),
            lam(
                nat(),
                elim_nat(
                    lam(nat(), con(0)),
                    con(1),
                    lam(nat(), lam(con(0), v(3).app(v(1)))),
                    v(0),
                ),
            ),
        ),
    );
    let le_bool = def(
        pi(nat(), pi(nat(), con(0))),
        lam(
            nat(),
            lam(
                nat(),
                elim_nat(lam(nat(), pi(nat(), con(0))), lam(nat(), con(2)), le_step, v(1)).app(v(0)),
            ),
        ),
    );
    // 9: `divmod_step (p : Nat) (s : DM) : DM`
    let divmod_step = def(
        pi(nat(), pi(con(4), con(4))),
        lam(
            nat(),
            lam(
                con(4),
                Const(3, vec![L::zero()]).expr().apps([
                    lam(con(0), con(4)),
                    con(5).apps([con(6).app(v(0)), succ(con(7).app(v(0)))]),
                    con(5).apps([succ(con(6).app(v(0))), lit(0)]),
                    con(8).apps([v(1), con(7).app(v(0))]),
                ]),
            ),
        ),
    );
    // 10: `divmod (n d : Nat) : DM`
    let divmod_def = def(
        pi(nat(), pi(nat(), con(4))),
        lam(
            nat(),
            lam(
                nat(),
                elim_nat(
                    lam(nat(), con(4)),
                    con(5).apps([lit(0), lit(0)]),
                    lam(
                        nat(),
                        lam(
                            con(4),
                            elim_nat(
                                lam(nat(), con(4)),
                                con(5).apps([lit(0), succ(v(1))]),
                                lam(nat(), lam(con(4), con(9).apps([v(1), v(2)]))),
                                v(2),
                            ),
                        ),
                    ),
                    v(1),
                ),
            ),
        ),
    );
    // 11: `div_fn (n d : Nat) : Nat := DM::quot (divmod n d)`
    let div_fn = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), con(6).app(con(10).apps([v(1), v(0)])))),
    );
    // 12: `mod_fn (n d : Nat) : Nat := DM::rem (divmod n d)`
    let mod_fn = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), con(7).app(con(10).apps([v(1), v(0)])))),
    );
    // 13: `expensive (n : Nat) : Nat` (`2^n` steps if forced)
    let expensive = def(
        pi(nat(), nat()),
        lam(nat(), elim_nat(lam(nat(), nat()), lit(1), lam(nat(), lam(nat(), add_expr(v(0), v(0)))), v(0))),
    );

    let mk_dm = |q, r| con(5).apps([lit(q), lit(r)]);
    // Small-kernel parity uses modest `n` (since `crates/k1`'s unshared tree reducer expands `divmod_step` `O(2^n)`),
    // while `db` (`Arena::doubts` comparing VM vs NbE) also exercises larger `u64` and `NatBig` inputs below.
    let t_quot = theorem(id_eq(nat(), con(11).apps([lit(11), lit(3)]), lit(3)), refl(nat(), lit(3)));
    let t_rem = theorem(id_eq(nat(), con(12).apps([lit(11), lit(3)]), lit(2)), refl(nat(), lit(2)));
    let t_zero_num = theorem(id_eq(con(4), con(10).apps([lit(0), lit(7)]), mk_dm(0, 0)), refl(con(4), mk_dm(0, 0)));
    let t_zero_div = theorem(id_eq(con(4), con(10).apps([lit(7), lit(0)]), mk_dm(0, 7)), refl(con(4), mk_dm(0, 7)));
    let t_both_zero = theorem(id_eq(con(4), con(10).apps([lit(0), lit(0)]), mk_dm(0, 0)), refl(con(4), mk_dm(0, 0)));
    let t_lazy_div = theorem(
        id_eq(con(4), con(10).apps([lit(0), con(13).app(lit(1000))]), mk_dm(0, 0)),
        refl(con(4), mk_dm(0, 0)),
    );

    let decls = [
        bit_decl, dm_decl, le_bool, divmod_step, divmod_def, div_fn, mod_fn, expensive,
        t_quot, t_rem, t_zero_num, t_zero_div, t_both_zero, t_lazy_div,
    ];
    let mut db = check_parity_with_doubts(&decls, true);
    assert!(db.shortcut(10), "divmod must be recognized as Op::DivMod");

    let mut small = Env::default();
    for d in &decls {
        small.add(d, GAS).unwrap();
    }
    for bad in [
        theorem(id_eq(nat(), con(11).apps([lit(11), lit(3)]), lit(2)), refl(nat(), lit(2))),
        theorem(id_eq(nat(), con(12).apps([lit(11), lit(3)]), lit(3)), refl(nat(), lit(3))),
        theorem(id_eq(con(4), con(10).apps([lit(7), lit(0)]), mk_dm(0, 6)), refl(con(4), mk_dm(0, 6))),
    ] {
        assert_eq!(small.add(&bad, GAS).err(), Some(k1::Error::Mismatch));
        assert_eq!(insert(&mut db, &bad, GAS).err(), Some(k1::Error::Mismatch));
    }

    // Larger `u64` and `u64` above 60-bit `TAG_NAT_SMALL` (1-limb `TAG_NAT_BIG` `u64::MAX`) through inline `Op::DivMod`.
    assert_eq!(same(&mut db, &con(11).apps([lit(47), lit(7)]), &lit(6)), Ok(true));
    assert_eq!(same(&mut db, &con(12).apps([lit(47), lit(7)]), &lit(5)), Ok(true));
    let q_max = u64::MAX / 19;
    let r_max = u64::MAX % 19;
    assert_eq!(same(&mut db, &con(11).apps([lit(u64::MAX), lit(19)]), &lit(q_max)), Ok(true));
    assert_eq!(same(&mut db, &con(12).apps([lit(u64::MAX), lit(19)]), &lit(r_max)), Ok(true));
    assert_eq!(same(&mut db, &con(12).apps([lit(u64::MAX), lit(19)]), &lit(r_max + 1)), Ok(false));

    // Multi-limb `NatBig` (`3 * 2^64 + 5` divided by `2^64` => q = 3, r = 5).
    let big_a = NatBig(vec![5, 3]).expr();
    let big_b = NatBig(vec![0, 1]).expr();
    assert_eq!(same(&mut db, &con(10).apps([big_a, big_b]), &mk_dm(3, 5)), Ok(true));

    // Parameterized pair constructor `BoxPair Nat Nat` (`pref_len == 2` in `try_inline_divmod`).
    let type0 = Sort(L::zero()).expr();
    let box_pair = Decl::IndBlock(IndBlock {
        eta: true,
        univ_params: 0,
        params: vec![type0.clone(), type0],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: vec![CtorDecl {
                fields: vec![FieldDecl::Plain(v(1)), FieldDecl::Plain(v(1))],
                result_indices: vec![],
            }],
        }],
    });
    let bp = insert(&mut db, &box_pair, GAS).unwrap().start;
    small.add(&box_pair, GAS).unwrap();
    let bp_ty = con(bp).apps([nat(), nat()]);
    let bp_mk = |q, r| con(bp + 1).apps([nat(), nat(), q, r]);
    let bp_quot = |s| con(bp + 2).apps([nat(), nat(), s]);
    let bp_rem = |s| con(bp + 3).apps([nat(), nat(), s]);
    let bp_step_decl = def(
        pi(nat(), pi(bp_ty.clone(), bp_ty.clone())),
        lam(
            nat(),
            lam(
                bp_ty.clone(),
                Const(3, vec![L::zero()]).expr().apps([
                    lam(con(0), bp_ty.clone()),
                    bp_mk(bp_quot(v(0)), succ(bp_rem(v(0)))),
                    bp_mk(succ(bp_quot(v(0))), lit(0)),
                    con(8).apps([v(1), bp_rem(v(0))]),
                ]),
            ),
        ),
    );
    let bp_step = insert(&mut db, &bp_step_decl, GAS).unwrap().start;
    small.add(&bp_step_decl, GAS).unwrap();
    let bp_divmod_decl = def(
        pi(nat(), pi(nat(), bp_ty.clone())),
        lam(
            nat(),
            lam(
                nat(),
                elim_nat(
                    lam(nat(), bp_ty.clone()),
                    bp_mk(lit(0), lit(0)),
                    lam(
                        nat(),
                        lam(
                            bp_ty.clone(),
                            elim_nat(
                                lam(nat(), bp_ty.clone()),
                                bp_mk(lit(0), succ(v(1))),
                                lam(nat(), lam(bp_ty.clone(), con(bp_step).apps([v(1), v(2)]))),
                                v(2),
                            ),
                        ),
                    ),
                    v(1),
                ),
            ),
        ),
    );
    let bp_divmod = insert(&mut db, &bp_divmod_decl, GAS).unwrap().start;
    small.add(&bp_divmod_decl, GAS).unwrap();
    assert!(db.shortcut(bp_divmod), "parameterized divmod must get Op::DivMod shortcut");
    let bp_caller_decl = def(
        pi(nat(), pi(nat(), bp_ty.clone())),
        lam(nat(), lam(nat(), con(bp_divmod).apps([v(1), v(0)]))),
    );
    let bp_caller = insert(&mut db, &bp_caller_decl, GAS).unwrap().start;
    small.add(&bp_caller_decl, GAS).unwrap();
    let bp_thm = theorem(
        id_eq(bp_ty.clone(), con(bp_caller).apps([lit(9), lit(4)]), bp_mk(lit(2), lit(1))),
        refl(bp_ty.clone(), bp_mk(lit(2), lit(1))),
    );
    assert_eq!(small.add(&bp_thm, GAS).err(), None);
    assert_eq!(insert(&mut db, &bp_thm, GAS).err(), None);
    assert_eq!(same(&mut db, &con(bp_caller).apps([lit(53), lit(8)]), &bp_mk(lit(6), lit(5))), Ok(true));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}

/// Cross-unit calls, `MEMO_LOOP` `StructProj` functions, deduplicated `StuckProjArg`
/// slices (`Slot`, `Closed`, and `Lazy` parameters), and universe-polymorphic hit/stuck `StructProj`.
#[test]
fn cross_unit_calls_and_memo_struct_proj_hit_and_stuck() {
    let u0 = L::param(0);
    // 0..=3: `Triple.{u} (A : Sort u) (B : Sort u) (tag : Nat)` eta struct with `(fst : A, snd : B)`.
    let triple = Decl::IndBlock(IndBlock {
        eta: true,
        univ_params: 1,
        params: vec![Sort(u0.clone()).expr(), Sort(u0.clone()).expr(), nat()],
        members: vec![IndDecl {
            indices: vec![],
            sort: u0.clone(),
            ctors: vec![CtorDecl {
                fields: vec![FieldDecl::Plain(v(2)), FieldDecl::Plain(v(2))],
                result_indices: vec![],
            }],
        }],
    });
    let arrow = pi(nat(), nat());
    let triple0 = |tag| Const(0, vec![L::zero()]).expr().apps([nat(), arrow.clone(), tag]);
    // 4: `step_a (x : Nat) : Nat := x + 3`
    let step_a = def(pi(nat(), nat()), lam(nat(), add_expr(v(0), lit(3))));
    // 5: `wrap_b (n : Nat) : Triple.{0} Nat (Nat -> Nat) 0`
    let wrap_b = def(
        pi(nat(), triple0(lit(0))),
        lam(
            nat(),
            Const(1, vec![L::zero()]).expr().apps([
                nat(),
                arrow.clone(),
                lit(0),
                con(4).app(v(0)),
                lam(nat(), con(4).app(add_expr(v(0), v(1)))),
            ]),
        ),
    );
    // 6: `proj_c (t : Triple.{0} Nat (Nat -> Nat) 0) (x : Nat) : Nat`
    // Projects both `fst` and `snd` (sharing deduplicated `proj_stuck_args` and classifying as `MEMO_LOOP`).
    let proj_c = def(
        pi(triple0(lit(0)), pi(nat(), nat())),
        lam(
            triple0(lit(0)),
            lam(
                nat(),
                add_expr(
                    Const(2, vec![L::zero()]).expr().apps([nat(), arrow.clone(), lit(0), v(1)]),
                    Const(3, vec![L::zero()]).expr().apps([nat(), arrow.clone(), lit(0), v(1), v(0)]),
                ),
            ),
        ),
    );
    // 7: `loop_d (k : Nat) : Nat` switching across units `loop_d -> proj_c -> wrap_b -> step_a`.
    let loop_d = def(
        pi(nat(), nat()),
        lam(
            nat(),
            elim_nat(
                lam(nat(), nat()),
                lit(0),
                lam(nat(), lam(nat(), con(6).apps([con(5).app(lit(4)), v(0)]))),
                v(0),
            ),
        ),
    );
    // 8: `poly_proj.{u} (A : Sort u) (n : Nat) (t : Triple.{u} A (Unit.{u} -> Nat) (n + 1)) (x : Unit.{u}) : Nat`
    // Exercises all three `StuckProjArg` variants (`Slot` for `A`, `Closed` for `Unit.{u} -> Nat`, `Lazy` for `n + 1`).
    let unit_u = Unit(u0.clone()).expr();
    let unit_to_nat_u = pi(unit_u.clone(), nat());
    let poly_t_dom = Const(0, vec![u0.clone()]).expr().apps([v(1), unit_to_nat_u.clone(), add_expr(v(0), lit(1))]);
    let poly_proj = Decl::Def {
        univ_params: 1,
        ty: pi(Sort(u0.clone()).expr(), pi(nat(), pi(poly_t_dom.clone(), pi(unit_u.clone(), nat())))),
        body: lam(
            Sort(u0.clone()).expr(),
            lam(
                nat(),
                lam(
                    poly_t_dom,
                    lam(
                        unit_u,
                        Const(3, vec![u0]).expr().apps([
                            v(3),
                            unit_to_nat_u,
                            add_expr(v(2), lit(1)),
                            v(1),
                            v(0),
                        ]),
                    ),
                ),
            ),
        ),
        reducible: true,
    };

    let t_loop10 = theorem(id_eq(nat(), con(7).app(lit(10)), lit(140)), refl(nat(), lit(140)));
    let l1 = L::constant(1);
    let unit1 = Unit(l1.clone()).expr();
    let triv1 = Triv(l1.clone()).expr();
    let unit_to_nat1 = pi(unit1.clone(), nat());
    let sample_t1 = Const(1, vec![l1.clone()]).expr().apps([
        Sort(L::zero()).expr(),
        unit_to_nat1.clone(),
        lit(6),
        nat(),
        lam(unit1.clone(), lit(42)),
    ]);
    let t_poly_hit = theorem(
        id_eq(
            nat(),
            Const(8, vec![l1.clone()]).expr().apps([Sort(L::zero()).expr(), lit(5), sample_t1, triv1]),
            lit(42),
        ),
        refl(nat(), lit(42)),
    );

    let decls = [triple, step_a, wrap_b, proj_c, loop_d, poly_proj, t_loop10, t_poly_hit];
    let mut db = check_parity_with_doubts(&decls, true);
    let mut small = Env::default();
    for d in &decls {
        small.add(d, GAS).unwrap();
    }

    // Exceed `UNIT_MEMO_LOOP_LIMIT` (32) across cross-unit switches (`40 * 14 = 560`).
    assert_eq!(same(&mut db, &con(7).app(lit(40)), &lit(560)), Ok(true));
    assert_eq!(same(&mut db, &con(7).app(lit(40)), &lit(559)), Ok(false));

    // Stuck `poly_proj.{1}` under binders: agrees with direct `Triple::snd.{1}` at matching tag `6`,
    // and disagrees when `A` or `n` (`Lazy` parameter) or `x` (`extra_argc`) changes.
    let t1_ty_6 = Const(0, vec![l1.clone()]).expr().apps([Sort(L::zero()).expr(), unit_to_nat1.clone(), lit(6)]);
    let t1_ty_5 = Const(0, vec![l1.clone()]).expr().apps([Sort(L::zero()).expr(), unit_to_nat1.clone(), lit(5)]);
    let ctx = [t1_ty_6.clone(), t1_ty_5.clone(), unit1.clone()];
    let wrap = |x| lam(t1_ty_6.clone(), lam(t1_ty_5.clone(), lam(unit1.clone(), x)));
    let stuck_lhs = Const(8, vec![l1.clone()]).expr().apps([Sort(L::zero()).expr(), lit(5), v(2), v(0)]);
    let stuck_rhs = Const(3, vec![l1.clone()]).expr().apps([Sort(L::zero()).expr(), unit_to_nat1, lit(6), v(2), v(0)]);
    assert_eq!(small.def_eq(0, &wrap(stuck_lhs.clone()), &wrap(stuck_rhs.clone()), GAS), Ok(true));
    assert_eq!(db.agree(0, &ctx, &stuck_lhs, &stuck_rhs, &mut k1::Fuel::new(GAS)), Ok(true));

    let stuck_diff_n = Const(8, vec![l1]).expr().apps([Sort(L::zero()).expr(), lit(4), v(1), v(0)]);
    assert_eq!(small.def_eq(0, &wrap(stuck_lhs.clone()), &wrap(stuck_diff_n.clone()), GAS), Ok(false));
    assert_eq!(db.agree(0, &ctx, &stuck_lhs, &stuck_diff_n, &mut k1::Fuel::new(GAS)), Ok(false));
    assert_eq!(db.doubts.unwrap().unfinished, 0);
}


