use super::*;
use k1::{Expr, Fuel, LevelExpr, Node::*};

#[test]
fn all_formers() {
    for seed in 0..12 {
        let l = LevelExpr::param(seed)
            .add(seed.into())
            .unwrap()
            .max(&LevelExpr::param(14));
        let a = Var(0).expr();
        let b = Var(1).expr();
        let c = Var(2).expr();
        let d = Const(
            seed.into(),
            vec![l.clone(), LevelExpr::constant(u64::MAX), l.clone()],
        )
        .expr();
        macro_rules! cases {
            ($($t:ident($($e:ident),+)),*)=>{vec![
                Var(3),Const(0,vec![]),Nat,Zero,NatLit(u64::MAX-seed as u64),NatBig(vec![seed as u64,1,1<<(seed%64)]),
                $($t($($e.clone()),+)),*
            ]}
        }
        let cases = cases!(
            Sort(l),
            Unit(l),
            Triv(l),
            Empty(l),
            SEmpty(l),
            Pi(a, b),
            Lam(a, b),
            Sigma(a, b),
            App(a, b),
            Pair(a, b, c),
            Fst(a),
            Snd(a),
            ElimEmpty(a, b),
            Id(a, b, c),
            Refl(a, b),
            J(a, b, c),
            SEq(a, b, c),
            SRefl(a, b),
            ElimSEmpty(a, b),
            Squash(a),
            MkSquash(a, b),
            ElimSquash(a, b, c),
            UnsquashEmpty(a),
            Succ(a),
            ElimNat(a, b, c, d)
        );
        assert_eq!(cases.len(), Tag::ALL.len());
        let mut db = Arena::new(seed % 2 == 0);
        let arg = App(a.clone(), b.clone()).expr();
        let v = db.import(&arg).unwrap();
        for node in cases {
            let e = Lam(d.clone(), node.expr()).expr();
            let bytes = k1::wire::encode(&[k1::Decl::Axiom {
                univ_params: 15,
                ty: e.clone(),
            }])
            .unwrap();
            let (15, check::Decl::Axiom(decoded)) = db.decode_local(&bytes, &mut Ok).unwrap() else {
                panic!("wrong declaration")
            };
            assert_eq!(db.export(decoded).unwrap(), e);
            let x = db.import(&e).unwrap();
            assert_eq!(db.view(x).unwrap().loose_bvars as u64, e.loose_bvars());
            let bytes = db.encode(x).unwrap();
            let (copy, y) = Arena::decode(&bytes).unwrap();
            assert_eq!(copy.encode(y).unwrap(), bytes);
            assert_eq!(copy.export(y).unwrap(), e);
            let mut f = Fuel::new(10000);
            let s = db.shift(x, 3, 0).unwrap();
            assert_eq!(db.export(s).unwrap(), f.shift(&e, 3, 0).unwrap());
            let t = db.subst(x, v).unwrap();
            assert_eq!(db.export(t).unwrap(), f.sub(&e, &arg).unwrap());
        }
    }
}

#[test]
fn deep() {
    let mut db = Arena::default();
    let mut x = db.var(0).unwrap();
    for _ in 0..100_000 {
        x = db.make(Tag::Succ, &[x]).unwrap();
    }
    let y = db.shift(x, 1, 0).unwrap();
    let z = db.subst(y, x).unwrap();
    assert!(db.equal(x, z));
    let zero = db.make(Tag::Zero, &[]).unwrap();
    let closed = db.subst(x, zero).unwrap();
    assert_eq!(db.view(closed).unwrap().loose_bvars, 0);
    let copy = db.import(&db.export(closed).unwrap()).unwrap();
    assert!(db.equal(copy, closed));
    assert!(db.var(u32::MAX).is_err());
    assert!(db.shift(x, u32::MAX, 0).is_err());
}

#[test]
fn diamonds() {
    for intern in [true, false] {
        let mut db = Arena::new(intern);
        let mut build = || {
            let mut e = Const(9, vec![LevelExpr::zero()]).expr();
            for _ in 0..100 {
                e = App(e.clone(), e).expr();
            }
            db.import(&e).unwrap()
        };
        let (x, y) = (build(), build());
        assert_eq!(db.nodes().len(), if intern { 101 } else { 202 });
        assert_eq!(x == y, intern);
        assert!(db.equal(x, y));
    }
}

#[test]
fn malformed() {
    let mut db = Arena::default();
    let x = db
        .import(&Succ(Const(1, vec![LevelExpr::param(0)]).expr()).expr())
        .unwrap();
    let bytes = db.encode(x).unwrap();
    for i in 0..bytes.len() {
        assert!(Arena::decode(&bytes[..i]).is_none());
    }
    for (pos, value) in [
        (0, 0),
        (4, 2),
        (8, u32::MAX),
        (24, 65536),
        (28, 1),
        (32, 1),
        (48, 1),
        (56, 1),
        (60, 256),
        (64, 1),
        (72, 1),
        (76, u32::MAX),
        (80, 1),
        (92, 1),
        (92, 2),
    ] {
        let mut bad = bytes.clone();
        bad[pos..pos + 4].copy_from_slice(&value.to_le_bytes());
        assert!(Arena::decode(&bad).is_none(), "byte {pos}");
    }
    let mut extra = bytes;
    extra.push(0);
    assert!(Arena::decode(&extra).is_none());
}

#[test]
fn replay_limits_and_framing() {
    use k1::{
        Decl, Error,
        wire::{Limits, encode},
    };
    let axiom = Decl::Axiom {
        univ_params: 1,
        ty: Sort(LevelExpr::param(0)).expr(),
    };
    let bytes = encode(std::slice::from_ref(&axiom)).unwrap();
    let mut old = bytes.clone();
    old[3] = 1;
    assert_eq!(replay(&old, Limits::default()), Err(Error::Wire));
    let limits = Limits::default();
    assert_eq!(replay(&bytes, limits).unwrap(), (1, 1));
    for end in 0..bytes.len() {
        assert!(matches!(replay(&bytes[..end], limits), Err(Error::Wire)));
    }
    for small in [
        Limits { nodes: 0, ..limits },
        Limits {
            declarations: 0,
            ..limits
        },
        Limits {
            elements: 1,
            ..limits
        },
        Limits {
            offsets: 0,
            ..limits
        },
    ] {
        assert!(matches!(replay(&bytes, small), Err(Error::Wire)));
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(replay(&trailing, limits), Err(Error::Wire)));

    // Find the exact cost of one axiom, independent of checker tuning.
    let fuel = (1..100)
        .find(|&fuel| replay(&bytes, Limits { fuel, ..limits }).is_ok())
        .unwrap();
    let two = encode(&[axiom.clone(), axiom]).unwrap();
    assert!(matches!(
        replay(&two, Limits { fuel, ..limits }),
        Err(Error::Fuel)
    ));
}

#[test]
fn an_exporter_shares_only_within_one_arena_borrow() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let nat = db.make(Tag::Nat, &[]).unwrap();
        let mark = db.checkpoint();
        let n = db.literal(5).unwrap();
        let next = db.make(Tag::Succ, &[n]).unwrap();
        let goal = db.make(Tag::Id, &[nat, next, next]).unwrap();
        let right = db.make(Tag::Refl, &[nat, next]).unwrap();
        let wrong = db.make(Tag::Refl, &[nat, n]).unwrap();
        {
            let mut export = db.exporter();
            let ty = export(goal).unwrap();
            let Id(_, left, _) = &*ty else { panic!() };
            assert!(std::ptr::eq(&**left, &*export(next).unwrap()));
            for (root, valid) in [(right, true), (wrong, false)] {
                let body = export(root).unwrap();
                assert_eq!(body, db.export(root).unwrap());
                assert_eq!(ty, db.export(goal).unwrap());
                if valid {
                    let Refl(_, value) = &*body else { panic!() };
                    assert!(std::ptr::eq(&**left, &**value));
                }
                let decl = k1::Decl::Def { univ_params: 0, ty: ty.clone(), body, reducible: false };
                assert_eq!(k1::Env::default().add(&decl, 100_000).is_ok(), valid);
                assert_eq!(check_decls_doubting(&[decl], 1).is_ok(), valid);
            }
        }
        db.rewind(mark).unwrap();
        let replacement = db.literal(6).unwrap();
        assert_eq!(replacement, n);
        let mut export = db.exporter();
        assert_eq!(export(replacement).unwrap(), NatLit(6).expr());
        assert_eq!(export(goal), Err(k1::Error::InvalidBlock));
        assert_eq!(export(n).unwrap(), NatLit(6).expr());
    }
}

#[test]
fn foreign_roots_are_rejected_before_fast_paths() {
    let mut other = Arena::default();
    other.literal(0).unwrap();
    let bad = other.literal(1).unwrap();
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let local = db.literal(1).unwrap();
        assert_eq!(db.view(bad), None);
        assert_eq!(db.structural_hash(bad), None);
        assert!(!db.equal(bad, bad));
        assert!(!db.equal(local, bad));
        assert!(!db.equal(bad, local));
        assert_eq!(db.export(bad), Err(k1::Error::InvalidBlock));
        assert_eq!(db.encode(bad), Err(k1::Error::InvalidBlock));
    }
}

#[test]
fn snapshot_word_budget() {
    let mut db = Arena::default();
    let root = db
        .import(&Const(0, vec![LevelExpr::param(0); 128]).expr())
        .unwrap();
    let bytes = db.encode(root).unwrap();
    let words = (bytes.len() / 4) as u64;
    assert!(matches!(
        Arena::decode_metered(&bytes, &mut Fuel::new(words - 1)),
        Err(k1::Error::Fuel)
    ));
    let mut fuel = Fuel::new(words);
    let (copy, id) = Arena::decode_metered(&bytes, &mut fuel).unwrap();
    assert_eq!(fuel.tick(), Err(k1::Error::Fuel));
    assert_eq!(copy.encode(id).unwrap(), bytes);
}

#[test]
fn flat_and_interned_replay_share_atom_depth_and_fuel() {
    use k1::{
        Decl,
        wire::{Limits, encode},
    };
    let limits = Limits::default();
    let mut body = Const(0, vec![]).expr();
    for _ in 0..159 {
        body = Succ(body).expr();
    }
    let bytes = encode(&[
        Decl::Axiom { univ_params: 0, ty: Nat.expr() },
        Decl::Def { univ_params: 0, ty: Nat.expr(), body, reducible: true },
    ]).unwrap();
    assert_eq!(replay(&bytes, limits), replay_with_interning(&bytes, limits, true));
    assert_eq!(replay(&bytes, limits).unwrap(), (2, 1));

    let tiny = encode(&[Decl::Def {
        univ_params: 0,
        ty: Nat.expr(),
        body: Zero.expr(),
        reducible: true,
    }]).unwrap();
    let tight = Limits { fuel: 4, ..limits };
    assert_eq!(replay(&tiny, tight), replay_with_interning(&tiny, tight, true));
    assert_eq!(replay(&tiny, tight).unwrap(), (1, 0));
}

#[test]
fn shared_rewrite_spills_without_charging_duplicates() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let mut dag = db.var(0).unwrap();
        for _ in 0..24 {
            dag = db.make(Tag::App, &[dag, dag]).unwrap();
        }
        assert_eq!(
            db.shift_metered(dag, 1, 0, &mut Fuel::new(24)),
            Err(k1::Error::Fuel)
        );
        let mut fuel = Fuel::new(25);
        let shifted = db.shift_metered(dag, 1, 0, &mut fuel).unwrap();
        assert_eq!(db.view(shifted).unwrap().loose_bvars, 2);
        assert_eq!(fuel.tick(), Err(k1::Error::Fuel));
    }
}

#[test]
fn closed_inference_is_local_to_one_transaction() {
    use check::Decl;
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let p = db.intern_level(&LevelExpr::param(0)).unwrap();
        let unit = db.at_level(Tag::Unit, p).unwrap();
        let pi = db.make(Tag::Pi, &[unit, unit]).unwrap();
        let zero = db.literal(0).unwrap();
        assert_eq!(
            db.add(1, Decl::Def(pi, zero), 100),
            Err(k1::Error::Mismatch)
        );
        assert_eq!(db.add(0, Decl::Axiom(pi), 100), Err(k1::Error::Level));
        assert_eq!(db.add(1, Decl::Axiom(pi), 100), Ok(0));
        assert_eq!(db.add(0, Decl::Axiom(pi), 100), Err(k1::Error::Level));
    }
}

#[test]
fn duplicate_constant_atoms_agree_in_both_modes() {
    use k1::{
        Decl,
        wire::{Limits, encode},
    };
    let atom = || Const(0, vec![LevelExpr::zero()]).expr();
    // Compare two separately encoded atomic types directly. A composite
    // wrapper could itself be interned and bypass its entire comparison.
    let bytes = encode(&[
        Decl::Axiom {
            univ_params: 1,
            ty: Sort(LevelExpr::zero()).expr(),
        },
        Decl::Axiom {
            univ_params: 0,
            ty: atom(),
        },
        Decl::Def {
            univ_params: 0,
            ty: atom(),
            body: Const(1, vec![]).expr(),
            reducible: false,
        },
    ])
    .unwrap();
    for (fuel, expected) in [(4, Err(k1::Error::Fuel)), (100, Ok((3, 2)))] {
        let limits = Limits {
            fuel,
            ..Limits::default()
        };
        assert_eq!(replay(&bytes, limits), expected);
        assert_eq!(replay_with_interning(&bytes, limits, true), expected);
    }
}

#[test]
fn elim_nat_ignores_expanding_step_at_zero() {
    let mut db = Arena::default();
    let lam = |t| Lam(Nat.expr(), t).expr();
    let ty = Pi(Nat.expr(), Pi(Nat.expr(), Nat.expr()).expr()).expr();
    let base = lam(lam(Var(0).expr()));
    let step = ElimNat(lam(ty.clone()), base.clone(), lam(Lam(ty, Var(0).expr()).expr()),
        NatLit(100_000).expr()).expr();
    let x = db.import(&step).unwrap();
    let b = db.import(&base).unwrap();
    assert_eq!(db.def_eq(0, x, b, 2000), Err(k1::Error::Fuel));
    let y = db.literal(7).unwrap();
    let e = ElimNat(lam(Nat.expr()), NatLit(7).expr(), step, NatLit(0).expr()).expr();
    let z = db.import(&e).unwrap();
    assert_eq!(db.def_eq(0, z, y, 2000), Ok(true));
}

/// Calls are equal when their arguments are, found without unfolding them.
/// Anything short of that has to give the answer unfolding would.
#[test]
fn calls_compare_by_their_arguments() {
    let nat = Nat.expr();
    let global = |i: u32| Const(i, vec![]).expr();
    let lam = |body: Expr| Lam(Nat.expr(), body).expr();
    let var = |i| Var(i).expr();
    let binary = Pi(nat.clone(), Pi(nat.clone(), nat.clone()).expr()).expr();
    let unary = Pi(nat.clone(), nat.clone()).expr();
    let two = |f: u32, x: &Expr, y: &Expr| global(f).app(x.clone()).app(y.clone());
    let mut db = Arena::default();
    let mut add = |params, ty: &Expr, body: Option<Expr>| {
        let ty = db.import(ty).unwrap();
        let decl = match body {
            Some(b) => check::Decl::Def(ty, db.import(&b).unwrap()),
            None => check::Decl::Axiom(ty),
        };
        db.add(params, decl, 100_000).unwrap()
    };
    let a = global(add(0, &nat, None));
    let b = global(add(0, &nat, None));
    let f = add(0, &binary, None);
    let both = add(0, &binary, Some(lam(lam(two(f, &var(1), &var(0))))));
    let skip = add(0, &binary, Some(lam(lam(two(f, &var(1), &var(1))))));
    // One step for each successor, so a large number never finishes.
    let count = ElimNat(lam(Nat.expr()), Zero.expr(), lam(lam(var(0))), var(0)).expr();
    let spin = add(0, &unary, Some(lam(count)));
    let outer = add(0, &unary, Some(lam(two(both, &global(spin).app(var(0)), &a))));
    let rename = add(0, &unary, Some(lam(global(spin).app(var(0)))));
    let level = add(1, &nat, None);
    let at = Const(level, vec![LevelExpr::param(0)]).expr();
    let level = add(1, &unary, Some(lam(two(f, &at, &var(0)))));

    let copy = |x: &Expr| lam(var(0)).app(x.clone());
    let endless = |n: u64| global(spin).app(NatLit(n).expr());
    let at_level = |n| Const(level, vec![LevelExpr::constant(n)]).expr().app(a.clone());
    let nest = |leaf: Expr, last: &Expr| (0..60).fold(leaf, |x, _| two(skip, &x, last));
    let (m, n) = (1 << 60, 1 << 61);
    let endless_copy = global(spin).app(copy(&NatLit(m).expr()));
    for (name, x, y, same) in [
        ("copies", two(both, &a, &b), two(both, &copy(&a), &copy(&b)), true),
        ("swapped", two(both, &a, &b), two(both, &b, &a), false),
        ("first differs", two(both, &a, &a), two(both, &b, &a), false),
        ("last differs", two(both, &a, &a), two(both, &a, &b), false),
        ("ignored", two(skip, &a, &a), two(skip, &a, &b), true),
        ("only the ignored agree", two(skip, &a, &a), two(skip, &b, &a), false),
        ("endless and ignored", two(skip, &a, &endless(m)), two(skip, &copy(&a), &endless(n)), true),
        ("endless but copied", two(both, &endless(m), &a), two(both, &copy(&endless(m)), &a), true),
        ("one unfolds to the other", global(outer).app(NatLit(m).expr()), two(both, &endless(m), &copy(&a)), true),
        ("and on the right", two(both, &endless(m), &copy(&a)), global(outer).app(NatLit(m).expr()), true),
        // Unfolding the older one here would lose the call, and never finish.
        ("endless, newer first", global(rename).app(NatLit(m).expr()), endless_copy.clone(), true),
        ("endless, newer second", endless_copy, global(rename).app(NatLit(m).expr()), true),
        ("and then differs", global(outer).app(Zero.expr()), two(both, &endless(0), &b), false),
        ("same universe", at_level(1), copy(&at_level(1)), true),
        ("other universe", at_level(0), at_level(1), false),
        // Each level fails on the last argument, and then compares the first again.
        ("nested", nest(a.clone(), &a), nest(copy(&a), &b), true),
        ("nested, other leaf", nest(a.clone(), &a), nest(b.clone(), &b), false),
    ] {
        let (x, y) = (db.import(&x).unwrap(), db.import(&y).unwrap());
        assert_eq!(db.def_eq(0, x, y, 10_000_000), Ok(same), "{name}");
        if !name.contains("endless") { assert_eq!(db.def_eq(0, x, y, 100_000), Ok(same), "{name}, with less fuel"); }
    }
    // Running out is never an answer.
    let (x, y) = (db.import(&endless(m)).unwrap(), db.import(&endless(n)).unwrap());
    assert_eq!(db.def_eq(0, x, y, 1_000_000), Err(k1::Error::Fuel));
}

#[test]
fn asks_about_open_terms() {
    let mut db = Arena::new(true);
    let nat = || Nat.expr();
    let var = |i| Var(i).expr();
    let succ = |x| Succ(x).expr();
    // The last type mentions the first variable, so a missing one shows.
    let same = Id(nat(), var(0), var(0)).expr();
    for (ctx, x, y, want) in [
        (vec![nat()], var(0), var(0), true),
        (vec![nat()], App(Lam(nat(), succ(var(0))).expr(), var(0)).expr(), succ(var(0)), true),
        (vec![nat(), nat()], var(0), var(1), false),
        (vec![nat(), same.clone()], var(0), var(0), true),
        (vec![nat(), same], var(1), succ(var(1)), false),
    ] {
        assert_eq!(db.agree(0, &ctx, &x, &y, &mut Fuel::new(10_000)), Ok(want), "{x:?} and {y:?}");
        let head = db.evaluate(0, &ctx, &x, &mut Fuel::new(10_000)).unwrap();
        assert_eq!(db.agree(0, &ctx, &x, &head, &mut Fuel::new(10_000)), Ok(true), "{x:?} and its value {head:?}");
    }
    // Two terms of different types aren't compared, and a type has to be one.
    assert_eq!(db.agree(0, &[nat()], &var(0), &nat(), &mut Fuel::new(10_000)), Err(k1::Error::Mismatch));
    assert!(db.agree(0, &[Zero.expr()], &Zero.expr(), &Zero.expr(), &mut Fuel::new(10_000)).is_err());
}

#[test]
fn eliminators_compare_by_their_arguments() {
    use crate::arena::check::{CtorDecl, Decl, FieldDecl, IndBlock, IndDecl};
    let mut db = Arena::new(true);
    let nat = Nat.expr();
    let sort0 = Sort(LevelExpr::zero()).expr();
    let var = |i| Var(i).expr();
    let lam = |dom: Expr, b: Expr| Lam(dom, b).expr();
    let pi = |dom: Expr, b: Expr| Pi(dom, b).expr();
    let global = |id| Const(id, vec![]).expr();

    // `id : Nat → Nat := λ x. x`, `a, b : Nat`
    let id_ty = pi(nat.clone(), nat.clone());
    let id_fn = {
        let ty = db.import(&id_ty).unwrap();
        let body = db.import(&lam(nat.clone(), var(0))).unwrap();
        db.add(0, Decl::Def(ty, body), 100_000).unwrap()
    };
    let a = {
        let ty = db.import(&nat).unwrap();
        global(db.add(0, Decl::Axiom(ty), 100_000).unwrap())
    };
    let b = {
        let ty = db.import(&nat).unwrap();
        global(db.add(0, Decl::Axiom(ty), 100_000).unwrap())
    };
    let id_a = global(id_fn).app(a.clone());

    // `walk : Nat → Nat → Sort`, recursing on first Nat (`ElimNat`), with trailing Nat arg.
    let walk_ty = pi(nat.clone(), pi(nat.clone(), sort0.clone()));
    let walk_motive = lam(nat.clone(), pi(nat.clone(), sort0.clone()));
    let walk_base = lam(nat.clone(), Id(nat.clone(), var(0), var(0)).expr());
    let walk_step = lam(nat.clone(), lam(pi(nat.clone(), sort0.clone()), lam(nat.clone(), var(1).app(var(0)))));
    let walk_elim = |n: Expr, x: Expr| {
        ElimNat(walk_motive.clone(), walk_base.clone(), walk_step.clone(), n).expr().app(x)
    };
    let walk_id = {
        let ty = db.import(&walk_ty).unwrap();
        let body = db.import(&lam(nat.clone(), lam(nat.clone(), walk_elim(var(1), var(0))))).unwrap();
        db.add(0, Decl::Def(ty, body), 100_000).unwrap()
    };

    // Comparing `walk (1<<60) a` against its unfolded `ElimNat ... (1<<60) (id a)`
    // succeeds by ElimNat congruence without reducing 1<<60 steps!
    let huge = NatLit(1 << 60).expr();
    let call_huge = global(walk_id).apps([huge.clone(), a.clone()]);
    let elim_huge_same = walk_elim(huge.clone(), id_a.clone());
    let (x, y) = (db.import(&call_huge).unwrap(), db.import(&elim_huge_same).unwrap());
    assert_eq!(db.def_eq(0, x, y, 100_000), Ok(true));

    // Negative cases: differing target, base, step, or trailing arg must NOT equate.
    let alt_base = lam(nat.clone(), Id(nat.clone(), var(0), Zero.expr()).expr());
    let alt_step = lam(nat.clone(), lam(pi(nat.clone(), sort0.clone()), lam(nat.clone(), var(1).app(Zero.expr()))));
    for (label, lhs, rhs) in [
        ("different trailing arg", walk_elim(Zero.expr(), a.clone()), walk_elim(Zero.expr(), b.clone())),
        ("different target", walk_elim(Zero.expr(), a.clone()), walk_elim(NatLit(1).expr(), b.clone())),
        ("different base", walk_elim(Zero.expr(), a.clone()), ElimNat(walk_motive.clone(), alt_base, walk_step.clone(), Zero.expr()).expr().app(a.clone())),
        ("different step", walk_elim(NatLit(1).expr(), a.clone()), ElimNat(walk_motive.clone(), walk_base.clone(), alt_step, NatLit(1).expr()).expr().app(a.clone())),
    ] {
        let (x, y) = (db.import(&lhs).unwrap(), db.import(&rhs).unwrap());
        assert_eq!(db.def_eq(0, x, y, 100_000), Ok(false), "{label}");
    }
    // Endless with differing trailing arg must run out of fuel, never return Ok(true).
    let elim_huge_diff = walk_elim(huge, b.clone());
    let (x, y) = (db.import(&call_huge).unwrap(), db.import(&elim_huge_diff).unwrap());
    assert_eq!(db.def_eq(0, x, y, 100_000), Err(k1::Error::Fuel));

    // Inductive `Seq` (Nil | Cons Nat Seq) and `Kind::Rec` type-level congruence.
    let nat_id = db.import(&nat).unwrap();
    let seq_range = db.add_ind(&IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: LevelExpr::zero(),
            ctors: vec![
                CtorDecl { fields: vec![], result_indices: vec![] },
                CtorDecl {
                    fields: vec![
                        FieldDecl::Plain(nat_id),
                        FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] },
                    ],
                    result_indices: vec![],
                },
            ],
        }],
    }, 100_000).unwrap();
    let (seq, nil, cons, rec) = (
        global(seq_range.start),
        global(seq_range.start + 1),
        global(seq_range.start + 2),
        Const(seq_range.start + 3, vec![LevelExpr::constant(1)]).expr(),
    );
    let rec_motive = lam(seq.clone(), pi(nat.clone(), sort0.clone()));
    let rec_nil = lam(nat.clone(), Id(nat.clone(), var(0), var(0)).expr());
    let rec_cons = lam(
        nat.clone(),
        lam(seq.clone(), lam(pi(nat.clone(), sort0.clone()), lam(nat.clone(),
            Sigma(Id(nat.clone(), var(0), var(0)).expr(), var(2).app(global(id_fn).app(var(1)))).expr()))),
    );
    let seq_ty = pi(seq.clone(), pi(nat.clone(), sort0.clone()));
    let seq_fn = {
        let ty = db.import(&seq_ty).unwrap();
        let body = db.import(&lam(seq.clone(), lam(nat.clone(),
            rec.clone().apps([rec_motive.clone(), rec_nil.clone(), rec_cons.clone(), var(1), var(0)])))).unwrap();
        db.add(0, Decl::Def(ty, body), 100_000).unwrap()
    };
    let build_seq = |n: usize| (0..n).fold(nil.clone(), |acc, _| cons.clone().apps([Zero.expr(), acc]));
    let s32 = build_seq(32);
    let s64 = build_seq(64);
    let pair_cost = |db: &mut Arena, s: &Expr| -> u64 {
        let before = db.steps;
        let lhs = db.import(&global(seq_fn).apps([s.clone(), a.clone()])).unwrap();
        let rhs = db.import(&rec.clone().apps([rec_motive.clone(), rec_nil.clone(), rec_cons.clone(), s.clone(), id_a.clone()])).unwrap();
        assert_eq!(db.def_eq(0, lhs, rhs, 100_000), Ok(true));
        db.steps - before
    };
    let c32 = pair_cost(&mut db, &s32);
    let c64 = pair_cost(&mut db, &s64);
    assert!(c64 <= c32 + 100, "Rec congruence should be O(1) in list length: c32={c32}, c64={c64}");

    // Negative Rec check: differing trailing arg must return Ok(false).
    let lhs = db.import(&global(seq_fn).apps([nil.clone(), a.clone()])).unwrap();
    let rhs = db.import(&rec.apps([rec_motive, rec_nil, rec_cons, nil, b.clone()])).unwrap();
    assert_eq!(db.def_eq(0, lhs, rhs, 100_000), Ok(false));

    // Val::Var / Val::App spelling: neutral applications under binders must
    // equate identical apps and reject different vars or arguments.
    let f = {
        let ty = db.import(&pi(nat.clone(), pi(nat.clone(), nat.clone()))).unwrap();
        global(db.add(0, Decl::Axiom(ty), 100_000).unwrap())
    };
    let ctx = vec![nat.clone(), nat];
    let app_same = f.clone().apps([var(1), var(0)]);
    let app_swap = f.apps([var(0), var(1)]);
    assert_eq!(db.agree(0, &ctx, &app_same, &app_same, &mut Fuel::new(10_000)), Ok(true));
    assert_eq!(db.agree(0, &ctx, &app_same, &app_swap, &mut Fuel::new(10_000)), Ok(false));
}

#[test]
fn evaluate_nat_collapses_large_plus_and_tracks_unary_elim_nat() {
    let mut db = Arena::default();
    let nat = Nat.expr();
    let motive = Lam(nat.clone(), nat.clone()).expr();
    // Fast-path addition: `1_000_000_000 + 42` produces `Val::Plus(1_000_000_000, thunk(42))`.
    // `evaluate_nat` must collapse it in O(1) steps without peeling one `Succ` at a time.
    let add_step = Lam(nat.clone(), Lam(nat.clone(), Succ(Var(0).expr()).expr()).expr()).expr();
    let big_sum = ElimNat(motive.clone(), NatLit(42).expr(), add_step, NatLit(1_000_000_000).expr()).expr();
    let before_steps = db.steps;
    let before_unary = db.unary_nat_steps;
    let out = db.evaluate_nat(0, &[], &big_sum, &mut Fuel::new(10_000)).unwrap();
    assert_eq!(out, NatLit(1_000_000_042).expr());
    assert!(db.steps - before_steps < 500, "evaluate_nat took {} steps", db.steps - before_steps);
    assert_eq!(db.unary_nat_steps - before_unary, 0, "fast-path add must not count as unary");

    // Non-fast-path unary `ElimNat` (`λ _ ih => Succ(Succ(ih))` on 200) must be tracked.
    let double_step = Lam(nat.clone(), Lam(nat, Succ(Succ(Var(0).expr()).expr()).expr()).expr()).expr();
    let doubled = ElimNat(motive, Zero.expr(), double_step, NatLit(200).expr()).expr();
    db.unary_nat_max_lit = 0;
    let before_unary = db.unary_nat_steps;
    let out = db.evaluate_nat(0, &[], &doubled, &mut Fuel::new(100_000)).unwrap();
    assert_eq!(out, NatLit(400).expr());
    assert!(db.unary_nat_steps - before_unary >= 100, "expected unary counter to fire");
    assert_eq!(db.unary_nat_max_lit, 200);
}

