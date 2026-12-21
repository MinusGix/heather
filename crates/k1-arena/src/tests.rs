use super::*;
use k1::{Fuel, LevelExpr, Node::*};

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
            let slots: Vec<_> = (0..12).collect();
            let (15, check::Decl::Axiom(decoded)) = db.decode_local(&bytes, &slots).unwrap() else {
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
