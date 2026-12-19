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
                Var(3),Const(0,vec![]),Nat,Zero,NatLit(u64::MAX-seed as u64),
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
            let x = db.import(&e).unwrap();
            assert_eq!(db.view(x).loose_bvars as u64, e.loose_bvars());
            let bytes = db.encode(x);
            let (copy, y) = Arena::decode(&bytes).unwrap();
            assert_eq!(copy.encode(y), bytes);
            assert_eq!(copy.export(y), e);
            let mut f = Fuel::new(10000);
            let s = db.shift(x, 3, 0).unwrap();
            assert_eq!(db.export(s), f.shift(&e, 3, 0).unwrap());
            let t = db.subst(x, v).unwrap();
            assert_eq!(db.export(t), f.sub(&e, &arg).unwrap());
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
    assert_eq!(db.view(closed).loose_bvars, 0);
    let copy = db.import(&db.export(closed)).unwrap();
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
    let bytes = db.encode(x);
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
