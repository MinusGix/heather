#![forbid(unsafe_code)]
//! Filling a vacant slot must never change what a later one refers to.
use k1::{CtorDecl, Error, Expr, FieldDecl, LevelExpr as L, Node::*};
use k1_arena::{Arena, check::{self as nominal, Decl}};
const GAS: u64 = 1_000_000;

fn nat() -> Expr { Nat.expr() }
fn v(i: u32) -> Expr { Var(i).expr() }
fn con(i: u32) -> Expr { Const(i, vec![]).expr() }
fn lit(n: u64) -> Expr { NatLit(n).expr() }
fn lam(b: Expr) -> Expr { Lam(nat(), b).expr() }
fn nats(b: Expr) -> Expr { Pi(nat(), b).expr() }

fn def(db: &mut Arena, ty: &Expr, body: &Expr) -> k1::Result<u32> {
    let (ty, body) = (db.import(ty).unwrap(), db.import(body).unwrap());
    db.add(0, Decl::Def(ty, body), GAS)
}
fn same(db: &mut Arena, a: &Expr, b: &Expr) -> k1::Result<bool> {
    let (a, b) = (db.import(a).unwrap(), db.import(b).unwrap());
    db.def_eq(0, a, b, GAS)
}
fn refl(db: &mut Arena, a: &Expr, b: &Expr) -> k1::Result<u32> {
    let ty = db.import(&Id(nat(), a.clone(), b.clone()).expr()).unwrap();
    let body = db.import(&Refl(nat(), a.clone()).expr()).unwrap();
    db.add(0, Decl::Theorem(ty, body), GAS)
}

#[test]
fn a_later_slot_cannot_be_taken_again() {
    let mut db = Arena::new(true);
    db.leave(1);
    assert_eq!(def(&mut db, &nat(), &lit(0)), Ok(1));
    // Slot 2 proves that slot 1 is 0. With another number in slot 1 it would
    // prove 1 = 0.
    assert_eq!(refl(&mut db, &con(1), &lit(0)), Ok(2));
    db.open(0).unwrap();
    assert_eq!(def(&mut db, &nat(), &lit(1)), Ok(0));
    assert_eq!(def(&mut db, &nat(), &lit(1)), Err(Error::InvalidBlock));
    db.close().unwrap();
    assert_eq!((db.open(0), db.open(1)), (Err(Error::InvalidBlock), Err(Error::InvalidBlock)));
    assert_eq!(same(&mut db, &con(1), &lit(0)), Ok(true));
    let one_is_zero = db.import(&Id(nat(), lit(1), lit(0)).expr()).unwrap();
    let p = db.import(&con(2)).unwrap();
    assert_eq!(db.add(0, Decl::Theorem(one_is_zero, p), GAS), Err(Error::Mismatch));
}

fn mul() -> Expr {
    // mul = λ n y. elim n { 0 => 0, Succ _ with r => y + r }
    let add = |a: Expr, b: Expr| ElimNat(lam(nat()), b, lam(lam(Succ(v(0)).expr())), a).expr();
    lam(lam(ElimNat(lam(nat()), lit(0), lam(lam(add(v(2), v(0)))), v(1)).expr()))
}

#[test]
fn a_slot_never_gets_the_shortcut_of_another() {
    let mut db = Arena::new(true);
    db.leave(1);
    let ty = nats(nats(nat()));
    assert_eq!(def(&mut db, &ty, &mul()), Ok(1));
    assert!(db.shortcut(1));
    // Without `close`, slot 1 stays out of reach. A constant function there
    // would be computed as a product.
    db.open(0).unwrap();
    let seven = lam(lam(lit(7)));
    assert_eq!(def(&mut db, &ty, &seven), Ok(0));
    assert_eq!(def(&mut db, &ty, &seven), Err(Error::InvalidBlock));
    db.close().unwrap();
    let call = |f: u32| con(f).app(lit(6)).app(lit(7));
    assert_eq!((same(&mut db, &call(0), &lit(7)), same(&mut db, &call(0), &lit(42))), (Ok(true), Ok(false)));
    assert_eq!(same(&mut db, &call(1), &lit(42)), Ok(true));
}

/// Whatever a block fails at, the rules of a type published later stay.
#[test]
fn a_refused_block_leaves_later_types_alone() {
    let bits = block(false, vec![], vec![(vec![], vec![]), (vec![], vec![])]);
    let rec = Const(4, vec![L::zero()]).expr().apps([Lam(con(1), nat()).expr(), lit(3), lit(4), con(2)]);
    let mut refused = 0;
    for gas in 0..100 {
        let mut db = Arena::new(true);
        db.leave(1);
        assert_eq!(add(&mut db, &bits, GAS), Ok(1..5));
        db.open(0).unwrap();
        match add(&mut db, &bits, gas) {
            Err(Error::Fuel) => refused += 1,
            e => assert_eq!(e, Err(Error::InvalidBlock)),
        }
        db.close().unwrap();
        assert!(db.is_vacant(0));
        assert_eq!(same(&mut db, &rec, &lit(3)), Ok(true), "fuel {gas}");
    }
    assert!((1..100).contains(&refused));
}

fn block(eta: bool, indices: Vec<Expr>, ctors: Vec<(Vec<FieldDecl>, Vec<Expr>)>) -> k1::IndBlock {
    let ctors = ctors.into_iter().map(|(fields, result_indices)| CtorDecl { fields, result_indices }).collect();
    k1::IndBlock { eta, univ_params: 0, params: vec![], members: vec![k1::IndDecl { indices, sort: L::zero(), ctors }] }
}
fn add(db: &mut Arena, b: &k1::IndBlock, gas: u64) -> k1::Result<std::ops::Range<u32>> {
    let fields = |db: &mut Arena, xs: &[FieldDecl]| xs.iter().map(|f| match f {
        FieldDecl::Plain(t) => nominal::FieldDecl::Plain(db.import(t).unwrap()),
        FieldDecl::Rec { member, tele, indices } => nominal::FieldDecl::Rec { member: *member,
            tele: tele.iter().map(|t| db.import(t).unwrap()).collect(), indices: indices.iter().map(|t| db.import(t).unwrap()).collect() },
    }).collect();
    let members = b.members.iter().map(|m| nominal::IndDecl { sort: m.sort.clone(),
        indices: m.indices.iter().map(|t| db.import(t).unwrap()).collect(),
        ctors: m.ctors.iter().map(|c| nominal::CtorDecl { fields: fields(db, &c.fields),
            result_indices: c.result_indices.iter().map(|t| db.import(t).unwrap()).collect() }).collect() }).collect();
    db.add_ind(&nominal::IndBlock { eta: b.eta, univ_params: 0, params: vec![], members }, gas)
}

#[test]
fn a_filled_slot_ignores_later_shortcuts() {
    let mut db = Arena::new(true);
    let bit = add(&mut db, &block(false, vec![], vec![(vec![], vec![]), (vec![], vec![])]), GAS).unwrap().start;
    let pair = add(&mut db, &block(true, vec![], vec![(vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(bit))], vec![])]), GAS).unwrap().start;
    let tail = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![v(1)] };
    let word = add(&mut db, &block(false, vec![nat()], vec![(vec![], vec![lit(0)]),
        (vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(bit)), tail], vec![Succ(v(2)).expr()])]), GAS).unwrap().start;
    let vacant = word + 4;
    db.leave(vacant + 1);
    // step p = if p.snd then (Succ p.fst, no) else (p.fst, yes)
    let make = |q: Expr, b: Expr| con(pair + 1).app(q).app(b);
    let (fst, snd) = (con(pair + 2).app(v(0)), con(pair + 3).app(v(0)));
    let step = Const(bit + 3, vec![L::zero()]).expr().app(Lam(con(bit), con(pair)).expr())
        .app(make(fst.clone(), con(bit + 2))).app(make(Succ(fst).expr(), con(bit + 1))).app(snd);
    let digit = lam(ElimNat(lam(con(pair)), make(lit(0), con(bit + 1)), lam(Lam(con(pair), step).expr()), v(0)).expr());
    let at = def(&mut db, &nats(con(pair)), &digit).unwrap();
    assert!(db.shortcut(at), "digit");
    db.open(vacant).unwrap();
    // zeros n x: a word of n zeros, which has the type of `ofNat`.
    let ty = nats(nats(con(word).app(v(1))));
    let zeros = lam(lam(ElimNat(lam(con(word).app(v(0))), con(word + 1),
        lam(Lam(con(word).app(v(0)), con(word + 2).app(v(1)).app(con(bit + 1)).app(v(0))).expr()), v(1)).expr()));
    assert_eq!(def(&mut db, &ty, &zeros), Ok(vacant));
    db.close().unwrap();
}
