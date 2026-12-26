#![forbid(unsafe_code)]
//! Filling a vacant slot must never change what a later one refers to.
mod build;
use build::*;
use k1::{Error, FieldDecl, LevelExpr as L, Node::*};
use k1_arena::Arena;

#[test]
fn a_later_slot_cannot_be_taken_again() {
    let mut db = Arena::new(true);
    db.leave(1);
    let refl = |a| Refl(nat(), a).expr();
    let equal = |a, b| Id(nat(), a, b).expr();
    assert_eq!(insert(&mut db, &def(nat(), lit(0)), GAS), Ok(1..2));
    // Slot 2 proves that slot 1 is 0. With another number in slot 1 it would
    // prove 1 = 0.
    assert_eq!(insert(&mut db, &theorem(equal(con(1), lit(0)), refl(con(1))), GAS), Ok(2..3));
    db.open(0).unwrap();
    assert_eq!(insert(&mut db, &def(nat(), lit(1)), GAS), Ok(0..1));
    assert_eq!(insert(&mut db, &def(nat(), lit(1)), GAS), Err(Error::InvalidBlock));
    db.close().unwrap();
    assert_eq!((db.open(0), db.open(1)), (Err(Error::InvalidBlock), Err(Error::InvalidBlock)));
    assert_eq!(same(&mut db, &con(1), &lit(0)), Ok(true));
    assert_eq!(insert(&mut db, &theorem(equal(lit(1), lit(0)), con(2)), GAS), Err(Error::Mismatch));
}

#[test]
fn a_slot_never_gets_the_shortcut_of_another() {
    let mut db = Arena::new(true);
    db.leave(1);
    let add = |a, b| ElimNat(lam(nat(), nat()), b, lam(nat(), lam(nat(), succ(v(0)))), a).expr();
    let mul = ElimNat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), add(v(2), v(0)))), v(1)).expr();
    let binary = |body| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));
    assert_eq!(insert(&mut db, &binary(mul), GAS), Ok(1..2));
    assert!(db.shortcut(1));
    // Without `close`, slot 1 stays out of reach. A constant function there
    // would be computed as a product.
    db.open(0).unwrap();
    assert_eq!(insert(&mut db, &binary(lit(7)), GAS), Ok(0..1));
    assert_eq!(insert(&mut db, &binary(lit(7)), GAS), Err(Error::InvalidBlock));
    db.close().unwrap();
    let call = |f: u32| con(f).apps([lit(6), lit(7)]);
    assert_eq!((same(&mut db, &call(0), &lit(7)), same(&mut db, &call(0), &lit(42))), (Ok(true), Ok(false)));
    assert_eq!(same(&mut db, &call(1), &lit(42)), Ok(true));
}

/// Whatever a block fails at, the rules of a type published later stay.
#[test]
fn a_refused_block_leaves_later_types_alone() {
    let rec = Const(4, vec![L::zero()]).expr().apps([lam(con(1), nat()), lit(3), lit(4), con(2)]);
    let mut refused = 0;
    for gas in 0..100 {
        let mut db = Arena::new(true);
        db.leave(1);
        assert_eq!(insert(&mut db, &bits(), GAS), Ok(1..5));
        db.open(0).unwrap();
        match insert(&mut db, &bits(), gas) {
            Err(Error::Fuel) => refused += 1,
            e => assert_eq!(e, Err(Error::InvalidBlock)),
        }
        db.close().unwrap();
        assert!(db.is_vacant(0));
        assert_eq!(same(&mut db, &rec, &lit(3)), Ok(true), "fuel {gas}");
    }
    assert!((1..100).contains(&refused));
}

#[test]
fn a_filled_slot_ignores_later_shortcuts() {
    let mut db = Arena::new(true);
    let h = Halving::new(&mut db);
    let tail = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![v(1)] };
    let cons = vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(h.bit)), tail];
    let words = block(false, vec![nat()], vec![(vec![], vec![lit(0)]), (cons, vec![succ(v(2))])]);
    let word = insert(&mut db, &words, GAS).unwrap().start;
    let vacant = word + 4;
    db.leave(vacant + 1);
    let digit = insert(&mut db, &h.digit(h.make(lit(0), 0)), GAS).unwrap().start;
    assert!(db.shortcut(digit));
    db.open(vacant).unwrap();
    // A word of n zeros, for any x. It has the type of `ofNat`.
    let of = |n| con(word).app(n);
    let step = lam(nat(), lam(of(v(0)), con(word + 2).apps([v(1), con(h.bit + 1), v(0)])));
    let zeros = lam(nat(), lam(nat(), ElimNat(lam(nat(), of(v(0))), con(word + 1), step, v(1)).expr()));
    assert_eq!(insert(&mut db, &def(pi(nat(), pi(nat(), of(v(1)))), zeros), GAS), Ok(vacant..vacant + 1));
    db.close().unwrap();
}

/// Quoting a packed word while an earlier vacant slot is open must not refer to
/// an `of_nat` published after that slot.
#[test]
fn a_filled_slot_cannot_quote_a_later_of_nat() {
    let mut db = Arena::new(true);
    let h = Halving::new(&mut db);
    let digit = insert(&mut db, &h.digit(h.make(lit(0), 0)), GAS).unwrap().start;
    assert!(db.shortcut(digit));
    let tail = FieldDecl::Rec { member: 0, tele: vec![], indices: vec![v(1)] };
    let cons_fields = vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(h.bit)), tail];
    let words = block(false, vec![nat()], vec![(vec![], vec![lit(0)]), (cons_fields, vec![succ(v(2))])]);
    let word = insert(&mut db, &words, GAS).unwrap().start;
    let of = |n| con(word).app(n);
    let (nil, cons, rec) = (con(word + 1), con(word + 2), Const(word + 3, vec![L::zero()]).expr());
    let (b0, b1) = (con(h.bit + 1), con(h.bit + 2));
    // Identity map on words (recognized as `WordOp::Map`), so evaluating it packs the word.
    let motive = lam(nat(), lam(of(v(0)), of(v(1))));
    let map_step = lam(nat(), lam(con(h.bit), lam(of(v(1)), lam(of(v(2)), cons.apps([v(3), v(2), v(0)])))));
    let id_word_body = lam(nat(), lam(of(v(0)), rec.apps([motive, nil.clone(), map_step, v(1), v(0)])));
    let id_word = insert(&mut db, &def(pi(nat(), pi(of(v(0)), of(v(1)))), id_word_body), GAS).unwrap().start;
    assert!(db.word_shortcut(id_word));

    // Leave a vacant slot before `of_nat`.
    let vacant = id_word + 1;
    db.leave(vacant + 1);
    let half = con(h.pair + 2).app(con(digit).app(v(0)));
    let odd = con(h.pair + 3).app(con(digit).app(v(0)));
    let of_nat_step = lam(nat(), lam(pi(nat(), of(v(1))), lam(nat(), cons.apps([v(2), odd, v(1).app(half)]))));
    let of_nat_body = lam(nat(), ElimNat(lam(nat(), pi(nat(), of(v(1)))), lam(nat(), nil.clone()), of_nat_step, v(0)).expr());
    let of_nat = insert(&mut db, &def(pi(nat(), pi(nat(), of(v(1)))), of_nat_body), GAS).unwrap().start;
    assert!(db.word_shortcut(of_nat));

    let two_bits = cons.apps([lit(1), b1.clone(), cons.apps([lit(0), b0.clone(), nil.clone()])]);
    let call = con(id_word).apps([lit(2), two_bits.clone()]);
    // With `of_nat` visible, quoting the packed word uses `of_nat` for the tail.
    let call_id = db.import(&call).unwrap();
    let short_quoted = db.whnf(0, call_id, GAS).unwrap();
    assert_eq!(short_quoted, cons.apps([lit(1), b1, con(of_nat).apps([lit(1), lit(0)])]));

    // With the earlier vacant slot open, `of_nat` is hidden and must not leak into the quoted term.
    db.open(vacant).unwrap();
    let open_call = db.import(&call).unwrap();
    let quoted = db.whnf(0, open_call, GAS).unwrap();
    assert_eq!(quoted, two_bits);
    let quoted_id = db.import(&quoted).unwrap();
    assert_eq!(db.def_eq(0, quoted_id, quoted_id, GAS), Ok(true));
    assert_eq!(insert(&mut db, &def(of(lit(2)), quoted), GAS), Ok(vacant..vacant + 1));
    db.close().unwrap();
    assert_eq!(same(&mut db, &con(vacant), &con(of_nat).apps([lit(2), lit(1)])), Ok(true));
}
