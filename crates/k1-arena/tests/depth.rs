#[path = "../../k1/tests/common/mod.rs"]
mod common;
mod build;
use k1::{Error, wire::Limits};
use k1_arena::replay_with_interning;

#[test]
fn binary_and_computed_successors() {
    for intern in [false, true] {
        let replay = |bytes: &[u8]| replay_with_interning(bytes, Limits::default(), intern);
        for digits in 6..=8 {
            replay(&common::binary(digits)).unwrap();
        }
        replay(&common::fold(255, false)).unwrap();
        replay(&common::fold(255, true)).unwrap();
        // Nested recursion doesn't use the Rust stack.
        replay(&common::fold(10_000, true)).unwrap();
    }
}

#[test]
fn atom_boundaries_in_both_modes() {
    use k1_arena::{Arena, Tag, check::Decl};
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let nat = db.make(Tag::Nat, &[]).unwrap();
        let zero = db.make(Tag::Zero, &[]).unwrap();
        assert_eq!(db.add(0, Decl::Def(nat, zero), 1), Err(Error::Fuel));
        assert_eq!(db.add(0, Decl::Def(nat, zero), 20), Ok(0));
        let c = db.constant(0, &[]).unwrap();
        let body = (0..159).fold(c, |x, _| db.make(Tag::Succ, &[x]).unwrap());
        let deeper = db.make(Tag::Succ, &[body]).unwrap();
        let gas = Limits::default().fuel;
        assert_eq!(db.add(0, Decl::Def(nat, deeper), gas), Err(Error::Depth));
        assert_eq!(db.add(0, Decl::Def(nat, body), gas), Ok(1));
    }
}

/// Each function starts from the one before, so finding out what one packs its
/// answers with asks the same of all others, each on top of the last on the
/// stack. Those that need too many get no shortcut, and still work.
#[test]
fn few_shortcuts_are_built_on_each_other() {
    use build::*;
    let mut db = k1_arena::Arena::new(true);
    let h = Halving::new(&mut db);
    let zero = h.make(lit(0), 0);
    let mut base = zero.clone();
    let fast: Vec<bool> = (0..100).map(|_| {
        let id = insert(&mut db, &h.digit(base.clone()), GAS).unwrap().start;
        // (0, no), but only after asking `digit(1)` for a half.
        let half = con(h.pair + 2).app(con(id).app(lit(1)));
        let pair = || con(h.pair);
        base = k1::Node::ElimNat(lam(nat(), pair()), zero.clone(), lam(nat(), lam(pair(), zero.clone())), half).expr();
        db.shortcut(id)
    }).collect();
    assert!(fast[10] && !fast[99]);
    assert_eq!(same(&mut db, &base, &zero), Ok(true));
}
