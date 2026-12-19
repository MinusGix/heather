#[path = "../../k1/tests/common/mod.rs"]
mod common;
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
        assert_eq!(replay(&common::fold(10_000, true)), Err(Error::Depth));
    }
}

#[test]
fn atom_boundaries_in_both_modes() {
    use k1_arena::{Arena, Tag, check::Decl};
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let nat = db.make(Tag::Nat, &[]).unwrap();
        let zero = db.make(Tag::Zero, &[]).unwrap();
        assert_eq!(db.add(0, Decl::Def(nat, zero), 3), Err(Error::Fuel));
        assert_eq!(db.add(0, Decl::Def(nat, zero), 4), Ok(0));
        let c = db.constant(0, &[]).unwrap();
        let body = (0..159).fold(c, |x, _| db.make(Tag::Succ, &[x]).unwrap());
        let deeper = db.make(Tag::Succ, &[body]).unwrap();
        let gas = Limits::default().fuel;
        assert_eq!(db.add(0, Decl::Def(nat, deeper), gas), Err(Error::Depth));
        assert_eq!(db.add(0, Decl::Def(nat, body), gas), Ok(1));
    }
}
