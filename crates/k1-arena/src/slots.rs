//! Checked declarations by slot. A driver that knows the final numbering can
//! leave slots vacant and publish into them later.
//!
//! A declaration is always checked against the slots before its own, whether it
//! is published in order or not. So references still only go backwards, and
//! nothing can refer to a slot while it is vacant.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Prefix {
    slots: Vec<Option<check::Entry>>,
    /// What comes after each open slot, innermost last. See [Arena::open].
    later: Vec<Later>,
}
/// The slots from `end` on. Those before it, back to the open one, are vacant.
#[derive(Clone)]
struct Later { end: usize, slots: Vec<Option<check::Entry>> }

impl Prefix {
    pub fn len(&self) -> usize { self.slots.len() }
    #[cfg(test)]
    pub fn is_empty(&self) -> bool { self.slots.is_empty() }
    pub fn get(&self, i: usize) -> Option<&check::Entry> { self.slots.get(i)?.as_ref() }
    pub fn get_mut(&mut self, i: usize) -> Option<&mut check::Entry> { self.slots.get_mut(i)?.as_mut() }
    /// Whether `count` new consecutive entries fit before the next later segment.
    pub fn fits(&self, count: usize) -> bool {
        self.later.last().is_none_or(|l| self.len().checked_add(count).is_some_and(|end| end <= l.end))
    }
    /// Fails if the next slot is taken by something published before.
    pub fn push(&mut self, entry: check::Entry) -> Result<()> {
        if self.later.last().is_some_and(|l| self.len() >= l.end) { return Err(Error::InvalidBlock) }
        self.slots.push(Some(entry));
        Ok(())
    }
    pub fn truncate(&mut self, len: usize) { self.slots.truncate(len) }
    pub fn since(&self, base: usize) -> impl Iterator<Item = &check::Entry> { self.slots[base..].iter().flatten() }
    pub fn since_mut(&mut self, base: usize) -> impl Iterator<Item = &mut check::Entry> { self.slots[base..].iter_mut().flatten() }
    /// Add vacant slots before `end`, up to the first that is taken.
    fn leave(&mut self, end: usize) {
        let end = self.later.last().map_or(end, |l| end.min(l.end));
        self.slots.resize_with(self.len().max(end), || None);
    }
}

impl std::ops::Index<usize> for Prefix {
    type Output = check::Entry;
    fn index(&self, i: usize) -> &check::Entry { self.get(i).expect("published slot") }
}

impl Arena {
    pub fn is_vacant(&self, id: u32) -> bool { self.prefix.get(id as usize).is_none() }

    /// Leave the slots before `end` vacant.
    pub fn leave(&mut self, end: u32) {
        self.checkpoint = None;
        self.prefix.leave(end as usize);
    }

    /// Go back to a vacant slot. Until [Arena::close], this is an arena that
    /// ends just before it, so what is added next goes there. It must fit in
    /// the vacant slots: later ones can refer to those that are taken.
    pub fn open(&mut self, id: u32) -> Result<()> {
        let from = id as usize;
        if from >= self.prefix.len() || !self.is_vacant(id) { return Err(Error::InvalidBlock) }
        self.checkpoint = None;
        let gap = self.prefix.slots[from..].iter().take_while(|e| e.is_none()).count();
        let slots = self.prefix.slots.split_off(from + gap);
        self.prefix.slots.truncate(from);
        self.prefix.later.push(Later { end: from + gap, slots });
        Ok(())
    }

    /// Put the slots after the last one that was opened back.
    pub fn close(&mut self) -> Result<()> {
        let Later { end, mut slots } = self.prefix.later.pop().ok_or(Error::InvalidBlock)?;
        self.checkpoint = None;
        self.prefix.slots.resize_with(end, || None);
        self.prefix.slots.append(&mut slots);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use check::Decl;

    fn nat(db: &mut Arena) -> ExprId { db.make(Nat, &[]).unwrap() }

    #[test]
    fn a_vacant_slot_is_unknown_until_it_is_filled() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        db.leave(2);
        let first = db.constant(0, &[]).unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, first), 1000), Err(Error::Unknown(0)));
        assert_eq!(db.decl_type(0), Err(Error::Unknown(0)));
        let zero = db.make(Zero, &[]).unwrap();
        db.open(0).unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, zero), 1000), Ok(0));
        db.close().unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, first), 1000), Ok(2));
        assert_eq!(db.def_eq(0, first, zero, 1000), Ok(true));
        assert!(db.is_vacant(1) && !db.is_vacant(2));
        assert!(db.open(0).is_err() && db.open(3).is_err());
    }

    #[test]
    fn a_filled_slot_cannot_use_a_later_one() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        db.leave(1);
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(1));
        let (own, next) = (db.constant(0, &[]).unwrap(), db.constant(1, &[]).unwrap());
        db.open(0).unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, next), 1000), Err(Error::Unknown(1)));
        assert_eq!(db.add(0, Decl::Def(ty, own), 1000), Err(Error::Unknown(0)));
        db.close().unwrap();
        assert!(db.is_vacant(0) && !db.is_vacant(1));
    }

    #[test]
    fn what_does_not_fit_is_refused() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        db.leave(1);
        db.add(0, Decl::Axiom(ty), 1000).unwrap();
        db.open(0).unwrap();
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(0));
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Err(Error::InvalidBlock));
        db.leave(5);
        db.close().unwrap();
        assert!(!db.is_vacant(0) && !db.is_vacant(1) && db.is_vacant(2));
        assert_eq!(db.close(), Err(Error::InvalidBlock));
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(2));
    }

    #[test]
    fn opened_slots_close_in_turn() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        db.leave(4);
        db.add(0, Decl::Axiom(ty), 1000).unwrap();
        db.open(3).unwrap();
        db.open(1).unwrap();
        for i in 1..3 { assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(i)); }
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Err(Error::InvalidBlock));
        db.close().unwrap();
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(3));
        db.close().unwrap();
        assert_eq!((0..5).map(|i| db.is_vacant(i)).collect::<Vec<_>>(), [true, false, false, false, false]);
    }
}
