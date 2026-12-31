//! Checked declarations by slot. A driver that knows the final numbering can
//! leave slots vacant and publish into them later.
//!
//! A declaration is always checked against the slots before its own, whether it
//! is published in order or not. So references still only go backwards, and
//! nothing can refer to a slot while it is vacant.
use super::*;

#[derive(Clone)]
pub(super) struct Prefix {
    slots: Vec<Option<check::Entry>>,
    /// Visible prefix length (`active <= limit` and `active <= slots.len()`).
    active: usize,
    /// Exclusive upper bound of the current open gap, or `usize::MAX` when closed.
    limit: usize,
    /// Saved `(active, limit)` from enclosing [Arena::open] scopes, innermost last.
    later: Vec<(usize, usize)>,
}

impl Default for Prefix {
    fn default() -> Self {
        Self { slots: Vec::new(), active: 0, limit: usize::MAX, later: Vec::new() }
    }
}

impl Prefix {
    pub fn len(&self) -> usize { self.active }
    pub fn is_empty(&self) -> bool { self.active == 0 }
    pub fn get(&self, i: usize) -> Option<&check::Entry> {
        (i < self.active).then(|| self.slots.get(i)?.as_ref()).flatten()
    }
    pub fn get_mut(&mut self, i: usize) -> Option<&mut check::Entry> {
        (i < self.active).then(|| self.slots.get_mut(i)?.as_mut()).flatten()
    }
    /// Whether `count` new consecutive entries fit before the next later segment.
    pub fn fits(&self, count: usize) -> bool {
        self.active.checked_add(count).is_some_and(|end| end <= self.limit)
    }
    /// Fails if the next slot is taken by something published before.
    pub fn push(&mut self, entry: check::Entry) -> Result<()> {
        if self.active >= self.limit { return Err(Error::InvalidBlock) }
        if self.active < self.slots.len() {
            debug_assert!(self.slots[self.active].is_none());
            self.slots[self.active] = Some(entry);
        } else {
            self.slots.push(Some(entry));
        }
        self.active += 1;
        Ok(())
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.active { return }
        if self.later.is_empty() {
            self.slots.truncate(len);
        } else {
            self.slots[len..self.active].fill(None);
        }
        self.active = len;
    }
    pub fn since(&self, base: usize) -> impl Iterator<Item = &check::Entry> {
        self.slots[base..self.active].iter().flatten()
    }
    pub fn since_mut(&mut self, base: usize) -> impl Iterator<Item = &mut check::Entry> {
        self.slots[base..self.active].iter_mut().flatten()
    }
    /// Add vacant slots before `end`, up to the first that is taken.
    fn leave(&mut self, end: usize) {
        let end = end.min(self.limit);
        if end > self.active {
            if end > self.slots.len() {
                self.slots.resize_with(end, || None);
            }
            self.active = end;
        }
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
        if from >= self.prefix.active || !self.is_vacant(id) { return Err(Error::InvalidBlock) }
        self.checkpoint = None;
        let gap = self.prefix.slots[from..self.prefix.active].iter().take_while(|e| e.is_none()).count();
        self.prefix.later.push((self.prefix.active, self.prefix.limit));
        self.prefix.active = from;
        self.prefix.limit = from + gap;
        Ok(())
    }

    /// Put the slots after the last one that was opened back.
    pub fn close(&mut self) -> Result<()> {
        let (active, limit) = self.prefix.later.pop().ok_or(Error::InvalidBlock)?;
        self.checkpoint = None;
        self.prefix.active = active;
        self.prefix.limit = limit;
        self.vm_open_code.clear();
        self.vm_open_max = 0;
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

    #[test]
    fn cursor_open_truncate_and_nested_gaps() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        let zero = db.make(Zero, &[]).unwrap();
        db.leave(4);
        assert_eq!(db.add(0, Decl::Def(ty, zero), 1000), Ok(4));
        // Open gap 0..4, leave 0..2 vacant, publish slot 2, then rewind via truncate.
        db.open(0).unwrap();
        db.leave(2);
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(2));
        db.prefix.truncate(1);
        assert!(db.is_vacant(1) && db.is_vacant(2));
        assert_eq!(db.add(0, Decl::Def(ty, zero), 1000), Ok(1));
        db.close().unwrap();
        // Slot 4 must still be intact and slot 2 must remain vacant after rollback inside gap.
        assert!(db.is_vacant(0) && !db.is_vacant(1) && db.is_vacant(2) && db.is_vacant(3) && !db.is_vacant(4));
        let c1 = db.constant(1, &[]).unwrap();
        let c4 = db.constant(4, &[]).unwrap();
        assert_eq!(db.def_eq(0, c1, c4, 1000), Ok(true));
    }
}
