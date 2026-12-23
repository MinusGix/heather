//! Checked declarations by slot. A driver that knows the final numbering can
//! leave slots vacant and publish into them later.
//!
//! A declaration is always checked against the slots before its own, whether it
//! is published in order or not. So references still only go backwards, and
//! nothing can refer to a slot while it is vacant.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Prefix(Vec<Option<check::Entry>>);

impl Prefix {
    pub fn len(&self) -> usize { self.0.len() }
    #[cfg(test)]
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn get(&self, i: usize) -> Option<&check::Entry> { self.0.get(i)?.as_ref() }
    pub fn push(&mut self, entry: check::Entry) { self.0.push(Some(entry)) }
    pub fn truncate(&mut self, len: usize) { self.0.truncate(len) }
    pub fn since(&self, base: usize) -> impl Iterator<Item = &check::Entry> { self.0[base..].iter().flatten() }
    pub fn since_mut(&mut self, base: usize) -> impl Iterator<Item = &mut check::Entry> { self.0[base..].iter_mut().flatten() }
}

impl std::ops::Index<usize> for Prefix {
    type Output = check::Entry;
    fn index(&self, i: usize) -> &check::Entry { self.get(i).expect("published slot") }
}

/// The slots after the one that is open. See [Arena::open].
#[must_use]
pub struct Later {
    from: usize,
    entries: Vec<Option<check::Entry>>,
}

impl Arena {
    pub fn is_vacant(&self, id: u32) -> bool { self.prefix.get(id as usize).is_none() }

    /// Leave the slots before `end` vacant.
    pub fn leave(&mut self, end: u32) {
        self.checkpoint = None;
        let end = self.prefix.len().max(end as usize);
        self.prefix.0.resize_with(end, || None);
    }

    /// Go back to a vacant slot. Until [Arena::close], this is an arena that
    /// ends just before it, so what is added next goes there.
    pub fn open(&mut self, id: u32) -> Result<Later> {
        let from = id as usize;
        if from >= self.prefix.len() || !self.is_vacant(id) { return Err(Error::InvalidBlock) }
        self.checkpoint = None;
        Ok(Later { from, entries: self.prefix.0.split_off(from) })
    }

    /// Put the later slots back. What was added must fit in vacant slots.
    pub fn close(&mut self, later: Later) -> Result<()> {
        let Later { from, mut entries } = later;
        let added = self.prefix.len().checked_sub(from).ok_or(Error::InvalidBlock)?;
        self.checkpoint = None;
        let fits = entries.len() >= added && entries[..added].iter().all(Option::is_none);
        if fits { entries.drain(..added); } else {
            // Later slots can have shortcuts and kinds of their own, but no
            // vacant one has. Only a slot that is taken twice loses both.
            for id in from as u32..(from + added) as u32 {
                self.kinds.remove(&id);
                self.fast.remove(&id);
                self.words.remove(&id);
            }
            self.prefix.truncate(from);
            entries.iter_mut().take(added).for_each(|e| *e = None);
        }
        self.prefix.0.append(&mut entries);
        if fits { Ok(()) } else { Err(Error::InvalidBlock) }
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
        let later = db.open(0).unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, zero), 1000), Ok(0));
        db.close(later).unwrap();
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
        let later = db.open(0).unwrap();
        assert_eq!(db.add(0, Decl::Def(ty, next), 1000), Err(Error::Unknown(1)));
        assert_eq!(db.add(0, Decl::Def(ty, own), 1000), Err(Error::Unknown(0)));
        db.close(later).unwrap();
        assert!(db.is_vacant(0) && !db.is_vacant(1));
    }

    #[test]
    fn what_does_not_fit_is_dropped() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        db.leave(1);
        db.add(0, Decl::Axiom(ty), 1000).unwrap();
        let later = db.open(0).unwrap();
        for _ in 0..2 { db.add(0, Decl::Axiom(ty), 1000).unwrap(); }
        assert_eq!(db.close(later), Err(Error::InvalidBlock));
        assert!(db.is_vacant(0) && db.is_vacant(1));
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(2));
    }
}
