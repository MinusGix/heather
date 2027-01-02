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
    /// Bit `i` is set iff `i < slots.len() && slots[i].is_some()`.
    occupied: Vec<u64>,
    /// Visible prefix length (`active <= limit` and `active <= slots.len()`).
    active: usize,
    /// Exclusive upper bound of the current open gap, or `usize::MAX` when closed.
    limit: usize,
    /// Saved `(active, limit)` from enclosing [Arena::open] scopes, innermost last.
    later: Vec<(usize, usize)>,
}

impl Default for Prefix {
    fn default() -> Self {
        Self { slots: Vec::new(), occupied: Vec::new(), active: 0, limit: usize::MAX, later: Vec::new() }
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
    fn clear_occupied_range(&mut self, start: usize, end: usize) {
        if start >= end || self.occupied.is_empty() { return }
        let first = start >> 6;
        if first >= self.occupied.len() { return }
        let last = (end - 1) >> 6;
        let lo = start & 63;
        let hi = end & 63;
        if first == last {
            let mask = if hi == 0 { !0u64 << lo } else { (!0u64 << lo) & ((1u64 << hi) - 1) };
            self.occupied[first] &= !mask;
            return;
        }
        self.occupied[first] &= (1u64 << lo) - 1;
        let mid_end = last.min(self.occupied.len());
        if first + 1 < mid_end {
            self.occupied[first + 1..mid_end].fill(0);
        }
        if last < self.occupied.len() {
            if hi == 0 {
                self.occupied[last] = 0;
            } else {
                self.occupied[last] &= !((1u64 << hi) - 1);
            }
        }
    }
    /// First index `i` in `from..end` with `slots[i].is_some()`, or `end` if all are vacant.
    fn next_occupied(&self, from: usize, end: usize) -> usize {
        let capped = end.min(self.occupied.len() << 6);
        if from >= capped { return end }
        let mut w = from >> 6;
        let last_w = (capped - 1) >> 6;
        let mut bits = self.occupied[w] & (!0u64 << (from & 63));
        loop {
            if bits != 0 {
                let idx = (w << 6) + bits.trailing_zeros() as usize;
                return idx.min(end);
            }
            if w == last_w { return end }
            w += 1;
            bits = self.occupied[w];
        }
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
        let word = self.active >> 6;
        if word >= self.occupied.len() {
            self.occupied.resize(word + 1, 0);
        }
        self.occupied[word] |= 1u64 << (self.active & 63);
        self.active += 1;
        Ok(())
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.active { return }
        self.clear_occupied_range(len, self.active);
        if self.later.is_empty() {
            self.slots.truncate(len);
            self.occupied.truncate(len.div_ceil(64));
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
        let next = self.prefix.next_occupied(from, self.prefix.active);
        self.prefix.later.push((self.prefix.active, self.prefix.limit));
        self.prefix.active = from;
        self.prefix.limit = next;
        Ok(())
    }

    /// Put the slots after the last one that was opened back.
    pub fn close(&mut self) -> Result<()> {
        let (active, limit) = self.prefix.later.pop().ok_or(Error::InvalidBlock)?;
        self.checkpoint = None;
        self.prefix.active = active;
        self.prefix.limit = limit;
        if !self.vm_open_code.is_empty() {
            self.vm_open_code.clear();
            self.vm_open_max = 0;
        }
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

    #[test]
    fn occupied_bitset_matches_slots_across_word_boundaries() {
        let mut db = Arena::new(true);
        let ty = nat(&mut db);
        let zero = db.make(Zero, &[]).unwrap();
        let check_bitset = |db: &Arena| {
            for i in 0..db.prefix.slots.len() {
                let expected = db.prefix.slots[i].is_some();
                let bit = db.prefix.occupied.get(i >> 6).is_some_and(|w| (w & (1u64 << (i & 63))) != 0);
                assert_eq!(bit, expected, "mismatch at slot {i}");
            }
        };
        // Populate sparse slots straddling 64-bit word boundaries: 0, 63, 64, 65, 127, 128, 195.
        for &target in &[0u32, 63, 64, 65, 127, 128, 195] {
            db.leave(target);
            assert_eq!(db.add(0, Decl::Def(ty, zero), 1000), Ok(target));
        }
        check_bitset(&db);
        // Open gap 1..63 (must hit slot 63), fill 1 and 62, verify 63 rejects.
        db.open(1).unwrap();
        assert_eq!(db.prefix.limit, 63);
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(1));
        db.leave(62);
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(62));
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Err(Error::InvalidBlock));
        db.close().unwrap();
        check_bitset(&db);
        // Open gap 66..127 across word boundary, fill 66..127, rollback 64..127 inside open scope.
        db.open(66).unwrap();
        assert_eq!(db.prefix.limit, 127);
        for s in 66..127 {
            assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(s));
        }
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Err(Error::InvalidBlock));
        db.prefix.truncate(70);
        check_bitset(&db);
        db.close().unwrap();
        check_bitset(&db);
        // Re-open 70 and verify limit is still 127.
        db.open(70).unwrap();
        assert_eq!(db.prefix.limit, 127);
        db.close().unwrap();
        // Open gap 129..195, fill 190, truncate whole prefix down to 64 (exact word boundary).
        db.open(129).unwrap();
        assert_eq!(db.prefix.limit, 195);
        db.leave(190);
        assert_eq!(db.add(0, Decl::Axiom(ty), 1000), Ok(190));
        db.close().unwrap();
        db.prefix.truncate(64);
        check_bitset(&db);
        assert_eq!(db.prefix.next_occupied(0, 64), 0);
        assert_eq!(db.prefix.next_occupied(2, 64), 62);
        assert_eq!(db.prefix.next_occupied(63, 64), 63);
    }
}
