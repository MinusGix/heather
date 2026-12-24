//! Tables beside the arena's terms. A term is a small number, so what is known
//! about it can sit at that place instead of in a hash table.
use crate::solve::ExprId;
use std::{cell::RefCell, rc::Rc};

const PAGE: usize = 256;

/// A value for some terms. Pages without any take no space.
pub(super) struct Table<T>(Vec<Option<Box<[Option<T>; PAGE]>>>);

impl<T> Default for Table<T> { fn default() -> Self { Self(vec![]) } }

impl<T> Table<T> {
    pub(super) fn get(&self, x: &ExprId) -> Option<&T> {
        self.0.get(x.index() / PAGE)?.as_ref()?[x.index() % PAGE].as_ref()
    }
    pub(super) fn clear(&mut self) { self.0.clear() }
    pub(super) fn contains_key(&self, x: &ExprId) -> bool { self.get(x).is_some() }
    pub(super) fn insert(&mut self, x: ExprId, value: T) {
        let page = x.index() / PAGE;
        if page >= self.0.len() { self.0.resize_with(page + 1, || None) }
        let page = self.0[page].get_or_insert_with(|| Box::new(std::array::from_fn(|_| None)));
        page[x.index() % PAGE] = Some(value);
    }
}

/// Terms with the filled holes put in. Filling another hole can't change one
/// without holes, so only undoing that drops all of them. Neither takes any
/// time: an entry has the number of when it was made.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct Filled { last: Vec<(u32, ExprId)>, now: u32, since: u32 }

impl Default for Filled { fn default() -> Self { Self { last: vec![], now: 1, since: 1 } } }

impl Filled {
    /// What `x` became. `open` tells whether a term has holes.
    pub(super) fn get(&self, x: ExprId, open: impl FnOnce(ExprId) -> bool) -> Option<ExprId> {
        let &(at, y) = self.last.get(x.index())?;
        (at == self.now || at >= self.since && !open(y)).then_some(y)
    }
    pub(super) fn insert(&mut self, x: ExprId, y: ExprId) {
        if x.index() >= self.last.len() { self.last.resize(x.index() + 1, (0, x)) }
        self.last[x.index()] = (self.now, y);
    }
    /// Another hole was filled.
    pub(super) fn more(&mut self) {
        self.now = self.now.checked_add(1).unwrap_or_else(|| { self.last.clear(); self.since = 1; 1 });
    }
    /// A hole was emptied or got another value, or IDs will be used again.
    pub(super) fn undone(&mut self) { self.more(); self.since = self.now }
    #[cfg(test)]
    pub(super) fn len(&self) -> usize { self.last.len() }
}

/// Sets of terms, for walks that visit each one once. Emptying one is free:
/// a term is in it if it has the current number.
#[derive(Default)]
pub(super) struct Marks { pages: Vec<Option<Box<[u32; PAGE]>>>, now: u32 }

impl Marks {
    pub(super) fn start(&mut self) {
        self.now = self.now.checked_add(1).unwrap_or_else(|| { self.pages.clear(); 1 });
    }
    /// Whether `x` is new.
    pub(super) fn insert(&mut self, x: ExprId) -> bool {
        let page = x.index() / PAGE;
        if page >= self.pages.len() { self.pages.resize_with(page + 1, || None) }
        let page = self.pages[page].get_or_insert_with(|| Box::new([0; PAGE]));
        std::mem::replace(&mut page[x.index() % PAGE], self.now) != self.now
    }
}

/// Keeps sets that walks are done with for the next ones.
#[derive(Clone, Default)]
pub(super) struct Walks(Rc<RefCell<Vec<Marks>>>);

pub(super) struct Seen { marks: Marks, home: Walks }

impl Walks {
    pub(super) fn start(&self) -> Seen {
        let mut marks = self.0.borrow_mut().pop().unwrap_or_default();
        marks.start();
        Seen { marks, home: self.clone() }
    }
}
impl Seen {
    /// Whether `x` is new.
    pub(super) fn insert(&mut self, x: ExprId) -> bool { self.marks.insert(x) }
    pub(super) fn contains(&self, x: &ExprId) -> bool {
        self.marks.pages.get(x.index() / PAGE).and_then(|p| p.as_ref()).is_some_and(|p| p[x.index() % PAGE] == self.marks.now)
    }
}
impl Drop for Seen {
    fn drop(&mut self) { self.home.0.borrow_mut().push(std::mem::take(&mut self.marks)) }
}

/// What the parts of a term became in one walk, by the part and the binders
/// above it. The next walk starts with a small empty table again, so that it
/// costs the same after any other.
#[derive(Default)]
pub(super) struct Rewritten { slots: Vec<Slot>, size: usize, used: usize, now: u32 }

/// It is free unless it has the current number.
#[derive(Clone, Copy)]
struct Slot { now: u32, cut: u32, x: ExprId, y: ExprId }

impl Rewritten {
    pub(super) fn start(&mut self) {
        (self.size, self.used) = (64, 0);
        self.now = self.now.checked_add(1).unwrap_or_else(|| { self.slots.clear(); 1 });
    }
    /// Where a part is, or the free slot where it belongs.
    fn slot(&self, x: ExprId, cut: u32) -> usize {
        let mut hash = heather_k1::hash::Fixed::default();
        std::hash::Hasher::write_u64(&mut hash, (x.index() as u64) << 32 | u64::from(cut));
        let mut i = std::hash::Hasher::finish(&hash) as usize & (self.size - 1);
        while let Some(s) = self.slots.get(i) && s.now == self.now && (s.x, s.cut) != (x, cut) { i = (i + 1) & (self.size - 1); }
        i
    }
    pub(super) fn get(&self, x: ExprId, cut: u32) -> Option<ExprId> {
        self.slots.get(self.slot(x, cut)).filter(|s| s.now == self.now).map(|s| s.y)
    }
    pub(super) fn insert(&mut self, x: ExprId, cut: u32, y: ExprId) {
        if self.slots.len() < self.size { self.slots.resize(self.size, Slot { now: 0, cut: 0, x, y }) }
        let i = self.slot(x, cut);
        self.used += usize::from(self.slots[i].now != self.now);
        self.slots[i] = Slot { now: self.now, cut, x, y };
        if self.used * 2 <= self.size { return }
        let all: Vec<Slot> = self.slots[..self.size].iter().filter(|s| s.now == self.now).copied().collect();
        let size = self.size * 2;
        self.start();
        self.size = size;
        for s in all { self.insert(s.x, s.cut, s.y) }
    }
}
