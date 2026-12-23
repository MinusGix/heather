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

/// Sets of terms, for walks that visit each one once. Emptying one is free:
/// a term is in it if it has the current number.
#[derive(Default)]
struct Marks { pages: Vec<Option<Box<[u32; PAGE]>>>, now: u32 }

/// Keeps sets that walks are done with for the next ones.
#[derive(Clone, Default)]
pub(super) struct Walks(Rc<RefCell<Vec<Marks>>>);

pub(super) struct Seen { marks: Marks, home: Walks }

impl Walks {
    pub(super) fn start(&self) -> Seen {
        let mut marks = self.0.borrow_mut().pop().unwrap_or_default();
        marks.now = marks.now.checked_add(1).unwrap_or_else(|| { marks.pages.clear(); 1 });
        Seen { marks, home: self.clone() }
    }
}
impl Seen {
    /// Whether `x` is new.
    pub(super) fn insert(&mut self, x: ExprId) -> bool {
        let page = x.index() / PAGE;
        if page >= self.marks.pages.len() { self.marks.pages.resize_with(page + 1, || None) }
        let page = self.marks.pages[page].get_or_insert_with(|| Box::new([0; PAGE]));
        std::mem::replace(&mut page[x.index() % PAGE], self.marks.now) != self.marks.now
    }
    pub(super) fn contains(&self, x: &ExprId) -> bool {
        self.marks.pages.get(x.index() / PAGE).and_then(|p| p.as_ref()).is_some_and(|p| p[x.index() % PAGE] == self.marks.now)
    }
}
impl Drop for Seen {
    fn drop(&mut self) { self.home.0.borrow_mut().push(std::mem::take(&mut self.marks)) }
}
