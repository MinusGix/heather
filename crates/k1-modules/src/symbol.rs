//! Names of declarations. A build compares and looks up many more of them than
//! there are, once for each constant in each imported term.
use std::{collections::hash_map::Entry, hash::{BuildHasher, BuildHasherDefault, Hash, Hasher}, ops::Deref, sync::RwLock};
use heather_k1::hash::{Fixed, HashMap};

/// A declaration of a module. Equal symbols are one allocation, which is never
/// freed. So a comparison doesn't read the text, and a hash is known already.
#[derive(Clone, Copy)]
pub struct Symbol(&'static Label);

pub struct Label {
    pub module: String,
    pub name: String,
    /// From the text, so that no order depends on where a label is in memory.
    hash: u64,
}

type Table = HashMap<(&'static str, &'static str), Symbol>;
static TABLE: RwLock<Option<Table>> = RwLock::new(None);

impl Symbol {
    /// The symbol, if any module of this process has it.
    pub fn find(module: &str, name: &str) -> Option<Self> {
        TABLE.read().unwrap().as_ref()?.get(&(module, name)).copied()
    }

    pub fn new(module: &str, name: &str) -> Self {
        if let Some(found) = Self::find(module, name) { return found }
        let hash = BuildHasherDefault::<Fixed>::default().hash_one((module, name));
        let label: &'static Label = Box::leak(Box::new(Label { module: module.into(), name: name.into(), hash }));
        match TABLE.write().unwrap().get_or_insert_default().entry((&label.module, &label.name)) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => *e.insert(Self(label)),
        }
    }

    pub(super) fn text(self) -> &'static str { &self.0.name }
}

impl Deref for Symbol {
    type Target = Label;
    fn deref(&self) -> &Label { self.0 }
}
impl PartialEq for Symbol {
    fn eq(&self, other: &Self) -> bool { std::ptr::eq(self.0, other.0) }
}
impl Eq for Symbol {}
impl Hash for Symbol {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_u64(self.0.hash) }
}
/// Not alphabetical. The hashes nearly always decide, without the text.
impl Ord for Symbol {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self == other { return std::cmp::Ordering::Equal }
        (self.0.hash, &self.module, &self.name).cmp(&(other.0.hash, &other.module, &other.name))
    }
}
impl PartialOrd for Symbol {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl std::fmt::Debug for Symbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Symbol").field("module", &self.module).field("name", &self.name).finish()
    }
}

#[test]
fn equal_names_are_one_symbol() {
    let (a, b) = (Symbol::new("m", "x"), Symbol::new("m", "x"));
    assert!(a == b && Symbol::find("m", "x") == Some(a));
    let c = Symbol::new("m", "y");
    assert!(a != c && a.cmp(&c) == c.cmp(&a).reverse() && Symbol::new("m::x", "") != a);
    assert_eq!(format!("{a:?}"), r#"Symbol { module: "m", name: "x" }"#);
}
