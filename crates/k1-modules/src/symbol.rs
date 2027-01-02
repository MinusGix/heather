//! Names of declarations. A build compares and looks up many more of them than
//! there are, once for each constant in each imported term.
use std::{hash::{BuildHasher, BuildHasherDefault, Hash, Hasher}, ops::Deref, sync::RwLock};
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
    /// The places of the symbol and of its name in a set. They depend on what
    /// was loaded first, so nothing that is written down may depend on them.
    place: u32,
    name_place: u32,
    is_helper: bool,
    is_lifted: bool,
    is_synthetic: bool,
    phase: u8,
    /// Byte ranges `(space_last_start, sep_pos)` for `name.rsplit_once("::")`.
    member_split: Option<(u32, u32)>,
}

#[derive(Default)]
struct Table {
    symbols: HashMap<(&'static str, &'static str), Symbol>,
    places: Vec<Symbol>,
    names: HashMap<&'static str, u32>,
    /// All symbols with a name, by the place of the name.
    named: Vec<Vec<Symbol>>,
    codes: HashMap<u64, Symbol>,
}
static TABLE: RwLock<Option<Table>> = RwLock::new(None);

/// Read-locked view into the process-wide symbol table, amortizing `TABLE.read()`
/// across batched lookups without cloning `Vec<Symbol>`.
pub(crate) struct SymbolTable<'a>(std::sync::RwLockReadGuard<'a, Option<Table>>);

impl SymbolTable<'_> {
    pub fn find(&self, module: &str, name: &str) -> Option<Symbol> {
        self.0.as_ref()?.symbols.get(&(module, name)).copied()
    }

    pub fn named(&self, name: &str) -> &[Symbol] {
        let Some(table) = self.0.as_ref() else { return &[] };
        table.names.get(name).map_or(&[], |&idx| table.named[idx as usize].as_slice())
    }

    pub fn by_code(&self, code: u64) -> Option<Symbol> {
        self.0.as_ref()?.codes.get(&code).copied()
    }
}

impl Symbol {
    /// Hold a single read lock on the global symbol table for batched queries.
    pub(crate) fn read_table() -> SymbolTable<'static> {
        SymbolTable(TABLE.read().unwrap())
    }

    /// The symbol, if any module of this process has it.
    pub fn find(module: &str, name: &str) -> Option<Self> {
        TABLE.read().unwrap().as_ref()?.symbols.get(&(module, name)).copied()
    }

    pub fn new(module: &str, name: &str) -> Self {
        if let Some(found) = Self::find(module, name) { return found }
        let hash = BuildHasherDefault::<Fixed>::default().hash_one((module, name));
        let mut table = TABLE.write().unwrap();
        let table = table.get_or_insert_default();
        // Another thread may have been first.
        if let Some(found) = table.symbols.get(&(module, name)) { return *found }
        let (place, count) = (table.places.len() as u32, table.names.len() as u32);
        let name_place = table.names.get(name).copied();
        let is_helper = name.starts_with('#');
        let is_lifted = name.contains("#proof/");
        let is_synthetic = name.starts_with(['#', '$']);
        let phase = u8::from(name.starts_with("#nat/"));
        let member_split = name.rsplit_once("::").map(|(space, _)| {
            let space_last_start = space.rfind("::").map_or(0, |i| i + 2);
            (space_last_start as u32, space.len() as u32)
        });
        let label: &'static Label = Box::leak(Box::new(Label {
            module: module.into(),
            name: name.into(),
            hash,
            place,
            name_place: name_place.unwrap_or(count),
            is_helper,
            is_lifted,
            is_synthetic,
            phase,
            member_split,
        }));
        if name_place.is_none() {
            table.names.insert(&label.name, count);
            table.named.push(vec![]);
        }
        table.named[label.name_place as usize].push(Self(label));
        table.codes.entry(hash).or_insert(Self(label));
        table.symbols.insert((&label.module, &label.name), Self(label));
        table.places.push(Self(label));
        Self(label)
    }

    pub fn module_str(self) -> &'static str { &self.0.module }
    pub fn text(self) -> &'static str { &self.0.name }
    pub fn is_helper(self) -> bool { self.0.is_helper }
    pub fn is_lifted(self) -> bool { self.0.is_lifted }
    pub fn is_synthetic(self) -> bool { self.0.is_synthetic }
    pub fn phase(self) -> u8 { self.0.phase }

    /// For `A::B::foo`, returns `Some(("B", "foo"))`; for `foo`, returns `None`.
    pub fn member_parts(self) -> Option<(&'static str, &'static str)> {
        let (space_start, sep) = self.0.member_split?;
        Some((&self.0.name[space_start as usize..sep as usize], &self.0.name[sep as usize + 2..]))
    }

    /// Every symbol of this process that has this name, in no order that means something.
    pub fn named(name: &str) -> Vec<Self> {
        let table = TABLE.read().unwrap();
        table.as_ref().and_then(|table| Some(table.named[*table.names.get(name)? as usize].clone())).unwrap_or_default()
    }

    /// A short form of the symbol, the same in every process. Two symbols can have the
    /// same one, though that is unlikely. Then only one of them is found by it.
    pub fn code(self) -> u64 { self.0.hash }
    pub fn by_code(code: u64) -> Option<Self> { TABLE.read().unwrap().as_ref()?.codes.get(&code).copied() }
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

/// Some numbers, one bit for each. A module sees nearly all names behind its
/// imports, and there is a set of them for each module. The last word isn't 0.
#[derive(Clone, Debug, Default, PartialEq)]
struct Bits(Vec<u64>);

impl Bits {
    fn has(&self, i: u32) -> bool { self.0.get(i as usize / 64).is_some_and(|word| word >> (i % 64) & 1 == 1) }

    /// Whether it is new.
    fn insert(&mut self, i: u32) -> bool {
        let (at, bit) = (i as usize / 64, 1 << (i % 64));
        if at >= self.0.len() { self.0.resize(at + 1, 0) }
        let new = self.0[at] & bit == 0;
        self.0[at] |= bit;
        new
    }
}

const PAGE_SHIFT: u32 = 6;
const PAGE_SIZE: usize = 1 << PAGE_SHIFT;
const PAGE_MASK: usize = PAGE_SIZE - 1;

/// Where each symbol is in a list that has it once, stored in a 2-level 64-entry
/// page table so sparse modules allocate only populated pages (~8 KB instead of 240 KB).
#[derive(Default)]
pub struct Slots {
    dir: Vec<u32>,
    pages: Vec<u32>,
}

impl Slots {
    pub fn of(list: &[Symbol]) -> Self {
        let max_page = list.iter().map(|s| (s.place as usize >> PAGE_SHIFT) + 1).max().unwrap_or(0);
        if max_page == 0 {
            return Self::default();
        }
        let mut dir = vec![u32::MAX; max_page];
        let mut pages = Vec::with_capacity(list.len().next_multiple_of(PAGE_SIZE));
        for (i, s) in list.iter().enumerate() {
            let place = s.place as usize;
            let page_idx = place >> PAGE_SHIFT;
            let base = if dir[page_idx] == u32::MAX {
                let b = pages.len() as u32;
                dir[page_idx] = b;
                pages.resize(pages.len() + PAGE_SIZE, u32::MAX);
                b
            } else {
                dir[page_idx]
            };
            pages[base as usize + (place & PAGE_MASK)] = i as u32;
        }
        Self { dir, pages }
    }

    #[inline]
    pub fn get(&self, s: &Symbol) -> Option<u32> {
        let place = s.place as usize;
        let base = *self.dir.get(place >> PAGE_SHIFT)?;
        if base == u32::MAX { return None }
        let slot = self.pages[base as usize + (place & PAGE_MASK)];
        (slot != u32::MAX).then_some(slot)
    }

    #[cfg(test)]
    pub fn set(&mut self, s: &Symbol, slot: u32) {
        let place = s.place as usize;
        let page_idx = place >> PAGE_SHIFT;
        if page_idx >= self.dir.len() {
            self.dir.resize(page_idx + 1, u32::MAX);
        }
        let base = if self.dir[page_idx] == u32::MAX {
            let b = self.pages.len() as u32;
            self.dir[page_idx] = b;
            self.pages.resize(self.pages.len() + PAGE_SIZE, u32::MAX);
            b
        } else {
            self.dir[page_idx]
        };
        self.pages[base as usize + (place & PAGE_MASK)] = slot;
    }
}

/// Some symbols.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Symbols(Bits);

impl Symbols {
    pub const fn new() -> Self { Self(Bits(vec![])) }
    pub fn contains(&self, s: &Symbol) -> bool { self.0.has(s.place) }
    pub fn insert(&mut self, s: Symbol) { self.0.insert(s.place); }
    pub fn is_empty(&self) -> bool { self.0.0.is_empty() }

    pub fn add(&mut self, other: &Self) {
        let (mine, more) = (&mut self.0.0, &other.0.0);
        if mine.len() < more.len() { mine.resize(more.len(), 0) }
        for (a, b) in mine.iter_mut().zip(more) { *a |= b }
    }

    pub fn remove(&mut self, other: &Self) { self.each(other, |a, b| a & !b) }
    /// Drops what the other hasn't.
    pub fn keep(&mut self, other: &Self) {
        self.0.0.truncate(other.0.0.len());
        self.each(other, |a, b| a & b)
    }

    fn each(&mut self, other: &Self, f: fn(u64, u64) -> u64) {
        for (a, b) in self.0.0.iter_mut().zip(&other.0.0) { *a = f(*a, *b) }
        while self.0.0.last() == Some(&0) { self.0.0.pop(); }
    }

    /// In no order that means something.
    pub fn list(&self) -> Vec<Symbol> {
        let table = TABLE.read().unwrap();
        let places = table.as_ref().map_or(&[][..], |table| &table.places);
        self.0.0.iter().enumerate().flat_map(|(i, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                let bit = (rest != 0).then(|| rest.trailing_zeros())?;
                rest &= rest - 1;
                Some(places[i * 64 + bit as usize])
            })
        }).collect()
    }
}

impl Extend<Symbol> for Symbols {
    fn extend<T: IntoIterator<Item = Symbol>>(&mut self, all: T) { for s in all { self.insert(s) } }
}
impl FromIterator<Symbol> for Symbols {
    fn from_iter<T: IntoIterator<Item = Symbol>>(all: T) -> Self {
        let mut set = Self::default();
        set.extend(all);
        set
    }
}

/// Some names, whichever modules have them.
#[derive(Clone, Default)]
pub struct Names(Bits);

impl Names {
    /// Leaves out a name that no symbol has.
    pub fn new<'a>(names: impl IntoIterator<Item = &'a str>) -> Self {
        let table = TABLE.read().unwrap();
        let mut found = Self::default();
        if let Some(table) = table.as_ref() { for name in names { if let Some(&i) = table.names.get(name) { found.0.insert(i); } } }
        found
    }

    pub fn contains(&self, s: &Symbol) -> bool { self.0.has(s.name_place) }
    /// Whether the name is new.
    pub fn insert(&mut self, s: &Symbol) -> bool { self.0.insert(s.name_place) }
}

#[test]
fn sets_of_symbols_and_names() {
    let [a, b, c] = [("sets", "x"), ("sets", "y"), ("other", "x")].map(|(m, x)| Symbol::new(m, x));
    let mut set: Symbols = [a, b].into_iter().collect();
    assert!(set.contains(&a) && set.contains(&b) && !set.contains(&c) && set.list().len() == 2);
    set.add(&[c].into_iter().collect());
    let mut kept = set.clone();
    set.remove(&[a, b].into_iter().collect());
    assert!(set.list() == [c] && !set.is_empty());
    kept.keep(&[a].into_iter().collect());
    assert!(kept.list() == [a] && kept == [a].into_iter().collect());
    kept.remove(&[a].into_iter().collect());
    assert!(kept.is_empty() && kept == Symbols::new());
    let slots = Slots::of(&[c, a]);
    assert_eq!([c, a, b].map(|s| slots.get(&s)), [Some(0), Some(1), None]);
    let mut names = Names::new(["x", "a name that nothing has"]);
    assert!(names.contains(&a) && names.contains(&c) && !names.contains(&b) && names.insert(&b) && !names.insert(&b));
}

#[test]
fn equal_names_are_one_symbol() {
    let (a, b) = (Symbol::new("m", "x"), Symbol::new("m", "x"));
    assert!(a == b && Symbol::find("m", "x") == Some(a));
    let c = Symbol::new("m", "y");
    assert!(a != c && a.cmp(&c) == c.cmp(&a).reverse() && Symbol::new("m::x", "") != a);
    assert_eq!(format!("{a:?}"), r#"Symbol { module: "m", name: "x" }"#);
}
