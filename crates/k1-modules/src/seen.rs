//! What a module saw of its imports, and whether it would see the same today.
//!
//! The elaborator asks for every name through its [Imports], also for one that
//! it knows, and gets nothing that it didn't ask for. So a checked module is
//! still what a new check would give while
//!
//! - each declaration that it loaded is the same, looks the same to it and comes
//!   in the same order as before,
//! - each name that it asked for means the same. That is also a name that meant
//!   nothing, or one that would have two meanings now,
//! - each class whose instances it searched has the same ones, and each table of
//!   rules that it read. See `registry_cache.rs`.
//!
//! A new theorem in an import changes none of that for most modules.
use super::{*, content::Contents};
use heather_elab_v2_arena::MEMBER;

pub(super) struct Seen<'a> {
    contents: &'a Contents<'a>,
    places: Arc<Slots>,
    scope: Option<&'a Symbols>,
    /// The classes that have instances.
    classes: Vec<&'a str>,
}

/// What [Seen::note] wrote.
pub(super) struct Record<'d> {
    loaded: Vec<u64>,
    interfaces: Hash,
    asked: Vec<(&'d str, Vec<u32>)>,
}

impl<'d> Record<'d> {
    pub fn read(data: &mut &'d [u8]) -> Result<Self> {
        let count = storage::number(data)? as usize;
        let bytes = count.checked_mul(8).ok_or_else(|| invalid("loaded overflow"))?;
        let loaded = storage::take(data, bytes)?.chunks(8).map(|code| u64::from_le_bytes(code.try_into().unwrap())).collect();
        let interfaces = storage::hash(data)?;
        let asked = (0..storage::number(data)?).map(|_| {
            let name = storage::text(data)?;
            Ok((name, (0..storage::number(data)?).map(|_| storage::number(data)).collect::<Result<_>>()?))
        }).collect::<Result<_>>()?;
        Ok(Self { loaded, interfaces, asked })
    }

    /// Decode `loaded` symbol codes while advancing `data` past `interfaces` and
    /// `asked` without allocating per-query `Vec<u32>`s (used when `header_hash`
    /// and `receipt::stamp` already pin the header).
    pub fn read_loaded_only(data: &mut &'d [u8]) -> Result<Vec<u64>> {
        let count = storage::number(data)? as usize;
        let bytes = count.checked_mul(8).ok_or_else(|| invalid("loaded overflow"))?;
        let loaded = storage::take(data, bytes)?
            .chunks(8)
            .map(|code| u64::from_le_bytes(code.try_into().unwrap()))
            .collect();
        let _interfaces = storage::hash(data)?;
        let asked_count = storage::number(data)?;
        for _ in 0..asked_count {
            let _name = storage::text(data)?;
            let ans_len = storage::number(data)? as usize;
            let _ = storage::take(data, ans_len.checked_mul(4).ok_or_else(|| invalid("asked overflow"))?)?;
        }
        Ok(loaded)
    }

    pub fn asked_strs(&self) -> impl Iterator<Item = &'d str> + '_ {
        self.asked.iter().map(|&(name, _)| name)
    }
}

impl<'a> Seen<'a> {
    pub fn new(contents: &'a Contents<'a>, places: Arc<Slots>, scope: Option<&'a Symbols>, view: &'a RegistryView) -> Self {
        Self { contents, places, scope, classes: view.all_instances().keys().map(String::as_str).collect() }
    }

    fn access(&self, slot: u32) -> Access {
        let name = &self.contents.names[slot as usize];
        access(self.scope.is_none_or(|scope| scope.contains(name)), self.contents.is_private(slot as usize))
    }

    /// As `Catalog::each` finds them, appending into `out` using an already-held table lock.
    fn push_meanings(&self, table: &symbol::SymbolTable<'_>, name: &str, out: &mut Vec<u32>) {
        let start = out.len();
        for s in table.named(name) {
            if let Some(slot) = self.places.get(s) {
                out.push(slot);
            }
        }
        if out.len() > start {
            out[start..].sort_unstable();
        } else {
            for (i, _) in name.match_indices("::") {
                if let Some(slot) = table.find(&name[..i], &name[i + 2..]).and_then(|s| self.places.get(&s)) {
                    out.push(slot);
                }
            }
        }
        let mut write = start;
        for read in start..out.len() {
            let slot = out[read];
            if self.access(slot) != Access::Private {
                out[write] = slot;
                write += 1;
            }
        }
        out.truncate(write);
    }

    /// The same for a member, which each class with instances can have.
    fn answer_into(&self, table: &symbol::SymbolTable<'_>, asked: &str, buf: &mut String, out: &mut Vec<u32>) {
        out.clear();
        let Some(member) = asked.strip_prefix(MEMBER) else {
            self.push_meanings(table, asked, out);
            return
        };
        for class in &self.classes {
            buf.clear();
            buf.push_str(class);
            buf.push_str("::");
            buf.push_str(member);
            self.push_meanings(table, buf, out);
        }
    }

    /// One hash for these declarations and how the module sees them, which are
    /// in the order of their slots. An interface says its module and name too.
    fn loaded(&self, slots: &[u32]) -> Hash {
        let mut bytes = Vec::with_capacity(slots.len() * 33);
        for &slot in slots {
            bytes.push(self.access(slot) as u8);
            bytes.extend(self.contents.interface(slot as usize));
        }
        digest(&bytes)
    }

    /// Write down what a module loaded and asked for. All that an answer can be was
    /// loaded, so its place among those says which one it is. Returns `true` iff
    /// the written record is guaranteed to verify cleanly under [`Self::again`].
    pub fn note(&self, header: &mut Vec<u8>, loaded: &[u32], asked: &BTreeSet<Arc<str>>) -> bool {
        let table = Symbol::read_table();
        let mut ok = loaded.is_sorted_by(|a, b| a < b);
        header.extend((loaded.len() as u32).to_le_bytes());
        for &slot in loaded {
            let sym = self.contents.names[slot as usize];
            if ok && table.by_code(sym.code()) != Some(sym) { ok = false; }
            header.extend(sym.code().to_le_bytes());
        }
        header.extend(self.loaded(loaded));
        header.extend((asked.len() as u32).to_le_bytes());
        let mut buf = String::new();
        let mut answer = Vec::new();
        for name in asked {
            field(header, name.as_bytes());
            self.answer_into(&table, name, &mut buf, &mut answer);
            header.extend((answer.len() as u32).to_le_bytes());
            // One that isn't there would never be the same again, and so the module is checked again.
            for &slot in &answer {
                let idx = match loaded.binary_search(&slot) {
                    Ok(i) => i as u32,
                    Err(_) => { ok = false; u32::MAX }
                };
                header.extend(idx.to_le_bytes());
            }
        }
        ok
    }

    /// The slots that these declarations have now, if everything that was
    /// written down still holds.
    pub fn again(&self, record: &Record<'_>) -> Result<Vec<u32>> {
        let table = Symbol::read_table();
        let slots = record.loaded.iter().map(|&code| self.places.get(&table.by_code(code)?)).collect::<Option<Vec<_>>>();
        let slots = slots.filter(|slots| slots.is_sorted_by(|a, b| a < b)).ok_or_else(|| invalid("an import is gone"))?;
        if self.loaded(&slots) != record.interfaces { return Err(invalid("an import has changed")) }
        let mut buf = String::new();
        let mut answer = Vec::new();
        for (name, known) in &record.asked {
            self.answer_into(&table, name, &mut buf, &mut answer);
            if !answer.iter().map(Some).eq(known.iter().map(|&i| slots.get(i as usize))) {
                return Err(invalid(format_args!("`{name}` has another meaning")))
            }
        }
        Ok(slots)
    }
}
