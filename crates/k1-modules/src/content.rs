//! Whether an importer has what was checked.
//!
//! A module takes declarations from others without their proofs. It finds them
//! by name, gives them other numbers, and sometimes elaborates their text
//! again. If any of that went wrong, a theorem would say one thing where it is
//! proved and another where it is used, and no kernel would notice.
//!
//! So every declaration has a hash of its content. That is all that the kernel
//! went by where it was checked, with its module and name, and for each
//! constant in it the hash of that one's content. An importer reads the same
//! off its own kernel, once it is done, and compares.
use super::*;
use k1_arena::check::Speller;
use std::ops::Range;

/// The content that each import had where it was checked, by slot.
pub(super) struct Contents<'a> {
    pub names: &'a [Symbol],
    rows: Vec<Row<'a>>,
}

struct Row<'a> { segment: &'a Segment, local: usize }

impl Row<'_> {
    fn hash(&self) -> Hash { self.segment.declarations()[self.local].content }
}

/// Write what a kernel has in these slots, which are one declaration or all
/// that a data type declares.
fn write(speller: &mut Speller<'_>, slots: Range<usize>, sealed: bool, names: &[Symbol], known: impl Fn(usize) -> Hash) -> Result<()> {
    speller.bytes.clear();
    for name in &names[slots.clone()] {
        field(&mut speller.bytes, name.module.as_bytes());
        field(&mut speller.bytes, name.name.as_bytes());
    }
    speller.write(slots.start as u32..slots.end as u32, sealed, &mut |id| known(id as usize)).map_err(invalid)
}

/// The hash for each of them. Any one stands for the whole data type.
fn hashes(bytes: &[u8], width: usize) -> impl Iterator<Item = Hash> {
    let all = digest(bytes);
    (0..width).map(move |i| if i == 0 { all } else { digest(&[&all[..], &(i as u64).to_le_bytes()].concat()) })
}

impl<'a> Contents<'a> {
    pub fn new(deps: &[Import<'a>], names: &'a [Symbol]) -> Self {
        let rows: Vec<_> = deps.iter().flat_map(|dep| dep.rows.iter().map(|&local| Row { segment: dep.segment, local })).collect();
        assert_eq!(rows.len(), names.len());
        Self { names, rows }
    }

    /// Compare all imports that a module has loaded. Whoever takes something
    /// from the kernel of that module has to ask this first.
    pub fn check(&self, m: &Module) -> Result<()> {
        let _phase = trace::phase("compare imports");
        let arena = m.arena();
        let mut speller = arena.speller();
        let mut slot = 0;
        while let Some(Row { segment, local }) = self.rows.get(slot) {
            if arena.is_vacant(slot as u32) { slot += 1; continue }
            let width = segment.width(*local);
            write(&mut speller, slot..slot + width, false, self.names, |i| self.rows[i].hash())?;
            // Many modules import the same, and only the first one needs a hash.
            let known = segment.written(*local);
            let same = known.get().map_or_else(|| {
                let same = hashes(&speller.bytes, width).eq((slot..slot + width).map(|i| self.rows[i].hash()));
                if same { let _ = known.set(speller.bytes.as_slice().into()); }
                same
            }, |known| **known == *speller.bytes);
            if !same {
                let name = self.names[slot];
                return Err(invalid(format_args!("`{}` is not what was checked in `{}`. This is an error in Heather", name.name, name.module)))
            }
            slot += width;
        }
        Ok(())
    }

    /// The content of what a module declares itself, in the slots after its
    /// imports, and the imports that are mentioned there. `rows` has their
    /// names and kinds.
    pub fn own(&self, m: &Module, names: &[Symbol], rows: &[super::Row]) -> Result<(Vec<Hash>, BTreeSet<u32>)> {
        let arena = m.arena();
        let mut speller = arena.speller();
        let first = self.rows.len();
        let mut found: Vec<Hash> = Vec::with_capacity(rows.len());
        let mut used = BTreeSet::new();
        while let Some((_, tag, _)) = rows.get(found.len()) {
            let i = found.len();
            let width = 1 + rows[i + 1..].iter().take_while(|row| row.1 == nominal::GENERATED).count();
            write(&mut speller, first + i..first + i + width, *tag == MODULE_OPAQUE, names,
                |id| if id < first { self.rows[id].hash() } else { found[id - first] })?;
            found.extend(hashes(&speller.bytes, width));
            used.extend(speller.constants().iter().filter(|&&id| (id as usize) < first));
        }
        Ok((found, used))
    }

    /// One hash for the content of some imports.
    pub fn of<'s>(&self, slots: impl IntoIterator<Item = &'s u32>) -> Hash {
        digest(&slots.into_iter().flat_map(|&i| self.rows[i as usize].hash()).collect::<Vec<_>>())
    }
}
