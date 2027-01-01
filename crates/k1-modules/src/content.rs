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
        let mut rows = Vec::with_capacity(names.len());
        for dep in deps {
            for local in dep.rows.iter() {
                rows.push(Row { segment: dep.segment, local });
            }
        }
        assert_eq!(rows.len(), names.len());
        Self { names, rows }
    }

    pub fn hash_opt(&self, slot: usize) -> Option<Hash> { self.rows.get(slot).map(Row::hash) }

    pub fn interface(&self, slot: usize) -> Hash { let row = &self.rows[slot]; row.segment.declarations()[row.local].interface }

    pub fn is_private(&self, slot: usize) -> bool { self.rows[slot].segment.private.contains(&self.names[slot].name) }

    /// Compare all imports that a module has loaded. Whoever takes something
    /// from the kernel of that module has to ask this first.
    ///
    /// `compared` says of which slots that is known: this kernel is a copy of one that was
    /// compared with them, and what is in a slot never changes.
    pub fn check(&self, m: &Module, compared: &[bool]) -> Result<()> {
        let _phase = trace::phase("compare imports");
        let arena = m.arena();
        let mut speller = None;
        let mut slot = 0;
        // Track contiguous `#nat/0` (60 slots) / `#acc/0` (7 slots) verification
        // so subsequent importers loading via `cached_support_checked` skip Speller.
        let mut support_run: Option<(&Segment, usize, usize, usize, Option<usize>)> = None;
        while let Some(Row { segment, local }) = self.rows.get(slot) {
            if arena.is_vacant(slot as u32) || compared.get(slot) == Some(&true) {
                support_run = None;
                slot += 1;
                continue
            }
            let width = segment.width(*local);
            let sp = speller.get_or_insert_with(|| arena.speller());
            write(sp, slot..slot + width, false, self.names, |i| self.rows[i].hash())?;
            // Many modules import the same, and only the first one needs a hash.
            let known = segment.written(*local);
            let same = known.get().map_or_else(|| {
                let same = hashes(&sp.bytes, width).eq((slot..slot + width).map(|i| self.rows[i].hash()));
                if same { let _ = known.set(sp.bytes.as_slice().into()); }
                same
            }, |known| **known == *sp.bytes);
            if !same {
                let name = self.names[slot];
                return Err(invalid(format_args!("`{}` is not what was checked in `{}`. This is an error in Heather", name.name, name.module)))
            }
            let sym = self.names[slot];
            if sym.is_helper() {
                if sym.name == "#nat/0" && segment.support_verified(*local).get().is_none() {
                    support_run = Some((segment, *local, *local, 60, None));
                } else if sym.name == "#acc/0"
                    && segment.support_verified(*local).get().is_none()
                    && let Some(ops) = m.operations()
                {
                    support_run = Some((segment, *local, *local, 7, Some(ops[0] as usize)));
                }
                if let Some((s, sl, next_local, rem, nat_base)) = &mut support_run {
                    if std::ptr::eq(*s, *segment) && *local == *next_local && *rem >= width {
                        *next_local += width;
                        *rem -= width;
                        if *rem == 0 {
                            let nat_hashes: Option<Box<[Hash]>> = match *nat_base {
                                None => Some(Box::new([])),
                                Some(nb) if nb + 60 <= self.rows.len() => Some(
                                    (nb..nb + 60).map(|k| self.rows[k].hash()).collect(),
                                ),
                                Some(_) => None,
                            };
                            if let Some(hashes) = nat_hashes {
                                let _ = s.support_verified(*sl).set(hashes);
                            }
                            support_run = None;
                        }
                    } else {
                        support_run = None;
                    }
                }
            } else {
                support_run = None;
                // Capture a process-local verified snapshot once on the first verified
                // importer so all subsequent importers skip wire decode, FactTable
                // lookup, head_keys WHNF, and Speller comparison.
                if segment.verified(*local).get().is_none() {
                    let map_dep = |cid: u32| -> Option<(u32, Hash)> {
                        let sym = self.names.get(cid as usize)?;
                        let seg_slot = segment.slot_of(sym)?;
                        let hash = self.rows.get(cid as usize)?.hash();
                        Some((seg_slot, hash))
                    };
                    if segment.blocks.contains_key(local) {
                        if let Some((entry, raw_deps, raw_parents)) = m.capture_verified_block(slot as u32, width)
                            && let Some(deps) = raw_deps.into_iter().map(map_dep).collect::<Option<Box<[_]>>>()
                        {
                            let parent_keys = raw_parents.and_then(|p| {
                                p.remap(&mut |cid| self.names.get(cid as usize).and_then(|sym| segment.slot_of(sym)))
                            });
                            let _ = segment.verified(*local).set(storage::VerifiedImport {
                                entry,
                                deps,
                                head_keys: None,
                                parent_keys,
                                calling: std::sync::OnceLock::new(),
                            });
                        }
                    } else if width == 1
                        && let Some((entry, raw_deps, raw_heads)) = m.capture_verified_term(slot as u32)
                        && let Some(deps) = raw_deps.into_iter().map(map_dep).collect::<Option<Box<[_]>>>()
                    {
                        let head_keys = raw_heads.and_then(|h| {
                            h.remap(&mut |cid| self.names.get(cid as usize).and_then(|sym| segment.slot_of(sym)))
                        });
                        let _ = segment.verified(*local).set(storage::VerifiedImport {
                            entry,
                            deps,
                            head_keys,
                            parent_keys: None,
                            calling: std::sync::OnceLock::new(),
                        });
                    }
                }
            }
            slot += width;
        }
        Ok(())
    }

    /// The content of what a module declares itself, in the slots after its
    /// imports. `rows` has the names and kinds.
    pub fn own(&self, m: &Module, names: &[Symbol], rows: &[super::Row]) -> Result<Vec<Hash>> {
        let arena = m.arena();
        let mut speller = arena.speller();
        let first = self.rows.len();
        let mut found: Vec<Hash> = Vec::with_capacity(rows.len());
        while let Some((_, tag, _)) = rows.get(found.len()) {
            let i = found.len();
            let width = 1 + rows[i + 1..].iter().take_while(|row| row.1 == nominal::GENERATED).count();
            write(&mut speller, first + i..first + i + width, *tag == MODULE_OPAQUE, names,
                |id| if id < first { self.rows[id].hash() } else { found[id - first] })?;
            found.extend(hashes(&speller.bytes, width));
        }
        Ok(found)
    }
}
