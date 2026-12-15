//! Indexed per-module stores. Each payload is a self-contained declaration,
//! dependency slots and warnings. In particular, term-sharing references
//! never point into a different payload. The directory checksum covers
//! the build identity, source keys, lengths and individual payload hashes.
//! Keep an open file through lookup so an atomic replacement cannot mix
//! a directory and payloads from different publications.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom};
use std::path::Path;

use super::{
    Counter, DeclRecord, DepSlot, Hash, ImageFreshness, LoadedSccBundle, MAX_CACHED_MODULE_RECORDS,
    ModuleImageLimits, SemanticsIdentity, Timer, decode_record_block, encode_record_block, sha256, stats,
};

pub(super) const MAGIC: &[u8; 8] = b"HTHMOD\0\x01";
// All lengths and counts are little-endian u64. A directory entry is
// SHA-256(source), payload length and SHA-256(payload), in file order.
const HEADER: usize = 8 + 32 + 8;
const ENTRY: usize = 32 + 8 + 32;
const CHECKSUM: usize = 32;

struct Entry {
    key: Hash,
    offset: usize,
    length: usize,
    digest: Hash,
}

pub(super) struct ModuleRecords {
    pub semantics: SemanticsIdentity,
    file: BufReader<File>,
    position: usize,
    entries: Vec<Entry>,
    index: HashMap<Hash, usize>,
    // A suspended item can be requested again after its dependencies commit.
    pub records: HashMap<String, (DeclRecord, Vec<DepSlot>)>,
    limits: ModuleImageLimits,
}

impl ModuleRecords {
    pub fn open(path: &Path, freshness: ImageFreshness, limits: ModuleImageLimits) -> Option<Self> {
        let _load = stats::guard(Timer::DeclLoad);
        let mut file = File::open(path).ok()?;
        let size = usize::try_from(file.metadata().ok()?.len()).ok()?;
        if size > limits.max_bytes || size < HEADER + CHECKSUM {
            return None;
        }
        let mut directory = vec![0; HEADER];
        file.read_exact(&mut directory).ok()?;
        if &directory[..8] != MAGIC {
            return None;
        }
        let semantics = SemanticsIdentity::from_bytes(directory[8..40].try_into().ok()?);
        if freshness == ImageFreshness::Exact && semantics != SemanticsIdentity::current() {
            return None;
        }
        let count = usize::try_from(u64::from_le_bytes(directory[40..].try_into().ok()?)).ok()?;
        let end = HEADER.checked_add(count.checked_mul(ENTRY)?)?;
        let position = end.checked_add(CHECKSUM)?;
        if count > limits.max_sequence || position > size {
            return None;
        }
        directory.resize(position, 0);
        file.read_exact(&mut directory[HEADER..]).ok()?;
        if sha256(&directory[..end]) != directory[end..] {
            return None;
        }
        let mut entries = Vec::with_capacity(count);
        let mut index = HashMap::with_capacity(count);
        let mut offset = position;
        for chunk in directory[HEADER..end].chunks_exact(ENTRY) {
            let key = chunk[..32].try_into().ok()?;
            let length = usize::try_from(u64::from_le_bytes(chunk[32..40].try_into().ok()?)).ok()?;
            let digest = chunk[40..].try_into().ok()?;
            if length == 0 || length > size - offset {
                return None;
            }
            index.insert(key, entries.len());
            entries.push(Entry { key, offset, length, digest });
            offset += length;
        }
        if offset != size {
            return None;
        }
        stats::count(Counter::DeclBundlesDecoded);
        Some(Self {
            semantics, file: BufReader::new(file), position, entries, index,
            records: HashMap::new(), limits,
        })
    }

    fn payload(&mut self, i: usize) -> Option<Vec<u8>> {
        let entry = &self.entries[i];
        if self.position != entry.offset {
            self.file.seek(SeekFrom::Start(entry.offset as u64)).ok()?;
        }
        let mut bytes = vec![0; entry.length];
        self.position = usize::MAX; // a short read also moves the cursor
        self.file.read_exact(&mut bytes).ok()?;
        self.position = entry.offset + entry.length;
        (sha256(&bytes) == entry.digest).then_some(bytes)
    }

    fn decode(&mut self, i: usize, module: &str) -> Option<(DeclRecord, Vec<DepSlot>)> {
        let bytes = self.payload(i)?;
        let (mut records, mut slots) = decode_record_block(&bytes, self.limits)?;
        if records.len() != 1 {
            return None;
        }
        let record = records.pop()?;
        stats::count(Counter::DeclRecordsDecoded);
        if record.module != module {
            return None;
        }
        Some((record, slots.pop()?))
    }

    pub fn lookup(&mut self, module: &str, source: &str) -> Option<&(DeclRecord, Vec<DepSlot>)> {
        let _load = stats::guard(Timer::DeclLoad);
        if !self.records.contains_key(source) {
            let i = self.index.remove(&sha256(source.as_bytes()))?;
            let pair = self.decode(i, module)?;
            if pair.0.source != source {
                return None;
            }
            self.records.insert(source.to_owned(), pair);
        }
        self.records.get(source)
    }

    pub fn into_bundle(mut self, module: &str) -> Option<LoadedSccBundle> {
        let _load = stats::guard(Timer::DeclLoad);
        let mut records = Vec::with_capacity(self.entries.len());
        let mut dep_slots = Vec::with_capacity(self.entries.len());
        for i in 0..self.entries.len() {
            let (record, slots) = self.decode(i, module)?;
            if sha256(record.source.as_bytes()) != self.entries[i].key {
                return None;
            }
            records.push(record);
            dep_slots.push(slots);
        }
        Some(LoadedSccBundle {
            semantics: self.semantics, scopes: Vec::new(), reexport_aliases: Vec::new(),
            records, dep_slots,
        })
    }
}

/// A full check replaces the target in declaration order. For an upstream
/// module or a partial check, retain other clients' payloads verbatim. Give
/// the current demand priority when the bounded store fills up.
pub(super) fn encode(
    incoming: Vec<(&DeclRecord, Vec<DepSlot>)>,
    mut previous: Option<ModuleRecords>,
    replace: bool,
    limits: ModuleImageLimits,
) -> Option<Vec<u8>> {
    let cap = if replace {
        limits.max_sequence
    } else {
        MAX_CACHED_MODULE_RECORDS.min(limits.max_sequence)
    };
    if replace && incoming.len() > cap {
        return None;
    }
    let mut directory = Vec::with_capacity(HEADER + incoming.len().min(cap) * ENTRY + CHECKSUM);
    directory.extend_from_slice(MAGIC);
    directory.extend_from_slice(&SemanticsIdentity::current().bytes());
    directory.extend_from_slice(&[0; 8]);
    let mut data = Vec::new();
    let mut count = 0usize;
    let mut changed = false;
    for (record, slots) in incoming.into_iter().take(cap) {
        let key = sha256(record.source.as_bytes());
        let start = data.len();
        encode_record_block(&mut data, std::slice::from_ref(record), &[slots], limits)?;
        if directory.len() + ENTRY + CHECKSUM + data.len() > limits.max_bytes {
            return None;
        }
        let digest = sha256(&data[start..]);
        if let Some(prev) = &mut previous {
            // Forced-fresh items (e.g. --only) can publish byte-identical
            // results. Verify the stored payload before skipping the write
            // so a damaged record gets repaired even if the index is intact.
            let old = prev.index.remove(&key);
            changed = changed || !old.is_some_and(|i| {
                prev.entries[i].digest == digest && prev.payload(i).is_some()
            });
        }
        put_entry(&mut directory, key, data.len() - start, digest);
        count += 1;
    }
    if let Some(mut prev) = previous {
        if !changed {
            return None;
        }
        for i in 0..prev.entries.len() {
            if count >= cap {
                break;
            }
            let key = prev.entries[i].key;
            if prev.index.get(&key) == Some(&i) && let Some(bytes) = prev.payload(i) {
                if directory.len() + ENTRY + CHECKSUM + data.len() + bytes.len() > limits.max_bytes {
                    break;
                }
                put_entry(&mut directory, key, bytes.len(), prev.entries[i].digest);
                data.extend_from_slice(&bytes);
                count += 1;
            }
        }
    }
    directory[40..HEADER].copy_from_slice(&(count as u64).to_le_bytes());
    directory.extend_from_slice(&sha256(&directory));
    directory.extend_from_slice(&data);
    Some(directory)
}

fn put_entry(out: &mut Vec<u8>, key: Hash, length: usize, digest: Hash) {
    out.extend_from_slice(&key);
    out.extend_from_slice(&(length as u64).to_le_bytes());
    out.extend_from_slice(&digest);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decl_cache::{DeclRecordCache, PsiHashIndex, write_atomic};
    use heather_elab::{Elaborator, LintProfile};

    fn fixture(tag: &str) -> (DeclRecordCache, Vec<DeclRecord>) {
        let root = std::env::temp_dir().join(format!("heather-index-{tag}-{}", std::process::id()));
        let cache = DeclRecordCache::new(&root);
        let mut elab = Elaborator::with_prelude().unwrap();
        let src = "fn helper(n: Nat) -> Nat { Succ(n) }\n\
                   theorem ok(): helper(1) = 2 { refl }\n";
        let outcome = elab.elab_cyclic_modules_cached(
            &[("demo", src, LintProfile::Default)], None, true,
        ).unwrap();
        cache.save_module_records(&outcome, &["demo"], &elab, &mut PsiHashIndex::new()).unwrap();
        (cache, outcome.records)
    }

    #[test]
    fn selective_lookup_isolates_damage_and_keeps_the_open_snapshot() {
        let (cache, records) = fixture("snapshot");
        let path = cache.module_path("demo");
        let open = || ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        let mut original = open();
        let mut bytes = std::fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        write_atomic(&path, &bytes).unwrap();

        // Atomic publication between opening the index and reading a record
        // cannot mix the new file's contents into an in-flight lookup.
        let (first, second) = (&records[0].source, &records[1].source);
        assert!(original.lookup("demo", second).is_some());
        assert!(original.lookup("demo", first).is_some());
        assert_eq!(original.lookup("demo", second).unwrap().0.source, *second);
        let mut damaged = open();
        assert!(damaged.lookup("demo", "absent").is_none());
        assert!(damaged.records.is_empty());
        assert!(damaged.lookup("demo", first).is_some());
        assert!(damaged.lookup("demo", second).is_none());
        assert_eq!(damaged.records.len(), 1);
        assert!(cache.load_module_records("demo", ImageFreshness::Exact).is_none());
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn directory_rejects_damage_wrong_keys_and_out_of_bounds_lengths() {
        let (cache, records) = fixture("directory");
        let path = cache.module_path("demo");
        let bytes = std::fs::read(&path).unwrap();
        let exact = || ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits);
        let end = HEADER + records.len() * ENTRY;
        let publish = |mut data: Vec<u8>| {
            let hash = sha256(&data[..end]);
            data[end..end + CHECKSUM].copy_from_slice(&hash);
            write_atomic(&path, &data).unwrap();
        };
        for limits in [
            ModuleImageLimits { max_bytes: bytes.len() - 1, ..cache.limits },
            ModuleImageLimits { max_sequence: records.len() - 1, ..cache.limits },
        ] {
            assert!(ModuleRecords::open(&path, ImageFreshness::Exact, limits).is_none());
        }
        assert!(exact().unwrap().lookup("other", &records[0].source).is_none());
        let mut data = bytes.clone();
        data[HEADER] ^= 1;
        write_atomic(&path, &data).unwrap();
        assert!(exact().is_none(), "bad directory checksum");
        publish(data);
        assert!(exact().unwrap().into_bundle("demo").is_none(), "source hash must match payload");

        let mut data = bytes.clone();
        data[HEADER + 32..HEADER + 40].copy_from_slice(&u64::MAX.to_le_bytes());
        publish(data);
        assert!(exact().is_none());
        write_atomic(&path, &bytes[..bytes.len() - 1]).unwrap();
        assert!(exact().is_none());
        let mut stale = bytes;
        stale[8] ^= 1;
        publish(stale);
        assert!(exact().is_none());
        assert!(!cache.has_module_records("demo", ImageFreshness::Exact));
        assert!(cache.load_module_records("demo", ImageFreshness::AcceptStale).is_some());
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn partial_update_keeps_other_payloads_without_decoding_them() {
        let (cache, records) = fixture("merge");
        let path = cache.module_path("demo");
        let mut previous = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        let old = previous.payload(1).unwrap();
        let unchanged = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        assert!(encode(vec![(&records[0], vec![])], Some(unchanged), false, cache.limits).is_none());
        let mut helper = records[0].clone();
        helper.span_start += 1;
        let bytes = encode(vec![(&helper, vec![])], Some(previous), false, cache.limits).unwrap();
        write_atomic(&path, &bytes).unwrap();
        let mut merged = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        assert_eq!(merged.entries.len(), 2);
        assert_eq!(merged.payload(1).unwrap(), old);
        assert_eq!(merged.lookup("demo", &helper.source).unwrap().0.span_start, helper.span_start);
        assert_eq!(merged.records.len(), 1);
        let _ = std::fs::remove_dir_all(cache.dir);
    }
}
