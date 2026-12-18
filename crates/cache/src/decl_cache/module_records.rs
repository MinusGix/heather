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

use super::edit_runs::{self, Runs};
use super::exact_edit::Base;
use super::{
    Counter, DeclRecord, DepSlot, Hash, ImageFreshness, LoadedSccBundle, MAX_CACHED_MODULE_RECORDS,
    ModuleImageLimits, Reader, SemanticsIdentity, Timer, encode_record_block, sha256, stats,
    decode_decl_records, positions_match, put_bytes, read_dep_slots, read_warnings,
};

pub(super) const MAGIC: &[u8; 8] = b"HTHMOD\0\x01";
// The extended directory binds this target's ordered records to the
// full exact snapshot published from the very same outcome.
const WITH_BASE: &[u8; 8] = b"HTHMOD\0\x02";

pub(super) fn is_module(magic: &[u8]) -> bool {
    magic == MAGIC || magic == WITH_BASE
}

// All lengths and counts are little-endian u64. A directory entry is
// SHA-256(source), payload length and SHA-256(payload), in file order.
const HEADER: usize = 8 + 32 + 8;
const ENTRY: usize = 32 + 8 + 32;
const CHECKSUM: usize = 32;
const PATCH_MAGIC: &[u8; 8] = b"HTHPAT\0\x02";
const MAX_PATCH_BYTES: usize = 1 << 20;

#[derive(Clone, Copy)]
struct Entry {
    key: Hash,
    offset: usize,
    length: usize,
    digest: Hash,
    // Original position in the full directory, absent for inline payloads.
    ordinal: Option<usize>,
    shift: i64,
}

pub(super) struct ModuleRecords {
    pub semantics: SemanticsIdentity,
    file: BufReader<File>,
    position: usize,
    entries: Vec<Entry>,
    directory_hash: Hash,
    pub base: Option<Base>,
    pub base_len: usize,
    patch: HashMap<usize, Vec<u8>>,
    index: HashMap<Hash, usize>,
    // A suspended item can be requested again after its dependencies commit.
    pub records: HashMap<String, (DeclRecord, Vec<DepSlot>, usize)>,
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
        if !is_module(&directory[..8]) {
            return None;
        }
        let semantics = SemanticsIdentity::from_bytes(directory[8..40].try_into().ok()?);
        if freshness == ImageFreshness::Exact && semantics != SemanticsIdentity::current() {
            return None;
        }
        let count = usize::try_from(u64::from_le_bytes(directory[40..].try_into().ok()?)).ok()?;
        let start = if &directory[..8] == WITH_BASE { HEADER + 64 } else { HEADER };
        let end = start.checked_add(count.checked_mul(ENTRY)?)?;
        let position = end.checked_add(CHECKSUM)?;
        if count > limits.max_sequence || position > size {
            return None;
        }
        directory.resize(position, 0);
        file.read_exact(&mut directory[HEADER..]).ok()?;
        if sha256(&directory[..end]) != directory[end..] {
            return None;
        }
        let base = if start > HEADER {
            Some(Base::read(&mut Reader(&directory[HEADER..start]))?)
        } else {
            None
        };
        let mut entries = Vec::with_capacity(count);
        let mut offset = position;
        for chunk in directory[start..end].chunks_exact(ENTRY) {
            let key = chunk[..32].try_into().ok()?;
            let length = usize::try_from(u64::from_le_bytes(chunk[32..40].try_into().ok()?)).ok()?;
            let digest = chunk[40..].try_into().ok()?;
            if length == 0 || length > size - offset {
                return None;
            }
            entries.push(Entry {
                key, offset, length, digest, ordinal: Some(entries.len()), shift: 0,
            });
            offset += length;
        }
        if offset != size {
            return None;
        }
        let directory_hash = directory[end..].try_into().ok()?;
        let mut store = Self {
            semantics, file: BufReader::new(file), position, entries, directory_hash, base,
            base_len: count, index: HashMap::with_capacity(count),
            records: HashMap::new(), limits, patch: HashMap::new(),
        };
        // A missing, damaged or superseded patch leaves a usable older
        // snapshot. All ordinary dependency and source checks still apply.
        if let Some((entries, patch)) = store.read_patch(path) {
            store.entries = entries;
            store.patch = patch;
        }
        store.index.extend(store.entries.iter().enumerate().map(|(i, e)| (e.key, i)));
        stats::count(Counter::DeclBundlesDecoded);
        Some(store)
    }

    // One cumulative patch, never a chain. Bind it to this exact directory
    // (including all payload hashes), and validate fully before applying it.
    fn read_patch(&self, path: &Path) -> Option<(Vec<Entry>, HashMap<usize, Vec<u8>>)> {
        let file = File::open(path.with_extension("patch.hscc")).ok()?;
        let limit = MAX_PATCH_BYTES.min(self.limits.max_bytes);
        let mut bytes = Vec::new();
        file.take(limit as u64 + 1).read_to_end(&mut bytes).ok()?;
        let end = bytes.len().checked_sub(CHECKSUM)?;
        if bytes.len() > limit || sha256(&bytes[..end]) != bytes[end..] {
            return None;
        }
        let mut r = Reader(&bytes[..end]);
        if r.take(8)? != PATCH_MAGIC || r.take(32)? != self.directory_hash {
            return None;
        }
        let len = edit_runs::output_len(r.size()?, self.base_len, self.limits.max_sequence)?;
        let runs = r.bytes()?;
        let mut entries = Vec::with_capacity(len);
        let mut patch = HashMap::new();
        let mut remaining = self.payload_budget();
        edit_runs::read(runs, self.base_len, len, |copy| {
            let entry = if let Some((ordinal, shift)) = copy {
                Entry { shift, ..self.entries[ordinal] }
            } else {
                let key = r.take(32)?.try_into().ok()?;
                let shift = i64::from_le_bytes(r.take(8)?.try_into().ok()?);
                let payload = r.bytes()?;
                if payload.is_empty() {
                    return None;
                }
                patch.insert(entries.len(), payload.to_vec());
                Entry {
                    key, shift, ordinal: None, offset: 0,
                    length: payload.len(), digest: sha256(payload),
                }
            };
            remaining = remaining.checked_sub(ENTRY + entry.length)?;
            entries.push(entry);
            Some(())
        })?;
        r.0.is_empty().then_some((entries, patch))
    }

    // The logical module must fit the same limits as a full publication.
    fn payload_budget(&self) -> usize {
        self.limits.max_bytes - HEADER - CHECKSUM - if self.base.is_some() { 64 } else { 0 }
    }

    // Positions in the current directory can differ from both the original
    // ordinal and the incoming order. Track the shift from the stored bytes,
    // including shifts already applied when the current patch was opened.
    fn retained(&self, record: &DeclRecord, slots: &[DepSlot]) -> Option<(usize, i64)> {
        if !record.was_replayed() {
            return None;
        }
        let (old, deps, at) = self.records.get(&record.source)?;
        if old.static_fingerprint != record.static_fingerprint
            || old.export_proofs_captured != record.export_proofs_captured
            || !super::reusable_dependencies(deps, slots)
        {
            return None;
        }
        let delta = i64::try_from(record.span_start).ok()? - i64::try_from(old.span_start).ok()?;
        Some((*at, self.entries[*at].shift.checked_add(delta)?))
    }

    // Inline payloads never belong to the full exact snapshot.
    pub fn base_reference(&self, record: &DeclRecord, slots: &[DepSlot]) -> Option<(usize, i64)> {
        let (at, shift) = self.retained(record, slots)?;
        Some((self.entries[at].ordinal?, shift))
    }

    pub fn encode_patch(&self, incoming: &[(&DeclRecord, Vec<DepSlot>)]) -> Option<Vec<u8>> {
        let n = self.base_len;
        let limit = MAX_PATCH_BYTES.min(self.limits.max_bytes);
        if self.semantics != SemanticsIdentity::current() || n < 4
            || incoming.len().abs_diff(n) > n / 4 || incoming.len() > self.limits.max_sequence
            || incoming.iter().filter(|(r, _)| !r.was_replayed()).count() > n / 4
        {
            return None;
        }
        let mut runs = Runs::default();
        let mut inline = Vec::new();
        let mut count = 0;
        let mut remaining = self.payload_budget();
        for (record, slots) in incoming {
            let retained = self.retained(record, slots);
            if let Some((at, shift)) = retained
                && let Some(ordinal) = self.entries[at].ordinal
            {
                runs.copy(ordinal, shift)?;
                remaining = remaining.checked_sub(ENTRY + self.entries[at].length)?;
                continue;
            }
            count += 1;
            if count > n / 4 {
                return None;
            }
            runs.inline();
            let mut encoded = Vec::new();
            let (key, shift, payload) = if let Some((at, shift)) = retained {
                (self.entries[at].key, shift, self.patch.get(&at)?)
            } else {
                encode_record_block(&mut encoded, std::slice::from_ref(*record),
                    std::slice::from_ref(slots), self.limits)?;
                (sha256(record.source.as_bytes()), 0, &encoded)
            };
            remaining = remaining.checked_sub(ENTRY + payload.len())?;
            if inline.len() + payload.len() + 48 > limit {
                return None;
            }
            inline.extend_from_slice(&key);
            inline.extend_from_slice(&shift.to_le_bytes());
            put_bytes(&mut inline, payload);
        }
        let runs = runs.finish(n)?;
        if 8 + 32 + 8 + 8 + runs.len() + inline.len() + CHECKSUM > limit {
            return None;
        }
        let mut out = Vec::new();
        out.extend_from_slice(PATCH_MAGIC);
        out.extend_from_slice(&self.directory_hash);
        out.extend_from_slice(&(incoming.len() as u64).to_le_bytes());
        put_bytes(&mut out, &runs);
        out.extend_from_slice(&inline);
        out.extend_from_slice(&sha256(&out));
        Some(out)
    }

    fn payload(&mut self, i: usize) -> Option<Vec<u8>> {
        if let Some(bytes) = self.patch.get(&i) {
            return Some(bytes.clone());
        }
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

    fn decode(
        &mut self, i: usize, module: &str, accept: impl FnOnce(&[DepSlot]) -> Option<()>,
    ) -> Option<(DeclRecord, Vec<DepSlot>)> {
        let bytes = self.payload(i)?;
        let mut r = Reader(&bytes);
        let terms = r.bytes()?;
        if r.size()? != 1 {
            return None;
        }
        // The slots follow the length-prefixed terms. Reject a stale
        // dependency before allocating the declaration's syntax tree.
        let slots = read_dep_slots(&mut r, self.limits)?;
        accept(&slots)?;
        let mut records = decode_decl_records(terms, self.limits).ok()?;
        if records.len() != 1 {
            return None;
        }
        stats::count(Counter::DeclRecordsDecoded);
        let mut record = records.pop()?;
        if record.module != module || !positions_match(&record, &slots) {
            return None;
        }
        read_warnings(r, std::slice::from_mut(&mut record), self.limits)?;
        let shift = isize::try_from(self.entries[i].shift).ok()?;
        record.move_to_span(record.span_start.checked_add_signed(shift)?)?;
        Some((record, slots))
    }

    pub fn lookup_if(
        &mut self, module: &str, source: &str, accept: impl FnOnce(&[DepSlot]) -> Option<()>,
    ) -> Option<&DeclRecord> {
        let _load = stats::guard(Timer::DeclLoad);
        if let Some((_, slots, _)) = self.records.get(source) {
            accept(slots)?;
        } else {
            // Missing dependencies may commit and allow a later retry.
            let i = *self.index.get(&sha256(source.as_bytes()))?;
            let (record, slots) = self.decode(i, module, accept)?;
            if record.source != source {
                return None;
            }
            self.records.insert(source.to_owned(), (record, slots, i));
        }
        Some(&self.records.get(source)?.0)
    }

    #[cfg(test)]
    fn lookup(&mut self, module: &str, source: &str) -> Option<&DeclRecord> {
        self.lookup_if(module, source, |_| Some(()))
    }

    pub fn into_bundle(mut self, module: &str) -> Option<LoadedSccBundle> {
        let _load = stats::guard(Timer::DeclLoad);
        let mut records = Vec::with_capacity(self.entries.len());
        let mut dep_slots = Vec::with_capacity(self.entries.len());
        for i in 0..self.entries.len() {
            let (record, slots) = self.decode(i, module, |_| Some(()))?;
            if sha256(record.source.as_bytes()) != self.entries[i].key {
                return None;
            }
            records.push(record);
            dep_slots.push(slots);
        }
        Some(LoadedSccBundle {
            semantics: self.semantics, scopes: Vec::new(), reexport_aliases: Vec::new(),
            records, dep_slots, import_warnings: Vec::new(), proof_index: None, environment: None,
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
    base: Option<Base>,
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
    directory.extend_from_slice(if base.is_some() { WITH_BASE } else { MAGIC });
    directory.extend_from_slice(&SemanticsIdentity::current().bytes());
    directory.extend_from_slice(&[0; 8]);
    if let Some(base) = base {
        base.write(&mut directory);
    }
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
        fixture_with_source(tag, "fn helper(n: Nat) -> Nat { Succ(n) }\n\
                                  theorem ok(): helper(1) = 2 { refl }\n")
    }

    fn fixture_with_source(tag: &str, src: &str) -> (DeclRecordCache, Vec<DeclRecord>) {
        let root = std::env::temp_dir().join(format!("heather-index-{tag}-{}", std::process::id()));
        let cache = DeclRecordCache::new(&root);
        let mut elab = Elaborator::with_prelude().unwrap();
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
        assert_eq!(original.lookup("demo", second).unwrap().source, *second);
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
    fn consecutive_edits_patch_only_replacements_and_preserve_shifted_spans() {
        let root = std::env::temp_dir().join(format!("heather-patch-{}", std::process::id()));
        let cache = DeclRecordCache::new(&root);
        let path = cache.module_path("demo");
        let patch = path.with_extension("patch.hscc");
        let check = |source: &str, fresh: usize| {
            let mut elab = Elaborator::with_prelude().unwrap();
            let mut provider = super::super::DemandDeclProvider::new(
                &cache, ImageFreshness::Exact, &[], None,
            );
            let outcome = elab.elab_modules_on_demand(
                &[("demo", source, LintProfile::Default)], &[0], Some(&mut provider), true,
            ).unwrap();
            assert_eq!(outcome.elaborated_items, fresh);
            provider.publish(&outcome, &elab, &["demo"], None);
            let stored = cache.load_module_records("demo", ImageFreshness::Exact).unwrap();
            assert_eq!(stored.records.len(), outcome.records.len());
            for (disk, live) in stored.records.iter().zip(&outcome.records) {
                assert_eq!(disk.source, live.source);
                assert_eq!(disk.span_start, live.span_start);
                assert!(!disk.was_replayed(), "provenance belongs to this check only");
            }
        };
        let src: String = (0..8).map(|i| format!("fn f{i}() -> Nat {{ {i} }}\n")).collect();
        check(&src, 8);
        let base = std::fs::read(&path).unwrap();
        let first = src.replace("{ 3 }", "{ 333 }");
        check(&first, 1);
        let mut snapshot = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        assert_eq!(snapshot.patch.len(), 1);
        let second = first.replace("{ 0 }", "{ 1000 }");
        check(&second, 1);
        assert_eq!(std::fs::read(&path).unwrap(), base);
        let bytes = std::fs::read(&patch).unwrap();
        assert!(bytes.len() < base.len());
        // Neither a torn patch nor one built against a different base
        // may replace a single position in the current directory.
        let mut damaged = bytes.clone();
        *damaged.last_mut().unwrap() ^= 1;
        write_atomic(&patch, &damaged).unwrap();
        assert!(ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap().patch.is_empty());
        write_atomic(&patch, &bytes).unwrap();
        check(&second.replace("{ 1 }", "{ 11 }"), 1);
        assert!(!patch.exists(), "the third replacement compacts the store");
        write_atomic(&patch, &bytes).unwrap();
        assert!(ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap().patch.is_empty());
        assert!(snapshot.decode(3, "demo", |_| Some(())).unwrap().0.source.contains("333"));
        let _ = std::fs::remove_dir_all(root);
    }

    #[test]
    fn publication_upgrades_unhinted_anonymous_slots() {
        use crate::decl_cache::DemandDeclProvider;

        let src = "inductive Token { First, Second }\n\
                   fn keep(t: Token) -> Token { t }\n";
        let (cache, _) = fixture_with_source("upgrade", src);
        let load = || cache.load_module_records("demo", ImageFreshness::Exact).unwrap();
        let mut bundle = load();
        for slot in bundle.dep_slots.iter_mut().flatten() {
            slot.owner_hint = None;
        }
        let incoming = bundle.records.iter().zip(bundle.dep_slots).collect();
        let bytes = encode(incoming, None, true, None, cache.limits).unwrap();
        write_atomic(&cache.module_path("demo"), &bytes).unwrap();

        let mut elab = Elaborator::with_prelude().unwrap();
        let mut provider = DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None);
        let out = elab.elab_items_on_demand(
            &[("demo", src, LintProfile::Default)], &[(0, 1)], Some(&mut provider), true,
        ).unwrap();
        assert_eq!(out.replayed_items, 2);
        // Even an upstream module that replayed unchanged should learn
        // the owner, so the next check can schedule Token immediately.
        provider.publish(&out, &elab, &[], None);
        assert!(load().dep_slots.iter().flatten().any(|slot|
            slot.global_key.is_none() && slot.owner_hint.as_deref() == Some("demo::Token")));
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn anonymous_bindings_schedule_their_inductive_but_still_require_the_hash() {
        use crate::decl_cache::DemandDeclProvider;
        use heather_elab::stats::{self, ScopeKind};

        let src = "inductive Token { First, Second }\n\
                   fn keep(t: Token) -> Token { t }\n";
        let (cache, _) = fixture_with_source("anonymous", src);
        let check = |expected_replays| {
            let mut elab = Elaborator::with_prelude().unwrap();
            let mut provider = DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None);
            stats::enable();
            let result = elab.elab_items_on_demand(
                &[("demo", src, LintProfile::Default)], &[(0, 1)], Some(&mut provider), true,
            );
            stats::disable();
            let rows = stats::take_rows();
            let out = result.unwrap();
            assert_eq!(out.replayed_items, expected_replays);
            assert_eq!(out.records.len(), 2);
            assert!(out.records[0].was_replayed());
            assert!(!rows.iter().any(|row| row.kind == ScopeKind::Retry));
        };
        check(2);

        // Keep the owner hint and a valid payload checksum, change just
        // one anonymous binding identity. Only Token can still replay.
        let mut bundle = cache.load_module_records("demo", ImageFreshness::Exact).unwrap();
        let slot = bundle.dep_slots[1].iter_mut()
            .find(|s| s.owner_hint.as_deref() == Some("demo::Token")).unwrap();
        assert!(slot.global_key.is_none());
        slot.hash[0] ^= 1;
        let incoming = bundle.records.iter().zip(bundle.dep_slots).collect();
        let bytes = encode(incoming, None, true, None, cache.limits).unwrap();
        write_atomic(&cache.module_path("demo"), &bytes).unwrap();
        check(1);
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn scheduling_a_named_slot_cannot_bypass_an_anonymous_hash_mismatch() {
        use crate::decl_cache::DemandDeclProvider;
        use heather_elab::stats::{self, ScopeKind};

        let src = "fn helper(n: Nat) -> Nat { Succ(n) }\n\
                   fn two() -> Nat { 2 }\n\
                   theorem ok(): helper(1) = two() { refl }\n";
        let (cache, _) = fixture_with_source("mixed-slots", src);
        let mut bundle = cache.load_module_records("demo", ImageFreshness::Exact).unwrap();
        let slot = bundle.dep_slots[2].iter_mut()
            .find(|slot| slot.global_key.as_deref() == Some("demo::two")).unwrap();
        slot.global_key = None;
        slot.hash = [0; 32];
        let incoming = bundle.records.iter().zip(bundle.dep_slots).collect();
        let bytes = encode(incoming, None, true, None, cache.limits).unwrap();
        write_atomic(&cache.module_path("demo"), &bytes).unwrap();

        let mut elab = Elaborator::with_prelude().unwrap();
        let mut provider = DemandDeclProvider::new(&cache, ImageFreshness::Exact, &[], None);
        stats::enable();
        // Commit two first. Only helper is still missing when ok starts.
        let result = elab.elab_items_on_demand(
            &[("demo", src, LintProfile::Default)], &[(0, 1), (0, 2)], Some(&mut provider), true,
        );
        stats::disable();
        let rows = stats::take_rows();
        let out = result.unwrap();
        assert_eq!((out.replayed_items, out.elaborated_items), (2, 1));
        assert!(out.records[1].was_replayed(), "the named helper should replay");
        assert!(!out.records[2].was_replayed(), "the theorem needs a fresh check");
        assert!(!rows.iter().any(|row| row.kind == ScopeKind::Retry),
            "the named helper should be ready before the theorem starts");
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn unavailable_slots_can_retry_without_decoding_the_record() {
        let (cache, records) = fixture("slots");
        let mut store = ModuleRecords::open(
            &cache.module_path("demo"), ImageFreshness::Exact, cache.limits,
        ).unwrap();
        let source = &records[1].source;
        assert!(store.lookup_if("demo", source, |slots| {
            assert!(!slots.is_empty());
            None
        }).is_none());
        assert!(store.records.is_empty());
        assert!(store.lookup("demo", source).is_some());
        assert!(store.lookup_if("demo", source, |_| None).is_none());
        let _ = std::fs::remove_dir_all(cache.dir);
    }

    #[test]
    fn partial_update_keeps_other_payloads_without_decoding_them() {
        let (cache, records) = fixture("merge");
        let path = cache.module_path("demo");
        let mut previous = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        let old = previous.payload(1).unwrap();
        let unchanged = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        assert!(encode(vec![(&records[0], vec![])], Some(unchanged), false, None, cache.limits).is_none());
        let mut helper = records[0].clone();
        helper.span_start += 1;
        let bytes = encode(vec![(&helper, vec![])], Some(previous), false, None, cache.limits).unwrap();
        write_atomic(&path, &bytes).unwrap();
        let mut merged = ModuleRecords::open(&path, ImageFreshness::Exact, cache.limits).unwrap();
        assert_eq!(merged.entries.len(), 2);
        assert_eq!(merged.payload(1).unwrap(), old);
        assert_eq!(merged.lookup("demo", &helper.source).unwrap().span_start, helper.span_start);
        assert_eq!(merged.records.len(), 1);
        let _ = std::fs::remove_dir_all(cache.dir);
    }
}
