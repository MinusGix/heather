//! What an earlier check found out about a module, so that a check of
//! unchanged files opens nothing.
//!
//! A receipt belongs to the text of a module and to what its imports offered.
//! While both are the same, the module is still correct, and it offers the
//! same as before. When an import's offer changes (for example after a new
//! theorem), the receipt also records what this module loaded, asked for, and
//! read from registries, so unaffected importers can stay closed without
//! opening their segments or parsing their sources.
use super::{Declared, Hash, Segment, Warning, digest, field, storage::{publish, read_warnings, write_warnings}};
use heather_elab_v2_arena::MEMBER;
use heather_k1::hash::HashSet;
use heather_k1_store as store;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{self, Read, Result, Seek, SeekFrom, Write},
    path::Path,
    sync::{Arc, OnceLock},
};

/// All that an importer can depend on, including through its other imports.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Offer {
    names: Hash,
    /// Proofs matter to importers only where axioms are in use: a tactic
    /// from a module may then rest on one.
    proofs: Hash,
    pub(super) assumes: bool,
    /// Kernel `Decl::Axiom` entries in this module's compiled segment.
    axioms: usize,
}

/// Non-transitive surface of a module used both to compute its compositional
/// [`Offer`] and to diff an edited module against its previous check.
#[derive(Clone, Debug)]
pub(super) struct OwnSurface {
    pub own_outline: Hash,
    pub own_proofs: Hash,
    pub filters_hash: Hash,
    pub has_facade: bool,
    pub phase: u8,
    pub dependencies: Vec<String>,
    /// `(name, interface, private)` in declaration order.
    pub rows: Vec<(String, Hash, bool)>,
    pub helpers_hash: Hash,
    pub designations_hash: Hash,
    pub laws_hash: Hash,
    pub runs_hash: Hash,
    /// `(class_name, digest of own instance rows for that class)` sorted by class name.
    pub instance_classes: Vec<(String, Hash)>,
    /// `(table_name, digest of own registry entries for that table)` sorted by table name.
    pub tables: Vec<(String, Hash)>,
}

/// Everything needed to decide whether an unchanged module stays closed when
/// an import's [`Offer`] changed (Case B skip).
#[derive(Clone, Debug)]
pub(super) struct SkipInfo {
    /// Sorted unique imported module names that had at least one symbol loaded.
    pub loaded_mods: Vec<String>,
    /// Bloom filter over `"mod\0decl"` for every imported symbol loaded during elaboration.
    pub loaded_bloom: Vec<u64>,
    /// Bloom filter over all names queried via `Imports` (including `MEMBER` queries).
    pub asked_bloom: Vec<u64>,
    /// Whether any `MEMBER` query was recorded in `asked`.
    pub asked_has_member: bool,
    /// Sorted union of `registry_reads.classes` and `test_reads.classes`.
    pub reads_classes: Vec<String>,
    /// Sorted union of `registry_reads.tables` and `test_reads.tables`.
    pub reads_tables: Vec<String>,
    /// Modules participating in `age_pairs`, paired with their transitive dependency count.
    pub age_mods: Vec<(String, u16)>,
    /// Competing module pairs `(a_idx, b_idx)` indexing into `age_mods`.
    pub age_pairs: Vec<(u16, u16)>,
    /// Modules that can be targets of `names.brings(_, dst)`.
    pub brings_dst: Vec<String>,
    /// Sorted unique names selected by `import dep::{...}` (plus selected family members).
    pub selection_names: Vec<String>,
    /// Bloom filter over visible non-helper names (non-empty only for `export import` glob facades).
    pub glob_bloom: Vec<u64>,
}

/// Compact diff of import surface changes propagated along the module DAG so
/// downstream modules can decide Case-B skips without opening segments.
#[derive(Clone, Debug, Default)]
pub(super) struct Delta {
    pub unknown: bool,
    pub changed_or_removed: BTreeMap<String, BTreeSet<String>>,
    pub added_public: Vec<(String, String)>,
    pub changed_classes: BTreeSet<String>,
    pub changed_tables: BTreeSet<String>,
    pub new_dep_modules: BTreeSet<String>,
    pub removed_dep_modules: BTreeSet<String>,
    pub dep_size_delta: BTreeMap<String, isize>,
}

impl Delta {
    pub fn unknown() -> Self {
        Self { unknown: true, ..Self::default() }
    }

    pub fn is_empty(&self) -> bool {
        !self.unknown
            && self.changed_or_removed.is_empty()
            && self.added_public.is_empty()
            && self.changed_classes.is_empty()
            && self.changed_tables.is_empty()
            && self.new_dep_modules.is_empty()
            && self.removed_dep_modules.is_empty()
            && self.dep_size_delta.is_empty()
    }

    pub fn merge_into(&mut self, other: &Self) {
        if self.unknown { return }
        if other.unknown {
            *self = Self::unknown();
            return
        }
        for (m, names) in &other.changed_or_removed {
            self.changed_or_removed.entry(m.clone()).or_default().extend(names.iter().cloned());
        }
        self.added_public.extend(other.added_public.iter().cloned());
        self.changed_classes.extend(other.changed_classes.iter().cloned());
        self.changed_tables.extend(other.changed_tables.iter().cloned());
        self.new_dep_modules.extend(other.new_dep_modules.iter().cloned());
        self.removed_dep_modules.extend(other.removed_dep_modules.iter().cloned());
        for (m, &d) in &other.dep_size_delta {
            self.dep_size_delta.insert(m.clone(), d);
        }
    }

    pub fn normalize(&mut self) {
        self.added_public.sort_unstable();
        self.added_public.dedup();
    }
}

/// Pinned segment coordinates, header/export hashes, and module outline stored
/// in a Case-A [`Receipt`] so settled dependencies can open directly from
/// [`PackStore`] in `O(|own_rows|)` without re-parsing ASTs or re-planning
/// 30,000 transitive slots.
#[derive(Clone, Debug)]
pub(super) struct SettledPin {
    pub segment_key: Hash,
    pub header_hash: Hash,
    pub interface: Hash,
    pub exported_rows_hash: Hash,
    pub import_phase: u8,
    pub has_test_reads: bool,
    pub scope_is_none: bool,
    pub trivial_vis: bool,
    pub rows: Vec<(String, u8)>,
    pub widths: Vec<u16>,
    pub private: BTreeSet<String>,
    pub filters: Vec<super::Filter>,
    pub runs: Vec<(String, Vec<String>)>,
}

#[derive(Clone, Debug)]
pub(super) enum LazySettledPin {
    /// Unparsed `SettledPin` slice inside `ReceiptStore.idx`, decoded lazily only
    /// when a settled module's segment is opened.
    Raw {
        buf: Arc<[u8]>,
        start: usize,
        end: usize,
    },
    Parsed(Box<SettledPin>),
}

impl LazySettledPin {
    pub(super) fn decode(&self) -> Option<std::borrow::Cow<'_, SettledPin>> {
        match self {
            Self::Parsed(pin) => Some(std::borrow::Cow::Borrowed(pin)),
            Self::Raw { buf, start, end } => {
                let mut slice = buf.get(*start..*end)?;
                let pin = read_settled_pin(&mut slice)?;
                slice.is_empty().then_some(std::borrow::Cow::Owned(*pin))
            }
        }
    }
}

/// Zero-allocation receipt header summary for [`super::unchecked`].
#[derive(Clone, Copy, Debug)]
pub(super) struct ReceiptHeader {
    pub text: Hash,
    stamp: Hash,
    pub offer: Offer,
    pub tests_checked: bool,
}

impl ReceiptHeader {
    pub fn matches(&self, stamp: Hash) -> bool { self.stamp == stamp }
}

type TailData = (OwnSurface, Option<SkipInfo>);

const IDX_FILE: &str = "receipts.idx";
const TAIL_FILE: &str = "receipts.tail";
const LOCK_FILE: &str = "receipts.lock";
const IDX_MAGIC: &[u8; 4] = b"K1I2";
const TAIL_MAGIC: &[u8; 4] = b"K1T2";
const IDX_HEADER: usize = 16;
const IDX_DIR_ENTRY: usize = 24;
const TAIL_HEADER: usize = 12;
const TAIL_LOC_BYTES: usize = 20;
const MAX_IDX_BYTES: u64 = 128 * 1024 * 1024;
const MAX_TAIL_LEN: u32 = 64 * 1024 * 1024;
const COMPACT_MIN_BYTES: u64 = 16 * 1024 * 1024;

#[derive(Debug)]
struct TailFile {
    #[cfg(unix)]
    file: File,
    #[cfg(not(unix))]
    file: std::sync::Mutex<File>,
    generation: u64,
}

impl TailFile {
    fn open(path: &Path) -> Option<Self> {
        let mut file = File::open(path).ok()?;
        let mut hdr = [0u8; TAIL_HEADER];
        file.read_exact(&mut hdr).ok()?;
        if &hdr[..4] != TAIL_MAGIC { return None }
        let generation = u64::from_le_bytes(hdr[4..12].try_into().ok()?);
        Some(Self {
            #[cfg(unix)]
            file,
            #[cfg(not(unix))]
            file: std::sync::Mutex::new(file),
            generation,
        })
    }

    fn read_slice(&self, offset: u64, len: u32, expected_sum: u64) -> Option<Box<[u8]>> {
        if offset < TAIL_HEADER as u64 || len > MAX_TAIL_LEN { return None }
        let mut buf = vec![0u8; len as usize];
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;
            self.file.read_exact_at(&mut buf, offset).ok()?;
        }
        #[cfg(not(unix))]
        {
            let mut f = self.file.lock().ok()?;
            f.seek(SeekFrom::Start(offset)).ok()?;
            f.read_exact(&mut buf).ok()?;
        }
        if store::checksum(&buf) != expected_sum { return None }
        Some(buf.into_boxed_slice())
    }
}

fn decode_tail(mut data: &[u8]) -> Option<Box<TailData>> {
    let own = read_own(&mut data)?;
    let has_skip = *data.split_off_first()? != 0;
    let skip = if has_skip { Some(read_skip(&mut data)?) } else { None };
    data.is_empty().then(|| Box::new((own, skip)))
}

fn encode_tail_into(out: &mut Vec<u8>, own: &OwnSurface, skip: Option<&SkipInfo>) {
    write_own(out, own);
    match skip {
        None => out.push(0),
        Some(skip) => {
            out.push(1);
            write_skip(out, skip);
        }
    }
}

#[derive(Debug)]
enum Tail {
    /// Unparsed serialized `(OwnSurface, Option<SkipInfo>)` stored in `receipts.tail`,
    /// read lazily via `pread` and decoded only on first Case-A miss.
    Disk {
        file: Arc<TailFile>,
        offset: u64,
        len: u32,
        checksum: u64,
        parsed: OnceLock<Option<Box<TailData>>>,
    },
    Parsed(Box<TailData>),
}

impl Tail {
    fn get(&self) -> Option<&(OwnSurface, Option<SkipInfo>)> {
        match self {
            Tail::Parsed(boxed) => Some(boxed),
            Tail::Disk { file, offset, len, checksum, parsed } => parsed.get_or_init(|| {
                let bytes = file.read_slice(*offset, *len, *checksum)?;
                decode_tail(&bytes)
            }).as_deref(),
        }
    }

    fn get_mut(&mut self) -> Option<&mut (OwnSurface, Option<SkipInfo>)> {
        if let Tail::Disk { .. } = self {
            let parsed = self.get()?.clone();
            *self = Tail::Parsed(Box::new(parsed));
        }
        match self {
            Tail::Parsed(boxed) => Some(boxed),
            Tail::Disk { .. } => unreachable!(),
        }
    }
}

#[derive(Debug)]
pub struct Receipt {
    pub text: Hash,
    /// The text, and what the imports offered.
    stamp: Hash,
    pub offer: Offer,
    pub declared: Declared,
    pub warnings: Vec<Warning>,
    /// Whether `test theorem`s in this module were checked (always true when `declared.tests == 0`).
    pub tests_checked: bool,
    own_outline: Hash,
    own_proofs: Hash,
    pub(super) settled: Option<LazySettledPin>,
    tail: Tail,
}

/// Compare this with the one in the receipt.
pub fn stamp(name: &str, text: Hash, imports: &[(&str, Offer)]) -> Hash {
    let mut bytes = super::KEY.to_vec();
    field(&mut bytes, name.as_bytes());
    bytes.extend(text);
    let assumes = imports.iter().any(|(_, offer)| offer.assumes);
    bytes.push(assumes.into());
    for (name, offer) in imports {
        field(&mut bytes, name.as_bytes());
        bytes.extend(offer.names);
        if assumes { bytes.extend(offer.proofs) }
    }
    digest(&bytes)
}

impl Offer {
    pub(super) fn of_parts(
        own_outline: Hash,
        own_proofs: Hash,
        axioms: usize,
        has_declared_axioms: bool,
        imports: &[(&str, Offer)],
    ) -> Self {
        let mut names = Vec::with_capacity(32 + imports.len() * 48);
        let mut proofs = Vec::with_capacity(32 + imports.len() * 48);
        names.extend_from_slice(&own_outline);
        proofs.extend_from_slice(&own_proofs);
        for (dep, offer) in imports {
            field(&mut names, dep.as_bytes());
            names.extend(offer.names);
            field(&mut proofs, dep.as_bytes());
            proofs.extend(offer.proofs);
        }
        let assumes = axioms > 0 || has_declared_axioms || imports.iter().any(|(_, offer)| offer.assumes);
        Self { names: digest(&names), proofs: digest(&proofs), assumes, axioms }
    }

    pub fn of(segment: &Segment, declared: &Declared, imports: &[(&str, Offer)]) -> Self {
        let own = segment.own.as_ref().expect("segment built with receipt metadata");
        Self::of_parts(
            own.own_outline,
            own.own_proofs,
            segment.kernel_axioms(),
            !declared.axioms.is_empty(),
            imports,
        )
    }

    pub(super) fn same_names(&self, other: &Self) -> bool { self.names == other.names }
}

fn fnv64_parts(parts: &[&[u8]], seed: u64) -> u64 {
    let mut h = seed;
    for part in parts {
        for &b in *part {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100000001b3);
        }
    }
    h ^ (h >> 33)
}

fn bloom_hashes_parts(parts: &[&[u8]]) -> (u64, u64) {
    let h1 = fnv64_parts(parts, 0xcbf29ce484222325);
    let h2 = fnv64_parts(parts, 0x9e3779b97f4a7c15) | 1;
    (h1, h2)
}

fn bloom_set(words: &mut [u64], mask: u64, parts: &[&[u8]]) {
    let (h1, h2) = bloom_hashes_parts(parts);
    for k in 0..4u64 {
        let bit = (h1.wrapping_add(h2.wrapping_mul(k)) & mask) as usize;
        words[bit / 64] |= 1u64 << (bit % 64);
    }
}

pub(super) fn bloom_build<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<u64> {
    let mut unique = HashSet::default();
    for n in names { unique.insert(n); }
    if unique.is_empty() { return Vec::new() }
    let bits = (unique.len() * 24).clamp(256, 262_144).next_power_of_two();
    let mask = (bits - 1) as u64;
    let mut words = vec![0u64; bits / 64];
    for n in unique { bloom_set(&mut words, mask, &[n.as_bytes()]); }
    words
}

pub(super) fn bloom_build_pairs<'a>(pairs: impl IntoIterator<Item = (&'a str, &'a str)>) -> Vec<u64> {
    let items: Vec<(&'a str, &'a str)> = pairs.into_iter().collect();
    if items.is_empty() { return Vec::new() }
    let bits = (items.len() * 24).clamp(256, 262_144).next_power_of_two();
    let mask = (bits - 1) as u64;
    let mut words = vec![0u64; bits / 64];
    for (a, b) in items { bloom_set(&mut words, mask, &[a.as_bytes(), b"\0", b.as_bytes()]); }
    words
}

pub(super) fn bloom_might_contain_parts(words: &[u64], parts: &[&[u8]]) -> bool {
    if words.is_empty() { return false }
    let mask = ((words.len() * 64) - 1) as u64;
    let (h1, h2) = bloom_hashes_parts(parts);
    for k in 0..4u64 {
        let bit = (h1.wrapping_add(h2.wrapping_mul(k)) & mask) as usize;
        if words[bit / 64] & (1u64 << (bit % 64)) == 0 { return false }
    }
    true
}

pub(super) fn bloom_might_contain(words: &[u64], name: &str) -> bool {
    bloom_might_contain_parts(words, &[name.as_bytes()])
}

fn name_hash(name: &str) -> [u8; 16] {
    digest(name.as_bytes())[..16].try_into().unwrap()
}

impl Receipt {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        text: Hash,
        stamp: Hash,
        offer: Offer,
        mut declared: Declared,
        warnings: Vec<Warning>,
        tests_checked: bool,
        settled: Option<Box<SettledPin>>,
        own: OwnSurface,
        skip: Option<SkipInfo>,
    ) -> Self {
        declared.kernel_axioms = offer.axioms;
        let tests_checked = tests_checked || declared.tests == 0;
        let (own_outline, own_proofs) = (own.own_outline, own.own_proofs);
        let settled = settled.map(LazySettledPin::Parsed);
        Self { text, stamp, offer, declared, warnings, tests_checked, own_outline, own_proofs, settled, tail: Tail::Parsed(Box::new((own, skip))) }
    }

    pub fn matches(&self, stamp: Hash) -> bool { self.stamp == stamp }

    pub(super) fn own(&self) -> Option<&OwnSurface> { self.tail.get().map(|(own, _)| own) }

    /// Decide whether this unchanged module can remain closed given `delta`
    /// from its changed imports (Case B skip).
    pub(super) fn can_skip(&self, delta: &Delta, imports: &[(&str, Offer)]) -> bool {
        if delta.unknown { return false }
        if self.offer.assumes || imports.iter().any(|(_, o)| o.assumes) { return false }
        let Some((own, Some(skip))) = self.tail.get() else { return false };

        // 1. Any loaded symbol modified/removed, or its owning module entered/left the import graph.
        if !delta.new_dep_modules.is_empty() || !delta.removed_dep_modules.is_empty() {
            for mod_name in &skip.loaded_mods {
                if delta.new_dep_modules.contains(mod_name) || delta.removed_dep_modules.contains(mod_name) {
                    return false
                }
            }
        }
        for (mod_name, changed) in &delta.changed_or_removed {
            if skip.loaded_mods.binary_search(mod_name).is_ok()
                && changed.iter().any(|d| bloom_might_contain_parts(&skip.loaded_bloom, &[mod_name.as_bytes(), b"\0", d.as_bytes()]))
            {
                return false
            }
        }

        // 2. Queried names (`asked`), including `MEMBER` queries.
        if skip.asked_has_member && !delta.changed_classes.is_empty() { return false }

        let check_asked = |mod_name: &str, decl: &str| -> bool {
            if bloom_might_contain(&skip.asked_bloom, decl) { return true }
            if bloom_might_contain_parts(&skip.asked_bloom, &[mod_name.as_bytes(), b"::", decl.as_bytes()]) { return true }
            if skip.asked_has_member && let Some((_, member)) = decl.rsplit_once("::")
                && bloom_might_contain_parts(&skip.asked_bloom, &[MEMBER.as_bytes(), member.as_bytes()])
            {
                return true
            }
            false
        };

        let matches_selection = |decl: &str| -> bool {
            skip.selection_names.iter().any(|s| {
                decl == s || decl.strip_prefix(s.as_str()).is_some_and(|rest| rest.starts_with("::"))
            })
        };

        for (mod_name, decl) in &delta.added_public {
            if check_asked(mod_name, decl) { return false }
            if own.rows.iter().any(|(n, _, _)| n == decl) { return false }
            if matches_selection(decl) { return false }
            if bloom_might_contain(&skip.glob_bloom, decl) { return false }
        }

        for (mod_name, names) in &delta.changed_or_removed {
            for decl in names {
                if check_asked(mod_name, decl) { return false }
                if matches_selection(decl) { return false }
                if bloom_might_contain(&skip.glob_bloom, decl) { return false }
            }
        }

        // 3. Registry reads (classes and tables).
        if skip.reads_classes.iter().any(|c| delta.changed_classes.contains(c)) { return false }
        if skip.reads_tables.iter().any(|t| delta.changed_tables.contains(t)) { return false }

        // 4. `names.brings` and exact competing `(a, b)` relative age order.
        if skip.brings_dst.iter().any(|m| delta.new_dep_modules.contains(m) || delta.removed_dep_modules.contains(m)) {
            return false
        }
        if !delta.dep_size_delta.is_empty() && !skip.age_pairs.is_empty() {
            let new_lens: Vec<isize> = skip.age_mods.iter().map(|(m, old)| {
                *old as isize + delta.dep_size_delta.get(m).copied().unwrap_or(0)
            }).collect();
            for &(ia, ib) in &skip.age_pairs {
                let (ia, ib) = (ia as usize, ib as usize);
                let (ma, old_a) = &skip.age_mods[ia];
                let (mb, old_b) = &skip.age_mods[ib];
                let old_ord = (*old_a as isize, ma.as_str()) < (*old_b as isize, mb.as_str());
                let new_ord = (new_lens[ia], ma.as_str()) < (new_lens[ib], mb.as_str());
                if old_ord != new_ord { return false }
            }
        }

        true
    }

    /// Recompute this receipt's `stamp`, `offer`, and optionally updated transitive
    /// `dependencies` and `age_mods` counts after a Case-B skip.
    pub(super) fn update_for_skip(
        &mut self,
        name: &str,
        imports: &[(&str, Offer)],
        new_deps: Option<Vec<String>>,
        dep_size_delta: &BTreeMap<String, isize>,
    ) {
        let age_changed = !dep_size_delta.is_empty()
            && self.tail.get().is_some_and(|(_, skip)| {
                skip.as_ref().is_some_and(|s| s.age_mods.iter().any(|(m, _)| dep_size_delta.contains_key(m)))
            });
        if (new_deps.is_some() || age_changed) && let Some((own, skip)) = self.tail.get_mut() {
            if let Some(deps) = new_deps {
                own.dependencies = deps;
            }
            if age_changed && let Some(skip) = skip {
                for (m, len) in &mut skip.age_mods {
                    if let Some(&d) = dep_size_delta.get(m) {
                        *len = (*len as isize + d).max(0) as u16;
                    }
                }
            }
        }
        self.offer = Offer::of_parts(
            self.own_outline,
            self.own_proofs,
            self.offer.axioms,
            !self.declared.axioms.is_empty(),
            imports,
        );
        self.stamp = stamp(name, self.text, imports);
        self.settled = None;
    }
}

/// Read-only view of a cache directory's packed receipt store (`receipts.idx`
/// and lazy `pread`-backed `receipts.tail`), opened once per check per cache
/// directory so warm runs perform O(1) file opens and zero tail reads.
#[derive(Debug, Default)]
pub(super) struct ReceiptStore {
    idx: Arc<[u8]>,
    count: usize,
    tail: Option<Arc<TailFile>>,
}

impl ReceiptStore {
    /// Open the packed receipt store in `dir`. Missing or damaged files yield
    /// an empty store so affected modules are simply checked again.
    pub(super) fn open(dir: &Path) -> Self {
        let idx_path = dir.join(IDX_FILE);
        let tail_path = dir.join(TAIL_FILE);
        for _ in 0..2 {
            let Some((idx, idx_gen, count)) = read_valid_idx(&idx_path) else {
                return Self::default();
            };
            let Some(tail) = TailFile::open(&tail_path) else {
                return Self::default();
            };
            if tail.generation == idx_gen {
                return Self { idx, count, tail: Some(Arc::new(tail)) };
            }
        }
        Self::default()
    }

    fn find_record_range(&self, name: &str) -> Option<(usize, usize)> {
        let _ = self.tail.as_ref()?;
        if self.count == 0 { return None }
        let target = name_hash(name);
        let dir_bytes = &self.idx[IDX_HEADER..IDX_HEADER + self.count * IDX_DIR_ENTRY];
        let mut lo = 0usize;
        let mut hi = self.count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let entry = &dir_bytes[mid * IDX_DIR_ENTRY..(mid + 1) * IDX_DIR_ENTRY];
            match entry[..16].cmp(&target) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    let rec_off = u32::from_le_bytes(entry[16..20].try_into().ok()?) as usize;
                    let rec_len = u32::from_le_bytes(entry[20..24].try_into().ok()?) as usize;
                    let rec_end = rec_off.checked_add(rec_len)?;
                    let _ = self.idx.get(rec_off..rec_end)?;
                    return Some((rec_off, rec_end));
                }
            }
        }
        None
    }

    /// Zero-allocation receipt stamp/offer lookup for [`super::unchecked`].
    pub(super) fn get_header(&self, name: &str) -> Option<ReceiptHeader> {
        let (rec_off, rec_end) = self.find_record_range(name)?;
        decode_hot_header(&self.idx[rec_off..rec_end])
    }

    /// Look up one module's hot receipt header by binary search over the sorted
    /// index directory, keeping `SettledPin` unparsed until a segment open needs it.
    /// Never touches `receipts.tail`.
    pub(super) fn get(&self, name: &str) -> Option<Receipt> {
        let tail_file = self.tail.as_ref()?;
        let (rec_off, rec_end) = self.find_record_range(name)?;
        decode_hot_record(&self.idx, rec_off, rec_end, Arc::clone(tail_file))
    }

    /// Atomically merge and flush a batch of receipts into `dir` under an
    /// exclusive lock on `receipts.lock`. Appends only new/changed tails to
    /// `receipts.tail`, compacts when dead space grows large, and atomically
    /// replaces `receipts.idx`.
    pub(super) fn flush(dir: &Path, updates: &[(&str, &Receipt)]) -> Result<()> {
        if updates.is_empty() { return Ok(()) }
        fs::create_dir_all(dir)?;
        let lock_path = dir.join(LOCK_FILE);
        let lock = File::options().create(true).truncate(false).write(true).open(&lock_path)?;
        let _ = lock.lock();

        let idx_path = dir.join(IDX_FILE);
        let tail_path = dir.join(TAIL_FILE);
        let existing_idx = read_valid_idx(&idx_path);
        let existing_tail = TailFile::open(&tail_path);
        let existing_tail_len = fs::metadata(&tail_path).map(|m| m.len()).unwrap_or(0);

        // Load existing valid entries if index and tail generations agree.
        let mut entries: BTreeMap<[u8; 16], Vec<u8>> = BTreeMap::new();
        let (mut cur_gen, mut old_tail) = match (existing_idx, existing_tail) {
            (Some((idx_bytes, idx_gen, count)), Some(tf))
                if tf.generation == idx_gen && existing_tail_len >= TAIL_HEADER as u64 =>
            {
                let dir_bytes = &idx_bytes[IDX_HEADER..IDX_HEADER + count * IDX_DIR_ENTRY];
                for i in 0..count {
                    let e = &dir_bytes[i * IDX_DIR_ENTRY..(i + 1) * IDX_DIR_ENTRY];
                    let nh: [u8; 16] = e[..16].try_into().unwrap();
                    let off = u32::from_le_bytes(e[16..20].try_into().unwrap()) as usize;
                    let len = u32::from_le_bytes(e[20..24].try_into().unwrap()) as usize;
                    if let Some(rec) = idx_bytes.get(off..off.saturating_add(len))
                        && rec.len() >= TAIL_LOC_BYTES
                    {
                        entries.insert(nh, rec.to_vec());
                    }
                }
                (idx_gen, Some(tf))
            }
            (Some((_, idx_gen, _)), _) => (idx_gen.wrapping_add(1).max(1), None),
            _ => (1u64, None),
        };

        // Estimate whether compacting `receipts.tail` is worthwhile.
        let update_hashes: BTreeSet<[u8; 16]> = updates.iter().map(|(n, _)| name_hash(n)).collect();
        let kept_live: u64 = entries.iter()
            .filter(|(nh, _)| !update_hashes.contains(*nh))
            .filter_map(|(_, rec)| read_tail_loc(rec).map(|(_, len, _)| u64::from(len)))
            .sum();
        let should_compact = old_tail.is_none()
            || (existing_tail_len > COMPACT_MIN_BYTES && existing_tail_len > kept_live.saturating_mul(3));

        if should_compact {
            let new_gen = if old_tail.is_some() { cur_gen.wrapping_add(1).max(1) } else { cur_gen };
            let mut new_tail = Vec::with_capacity(TAIL_HEADER + (kept_live as usize).min(4 * 1024 * 1024));
            new_tail.extend_from_slice(TAIL_MAGIC);
            new_tail.extend_from_slice(&new_gen.to_le_bytes());
            let mut compacted: BTreeMap<[u8; 16], Vec<u8>> = BTreeMap::new();
            if let Some(tf) = old_tail.take() {
                for (nh, mut rec) in entries {
                    if update_hashes.contains(&nh) { continue }
                    let Some((off, len, sum)) = read_tail_loc(&rec) else { continue };
                    let Some(bytes) = tf.read_slice(off, len, sum) else { continue };
                    let new_off = new_tail.len() as u64;
                    new_tail.extend_from_slice(&bytes);
                    patch_tail_loc(&mut rec, new_off, len, sum);
                    compacted.insert(nh, rec);
                }
            }
            for &(name, receipt) in updates {
                let Some(tail_bytes) = encode_receipt_tail(receipt) else { continue };
                let Some(tail_len) = u32::try_from(tail_bytes.len()).ok().filter(|&l| l <= MAX_TAIL_LEN) else {
                    continue
                };
                let tail_off = new_tail.len() as u64;
                let tail_sum = store::checksum(&tail_bytes);
                new_tail.extend_from_slice(&tail_bytes);
                compacted.insert(name_hash(name), encode_hot_record(receipt, tail_off, tail_len, tail_sum));
            }
            publish(&tail_path, &new_tail)?;
            cur_gen = new_gen;
            entries = compacted;
        } else {
            let mut tail_file = File::options().write(true).open(&tail_path)?;
            let mut cur_off = tail_file.seek(SeekFrom::End(0))?;
            let mut append_buf = Vec::new();
            for &(name, receipt) in updates {
                let nh = name_hash(name);
                // Reuse existing tail slice in place when unchanged (e.g. Case-B skip with untouched tail).
                let loc = match &receipt.tail {
                    Tail::Disk { file, offset, len, checksum, .. }
                        if file.generation == cur_gen && offset.saturating_add(u64::from(*len)) <= cur_off =>
                    {
                        Some((*offset, *len, *checksum))
                    }
                    _ => encode_receipt_tail(receipt).and_then(|tail_bytes| {
                        let tail_len = u32::try_from(tail_bytes.len()).ok().filter(|&l| l <= MAX_TAIL_LEN)?;
                        let tail_off = cur_off;
                        let tail_sum = store::checksum(&tail_bytes);
                        append_buf.extend_from_slice(&tail_bytes);
                        cur_off += u64::from(tail_len);
                        Some((tail_off, tail_len, tail_sum))
                    }),
                };
                if let Some((tail_off, tail_len, tail_sum)) = loc {
                    entries.insert(nh, encode_hot_record(receipt, tail_off, tail_len, tail_sum));
                }
            }
            if !append_buf.is_empty() {
                tail_file.write_all(&append_buf)?;
            }
        }

        let idx_bytes = build_idx(cur_gen, &entries)?;
        publish(&idx_path, &idx_bytes)?;
        drop(lock);
        Ok(())
    }
}

fn read_valid_idx(path: &Path) -> Option<(Arc<[u8]>, u64, usize)> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.len() > MAX_IDX_BYTES { return None }
    let bytes = fs::read(path).ok()?;
    if bytes.len() < IDX_HEADER + 8 { return None }
    let (body, sum_bytes) = bytes.split_last_chunk::<8>()?;
    if store::checksum(body) != u64::from_le_bytes(*sum_bytes) { return None }
    if &body[..4] != IDX_MAGIC { return None }
    let generation = u64::from_le_bytes(body[4..12].try_into().ok()?);
    let count = u32::from_le_bytes(body[12..16].try_into().ok()?) as usize;
    let dir_end = IDX_HEADER.checked_add(count.checked_mul(IDX_DIR_ENTRY)?)?;
    if dir_end > body.len() { return None }
    Some((Arc::from(bytes), generation, count))
}

fn build_idx(generation: u64, entries: &BTreeMap<[u8; 16], Vec<u8>>) -> Result<Vec<u8>> {
    let count = u32::try_from(entries.len()).map_err(|_| io::Error::other("receipt index overflow"))?;
    let dir_end = IDX_HEADER + entries.len() * IDX_DIR_ENTRY;
    let body_len: usize = entries.values().map(Vec::len).sum();
    let total = dir_end + body_len + 8;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(IDX_MAGIC);
    out.extend_from_slice(&generation.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    let mut pos = dir_end;
    for (nh, rec) in entries {
        let off = u32::try_from(pos).map_err(|_| io::Error::other("receipt index too large"))?;
        let len = u32::try_from(rec.len()).map_err(|_| io::Error::other("receipt record too large"))?;
        out.extend_from_slice(nh);
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        pos += rec.len();
    }
    for rec in entries.values() {
        out.extend_from_slice(rec);
    }
    let sum = store::checksum(&out);
    out.extend_from_slice(&sum.to_le_bytes());
    Ok(out)
}

fn read_tail_loc(rec: &[u8]) -> Option<(u64, u32, u64)> {
    if rec.len() < TAIL_LOC_BYTES { return None }
    let tail = &rec[rec.len() - TAIL_LOC_BYTES..];
    let off = u64::from_le_bytes(tail[0..8].try_into().ok()?);
    let len = u32::from_le_bytes(tail[8..12].try_into().ok()?);
    let sum = u64::from_le_bytes(tail[12..20].try_into().ok()?);
    Some((off, len, sum))
}

fn patch_tail_loc(rec: &mut [u8], off: u64, len: u32, sum: u64) {
    let start = rec.len() - TAIL_LOC_BYTES;
    rec[start..start + 8].copy_from_slice(&off.to_le_bytes());
    rec[start + 8..start + 12].copy_from_slice(&len.to_le_bytes());
    rec[start + 12..start + 20].copy_from_slice(&sum.to_le_bytes());
}

fn encode_receipt_tail(receipt: &Receipt) -> Option<Vec<u8>> {
    match &receipt.tail {
        Tail::Parsed(boxed) => {
            let mut out = Vec::with_capacity(512);
            encode_tail_into(&mut out, &boxed.0, boxed.1.as_ref());
            Some(out)
        }
        Tail::Disk { file, offset, len, checksum, parsed } => {
            if let Some(bytes) = file.read_slice(*offset, *len, *checksum) {
                return Some(bytes.into_vec());
            }
            let boxed = parsed.get()?.as_deref()?;
            let mut out = Vec::with_capacity(512);
            encode_tail_into(&mut out, &boxed.0, boxed.1.as_ref());
            Some(out)
        }
    }
}

fn write_settled_pin(out: &mut Vec<u8>, pin: &SettledPin) {
    out.extend(pin.segment_key);
    out.extend(pin.header_hash);
    out.extend(pin.interface);
    out.extend(pin.exported_rows_hash);
    out.push(pin.import_phase);
    let pflags = u8::from(pin.has_test_reads)
        | (u8::from(pin.scope_is_none) << 1)
        | (u8::from(pin.trivial_vis) << 2);
    out.push(pflags);
    put_u32(out, pin.rows.len());
    for (name, tag) in &pin.rows {
        put_str(out, name);
        out.push(*tag);
    }
    put_u32(out, pin.widths.len());
    for &w in &pin.widths {
        out.extend(w.to_le_bytes());
    }
    put_u32(out, pin.private.len());
    for p in &pin.private {
        put_str(out, p);
    }
    let has_non_plain_filters = pin.filters.iter().any(|f| f.export || f.selection.is_some());
    out.push(u8::from(has_non_plain_filters));
    if has_non_plain_filters {
        put_u32(out, pin.filters.len());
        for f in &pin.filters {
            let fflags = u8::from(f.export) | (u8::from(f.selection.is_some()) << 1);
            out.push(fflags);
            if let Some(sel) = &f.selection {
                put_u32(out, sel.len());
                for s in sel {
                    put_str(out, s);
                }
            }
        }
    }
    put_u32(out, pin.runs.len());
    for (head, tactics) in &pin.runs {
        put_str(out, head);
        write_strings(out, tactics);
    }
}

fn read_settled_pin(data: &mut &[u8]) -> Option<Box<SettledPin>> {
    let segment_key = hash(data)?;
    let header_hash = hash(data)?;
    let interface = hash(data)?;
    let exported_rows_hash = hash(data)?;
    let import_phase = *data.split_off_first()?;
    let pflags = *data.split_off_first()?;
    let has_test_reads = (pflags & 1) != 0;
    let scope_is_none = (pflags & 2) != 0;
    let trivial_vis = (pflags & 4) != 0;
    let row_count = count_of(data, 5)?;
    let mut rows = Vec::with_capacity(row_count);
    for _ in 0..row_count {
        let name = string(data)?;
        let tag = *data.split_off_first()?;
        rows.push((name, tag));
    }
    let width_count = count_of(data, 2)?;
    let mut widths = Vec::with_capacity(width_count);
    for _ in 0..width_count {
        widths.push(u16_le(data)?);
    }
    let priv_count = count_of(data, 4)?;
    let mut private = BTreeSet::new();
    for _ in 0..priv_count {
        private.insert(string(data)?);
    }
    let has_filters = *data.split_off_first()? != 0;
    let filters = if has_filters {
        let fcount = count_of(data, 1)?;
        let mut out = Vec::with_capacity(fcount);
        for _ in 0..fcount {
            let fflags = *data.split_off_first()?;
            let export = (fflags & 1) != 0;
            let selection = if (fflags & 2) != 0 {
                let scount = count_of(data, 4)?;
                let mut sel = BTreeSet::new();
                for _ in 0..scount {
                    sel.insert(string(data)?);
                }
                Some(sel)
            } else {
                None
            };
            out.push(super::Filter { export, selection });
        }
        out
    } else {
        Vec::new()
    };
    let run_count = count_of(data, 8)?;
    let mut runs = Vec::with_capacity(run_count);
    for _ in 0..run_count {
        let head = string(data)?;
        let tactics = read_strings(data)?;
        runs.push((head, tactics));
    }
    Some(Box::new(SettledPin {
        segment_key,
        header_hash,
        interface,
        exported_rows_hash,
        import_phase,
        has_test_reads,
        scope_is_none,
        trivial_vis,
        rows,
        widths,
        private,
        filters,
        runs,
    }))
}

const MIN_SETTLED_PIN_BYTES: usize = 4 * 32 + 2 + 3 * 4 + 1 + 4;

fn encode_hot_record(receipt: &Receipt, tail_off: u64, tail_len: u32, tail_sum: u64) -> Vec<u8> {
    let settled_raw_or_pin = match &receipt.settled {
        None => None,
        Some(LazySettledPin::Parsed(pin)) => Some((None, Some(pin.as_ref()))),
        Some(raw @ LazySettledPin::Raw { buf, start, end }) => {
            if raw.decode().is_some() {
                buf.get(*start..*end).map(|slice| (Some(slice), None))
            } else {
                None
            }
        }
    };
    let mut out = Vec::with_capacity(512);
    out.extend(receipt.text);
    out.extend(receipt.stamp);
    out.extend(receipt.offer.names);
    out.extend(receipt.offer.proofs);
    out.extend(receipt.own_outline);
    out.extend(receipt.own_proofs);
    let flags = u8::from(receipt.offer.assumes)
        | (u8::from(receipt.tests_checked) << 1)
        | (u8::from(settled_raw_or_pin.is_some()) << 2);
    out.push(flags);
    write_warnings(&mut out, &receipt.warnings);
    out.extend((receipt.declared.count as u64).to_le_bytes());
    out.extend((receipt.declared.tests as u64).to_le_bytes());
    out.extend((receipt.declared.kernel_axioms as u64).to_le_bytes());
    write_strings(&mut out, &receipt.declared.axioms);
    put_u32(&mut out, receipt.declared.extern_fns.len());
    for ext in &receipt.declared.extern_fns {
        put_str(&mut out, &ext.name);
        put_str(&mut out, &ext.abi);
        put_str(&mut out, &ext.symbol);
    }
    if let Some((raw_opt, pin_opt)) = settled_raw_or_pin {
        if let Some(raw) = raw_opt {
            out.extend_from_slice(raw);
        } else if let Some(pin) = pin_opt {
            write_settled_pin(&mut out, pin);
        }
    }
    out.extend_from_slice(&tail_off.to_le_bytes());
    out.extend_from_slice(&tail_len.to_le_bytes());
    out.extend_from_slice(&tail_sum.to_le_bytes());
    out
}

fn skip_str(data: &mut &[u8]) -> Option<()> {
    let len = count32(data)?;
    std::str::from_utf8(data.split_off(..len)?).ok().map(|_| ())
}

fn decode_hot_header(rec: &[u8]) -> Option<ReceiptHeader> {
    if rec.len() < TAIL_LOC_BYTES { return None }
    let mut body = &rec[..rec.len() - TAIL_LOC_BYTES];
    let data = &mut body;
    let (text, stamp, names, proofs) = (hash(data)?, hash(data)?, hash(data)?, hash(data)?);
    let (_own_outline, _own_proofs) = (hash(data)?, hash(data)?);
    let flags = *data.split_off_first()?;
    let assumes = (flags & 1) != 0;
    let tests_checked = (flags & 2) != 0;
    let has_settled = (flags & 4) != 0;
    let warn_count = count_of(data, 25)?;
    if heather_elab_v2_arena::strict() && warn_count > 0 { return None }
    for _ in 0..warn_count {
        let wrong = usize::from(*data.split_off_first()?);
        if wrong >= heather_elab_v2_arena::Wrong::ALL.len() { return None }
        let _ = data.split_off(..24)?;
    }
    let _count = number(data)?;
    let _tests = number(data)?;
    let kernel_axioms = number(data)?;
    let axiom_count = count_of(data, 4)?;
    for _ in 0..axiom_count { skip_str(data)?; }
    let extern_count = count_of(data, 12)?;
    for _ in 0..extern_count {
        skip_str(data)?;
        skip_str(data)?;
        skip_str(data)?;
    }
    if has_settled {
        if data.len() < MIN_SETTLED_PIN_BYTES { return None }
    } else if !data.is_empty() {
        return None
    }
    Some(ReceiptHeader {
        text,
        stamp,
        offer: Offer { names, proofs, assumes, axioms: kernel_axioms },
        tests_checked,
    })
}

fn decode_hot_record(idx: &Arc<[u8]>, rec_start: usize, rec_end: usize, tail_file: Arc<TailFile>) -> Option<Receipt> {
    let rec = idx.get(rec_start..rec_end)?;
    if rec.len() < TAIL_LOC_BYTES { return None }
    let settled_end = rec_end - TAIL_LOC_BYTES;
    let (mut body, tail_bytes) = rec.split_at(rec.len() - TAIL_LOC_BYTES);
    let data = &mut body;
    let (text, stamp, names, proofs) = (hash(data)?, hash(data)?, hash(data)?, hash(data)?);
    let (own_outline, own_proofs) = (hash(data)?, hash(data)?);
    let flags = *data.split_off_first()?;
    let assumes = (flags & 1) != 0;
    let tests_checked = (flags & 2) != 0;
    let has_settled = (flags & 4) != 0;
    let warnings = read_warnings(data).ok()?;
    if heather_elab_v2_arena::strict() && !warnings.is_empty() { return None }
    let count = number(data)?;
    let tests = number(data)?;
    let kernel_axioms = number(data)?;
    let axiom_count = count_of(data, 4)?;
    let mut axioms = Vec::with_capacity(axiom_count);
    for _ in 0..axiom_count { axioms.push(string(data)?); }
    let extern_count = count_of(data, 12)?;
    let mut extern_fns = Vec::with_capacity(extern_count);
    for _ in 0..extern_count {
        let name = string(data)?;
        let abi = string(data)?;
        let symbol = string(data)?;
        extern_fns.push(super::ExternFnDecl { name, abi, symbol });
    }
    let settled = if has_settled {
        if data.len() < MIN_SETTLED_PIN_BYTES { return None }
        let settled_start = settled_end - data.len();
        Some(LazySettledPin::Raw {
            buf: Arc::clone(idx),
            start: settled_start,
            end: settled_end,
        })
    } else {
        if !data.is_empty() { return None }
        None
    };
    let tail_off = u64::from_le_bytes(tail_bytes[0..8].try_into().ok()?);
    let tail_len = u32::from_le_bytes(tail_bytes[8..12].try_into().ok()?);
    let tail_sum = u64::from_le_bytes(tail_bytes[12..20].try_into().ok()?);
    Some(Receipt {
        text,
        stamp,
        offer: Offer { names, proofs, assumes, axioms: kernel_axioms },
        declared: Declared { count, tests, axioms, extern_fns, kernel_axioms },
        warnings,
        tests_checked,
        own_outline,
        own_proofs,
        settled,
        tail: Tail::Disk {
            file: tail_file,
            offset: tail_off,
            len: tail_len,
            checksum: tail_sum,
            parsed: OnceLock::new(),
        },
    })
}

fn put_u32(out: &mut Vec<u8>, n: usize) { out.extend((n as u32).to_le_bytes()); }
fn put_str(out: &mut Vec<u8>, s: &str) { put_u32(out, s.len()); out.extend(s.as_bytes()); }
fn write_strings(out: &mut Vec<u8>, list: &[String]) {
    put_u32(out, list.len());
    for s in list { put_str(out, s); }
}

fn write_named_hashes(out: &mut Vec<u8>, list: &[(String, Hash)]) {
    put_u32(out, list.len());
    for (name, h) in list {
        put_str(out, name);
        out.extend(h);
    }
}

fn write_u64s(out: &mut Vec<u8>, list: &[u64]) {
    put_u32(out, list.len());
    for &w in list { out.extend(w.to_le_bytes()); }
}

fn write_own(out: &mut Vec<u8>, own: &OwnSurface) {
    out.extend(own.own_outline);
    out.extend(own.own_proofs);
    out.extend(own.filters_hash);
    out.push(own.has_facade.into());
    out.push(own.phase);
    write_strings(out, &own.dependencies);
    put_u32(out, own.rows.len());
    for (name, iface, priv_) in &own.rows {
        put_str(out, name);
        out.extend(iface);
        out.push((*priv_).into());
    }
    out.extend(own.helpers_hash);
    out.extend(own.designations_hash);
    out.extend(own.laws_hash);
    out.extend(own.runs_hash);
    write_named_hashes(out, &own.instance_classes);
    write_named_hashes(out, &own.tables);
}

fn write_skip(out: &mut Vec<u8>, skip: &SkipInfo) {
    write_strings(out, &skip.loaded_mods);
    write_u64s(out, &skip.loaded_bloom);
    write_u64s(out, &skip.asked_bloom);
    out.push(skip.asked_has_member.into());
    write_strings(out, &skip.reads_classes);
    write_strings(out, &skip.reads_tables);
    put_u32(out, skip.age_mods.len());
    for (m, len) in &skip.age_mods {
        put_str(out, m);
        out.extend(len.to_le_bytes());
    }
    put_u32(out, skip.age_pairs.len());
    for &(a, b) in &skip.age_pairs {
        out.extend(a.to_le_bytes());
        out.extend(b.to_le_bytes());
    }
    write_strings(out, &skip.brings_dst);
    write_strings(out, &skip.selection_names);
    write_u64s(out, &skip.glob_bloom);
}

fn hash(data: &mut &[u8]) -> Option<Hash> { data.split_off(..32)?.try_into().ok() }
fn number(data: &mut &[u8]) -> Option<usize> {
    usize::try_from(u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?)).ok()
}
fn count32(data: &mut &[u8]) -> Option<usize> {
    usize::try_from(u32::from_le_bytes(data.split_off(..4)?.try_into().ok()?)).ok()
}
fn count_of(data: &mut &[u8], min_elem_bytes: usize) -> Option<usize> {
    let n = count32(data)?;
    (n.checked_mul(min_elem_bytes)? <= data.len()).then_some(n)
}
fn u16_le(data: &mut &[u8]) -> Option<u16> {
    Some(u16::from_le_bytes(data.split_off(..2)?.try_into().ok()?))
}
fn string(data: &mut &[u8]) -> Option<String> {
    let len = count32(data)?;
    String::from_utf8(data.split_off(..len)?.to_vec()).ok()
}
fn read_strings(data: &mut &[u8]) -> Option<Vec<String>> {
    let n = count_of(data, 4)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n { out.push(string(data)?); }
    Some(out)
}
fn read_named_hashes(data: &mut &[u8]) -> Option<Vec<(String, Hash)>> {
    let n = count_of(data, 36)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n { out.push((string(data)?, hash(data)?)); }
    Some(out)
}
fn read_u64s(data: &mut &[u8]) -> Option<Vec<u64>> {
    let n = count_of(data, 8)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n { out.push(u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?)); }
    Some(out)
}
fn read_own(data: &mut &[u8]) -> Option<OwnSurface> {
    let own_outline = hash(data)?;
    let own_proofs = hash(data)?;
    let filters_hash = hash(data)?;
    let has_facade = *data.split_off_first()? != 0;
    let phase = *data.split_off_first()?;
    let dependencies = read_strings(data)?;
    let row_count = count_of(data, 37)?;
    let mut rows = Vec::with_capacity(row_count);
    for _ in 0..row_count {
        let name = string(data)?;
        let iface = hash(data)?;
        let priv_ = *data.split_off_first()? != 0;
        rows.push((name, iface, priv_));
    }
    let helpers_hash = hash(data)?;
    let designations_hash = hash(data)?;
    let laws_hash = hash(data)?;
    let runs_hash = hash(data)?;
    let instance_classes = read_named_hashes(data)?;
    let tables = read_named_hashes(data)?;
    Some(OwnSurface {
        own_outline, own_proofs, filters_hash, has_facade, phase, dependencies, rows,
        helpers_hash, designations_hash, laws_hash, runs_hash, instance_classes, tables,
    })
}
fn read_skip(data: &mut &[u8]) -> Option<SkipInfo> {
    let loaded_mods = read_strings(data)?;
    let loaded_bloom = read_u64s(data)?;
    let asked_bloom = read_u64s(data)?;
    let asked_has_member = *data.split_off_first()? != 0;
    let reads_classes = read_strings(data)?;
    let reads_tables = read_strings(data)?;
    let mod_count = count_of(data, 6)?;
    let mut age_mods = Vec::with_capacity(mod_count);
    for _ in 0..mod_count { age_mods.push((string(data)?, u16_le(data)?)); }
    let pair_count = count_of(data, 4)?;
    let mut age_pairs = Vec::with_capacity(pair_count);
    for _ in 0..pair_count {
        let a = u16_le(data)?;
        let b = u16_le(data)?;
        if a as usize >= mod_count || b as usize >= mod_count { return None }
        age_pairs.push((a, b));
    }
    let brings_dst = read_strings(data)?;
    let selection_names = read_strings(data)?;
    let glob_bloom = read_u64s(data)?;
    Some(SkipInfo {
        loaded_mods, loaded_bloom, asked_bloom, asked_has_member,
        reads_classes, reads_tables, age_mods, age_pairs, brings_dst, selection_names, glob_bloom,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_receipt(seed: u8, dep: &str) -> Receipt {
        let h = |x: u8| [x; 32];
        let own = OwnSurface {
            own_outline: h(seed),
            own_proofs: h(seed.wrapping_add(1)),
            filters_hash: [0; 32],
            has_facade: false,
            phase: 1,
            dependencies: vec![dep.to_owned()],
            rows: vec![(format!("f_{seed}"), h(seed.wrapping_add(2)), false)],
            helpers_hash: [0; 32],
            designations_hash: [0; 32],
            laws_hash: [0; 32],
            runs_hash: [0; 32],
            instance_classes: vec![],
            tables: vec![],
        };
        let offer = Offer { names: h(seed.wrapping_add(3)), proofs: h(seed.wrapping_add(4)), assumes: false, axioms: 0 };
        let declared = Declared { count: usize::from(seed), tests: 0, axioms: vec![], extern_fns: vec![], kernel_axioms: 0 };
        let settled = (seed == 1).then(|| Box::new(SettledPin {
            segment_key: h(9),
            header_hash: h(10),
            interface: h(11),
            exported_rows_hash: h(12),
            import_phase: 1,
            has_test_reads: false,
            scope_is_none: true,
            trivial_vis: true,
            rows: vec![(format!("f_{seed}"), 1)],
            widths: vec![1],
            private: BTreeSet::new(),
            filters: vec![],
            runs: vec![],
        }));
        Receipt::new(h(seed.wrapping_add(5)), h(seed.wrapping_add(6)), offer, declared, vec![], true, settled, own, None)
    }

    #[test]
    fn packed_receipt_store_merges_lazy_reads_and_recovers_from_corruption() {
        let dir = std::env::temp_dir().join(format!("k1-receipt-store-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let r1 = sample_receipt(1, "base");
        let r2 = sample_receipt(2, "core");
        ReceiptStore::flush(&dir, &[("a::one", &r1)]).unwrap();
        ReceiptStore::flush(&dir, &[("b::two", &r2)]).unwrap();

        let store = ReceiptStore::open(&dir);
        let hdr1 = store.get_header("a::one").unwrap();
        let hdr2 = store.get_header("b::two").unwrap();
        assert!(store.get_header("missing").is_none());
        assert_eq!(hdr1.text, r1.text);
        assert!(hdr1.matches(r1.stamp));
        assert_eq!(hdr1.offer, r1.offer);
        assert_eq!(hdr2.offer, r2.offer);

        let got1 = store.get("a::one").unwrap();
        let got2 = store.get("b::two").unwrap();
        assert!(store.get("missing").is_none());
        assert_eq!(got1.text, r1.text);
        assert_eq!(got1.settled.as_ref().unwrap().decode().unwrap().segment_key, [9; 32]);
        assert!(got2.settled.is_none());
        assert_eq!(got2.declared.count, 2);
        // Tail is lazily loaded via pread only when `own()` is requested.
        assert_eq!(got1.own().unwrap().dependencies, vec!["base"]);
        assert_eq!(got2.own().unwrap().dependencies, vec!["core"]);

        // Re-flushing a Disk-backed receipt preserves its tail and raw SettledPin cleanly.
        ReceiptStore::flush(&dir, &[("a::one", &got1)]).unwrap();
        let reopened = ReceiptStore::open(&dir);
        let reopened_one = reopened.get("a::one").unwrap();
        assert_eq!(reopened_one.own().unwrap().rows[0].0, "f_1");
        assert_eq!(reopened_one.settled.as_ref().unwrap().decode().unwrap().segment_key, [9; 32]);

        // Corrupting `LazySettledPin::Raw` bytes degrades gracefully to `decode() == None`
        // (and drops bit 2 cleanly if re-encoded) without failing receipt lookups.
        let bad_raw = LazySettledPin::Raw {
            buf: Arc::from(vec![0xffu8; MIN_SETTLED_PIN_BYTES]),
            start: 0,
            end: MIN_SETTLED_PIN_BYTES,
        };
        assert!(bad_raw.decode().is_none());

        // Corrupting `receipts.tail` leaves hot headers readable, while lazy `own()` returns `None`.
        let tail_path = dir.join(TAIL_FILE);
        let mut raw_tail = fs::read(&tail_path).unwrap();
        *raw_tail.last_mut().unwrap() ^= 0xff;
        fs::write(&tail_path, &raw_tail).unwrap();
        let store_bad_tail = ReceiptStore::open(&dir);
        assert!(store_bad_tail.get("b::two").unwrap().own().is_none());

        // Corrupting `receipts.idx` yields an empty store safely.
        fs::write(dir.join(IDX_FILE), b"corrupt").unwrap();
        assert!(ReceiptStore::open(&dir).get("a::one").is_none());

        let _ = fs::remove_dir_all(&dir);
    }
}

