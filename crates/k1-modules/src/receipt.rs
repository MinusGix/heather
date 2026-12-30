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
use std::{collections::{BTreeMap, BTreeSet}, fs, io::Result, path::{Path, PathBuf}};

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

type TailData = (OwnSurface, Option<SkipInfo>);

#[derive(Debug)]
enum Tail {
    /// Unparsed serialized `(OwnSurface, Option<SkipInfo>)` bytes from disk,
    /// decoded lazily on first Case-A miss.
    Raw {
        bytes: Box<[u8]>,
        parsed: std::sync::OnceLock<Option<Box<TailData>>>,
    },
    Parsed(Box<TailData>),
}

impl Tail {
    fn get(&self) -> Option<&(OwnSurface, Option<SkipInfo>)> {
        match self {
            Tail::Parsed(boxed) => Some(boxed),
            Tail::Raw { bytes, parsed } => parsed.get_or_init(|| {
                let mut data = &bytes[..];
                let own = read_own(&mut data)?;
                let has_skip = *data.split_off_first()? != 0;
                let skip = if has_skip { Some(read_skip(&mut data)?) } else { None };
                data.is_empty().then(|| Box::new((own, skip)))
            }).as_deref(),
        }
    }

    fn get_mut(&mut self) -> Option<&mut (OwnSurface, Option<SkipInfo>)> {
        if let Tail::Raw { .. } = self {
            let parsed = self.get()?.clone();
            *self = Tail::Parsed(Box::new(parsed));
        }
        match self {
            Tail::Parsed(boxed) => Some(boxed),
            Tail::Raw { .. } => unreachable!(),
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
        Self::of_parts(
            segment.own.own_outline,
            segment.own.own_proofs,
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

fn path(dir: &Path, name: &str) -> PathBuf {
    let hex: String = digest(name.as_bytes())[..16].iter().map(|b| format!("{b:02x}")).collect();
    dir.join(format!("{hex}.k1t"))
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
        own: OwnSurface,
        skip: Option<SkipInfo>,
    ) -> Self {
        declared.kernel_axioms = offer.axioms;
        let tests_checked = tests_checked || declared.tests == 0;
        let (own_outline, own_proofs) = (own.own_outline, own.own_proofs);
        Self { text, stamp, offer, declared, warnings, tests_checked, own_outline, own_proofs, tail: Tail::Parsed(Box::new((own, skip))) }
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
    }

    /// Missing and damaged receipts are the same: the module is looked at again.
    pub fn read(dir: &Path, name: &str) -> Option<Self> {
        let bytes = fs::read(path(dir, name)).ok()?;
        let (mut data, sum) = bytes.split_last_chunk::<32>()?;
        if digest(data) != *sum { return None }
        let data = &mut data;
        if data.split_off(..4)? != b"K1R2" { return None }
        let (text, stamp, names, proofs) = (hash(data)?, hash(data)?, hash(data)?, hash(data)?);
        let (own_outline, own_proofs) = (hash(data)?, hash(data)?);
        let assumes = *data.split_off_first()? != 0;
        let tests_checked = *data.split_off_first()? != 0;
        let warnings = read_warnings(data).ok()?;
        if heather_elab_v2_arena::strict() && !warnings.is_empty() { return None }
        let count = number(data)?;
        let tests = number(data)?;
        let kernel_axioms = number(data)?;
        let axiom_count = count32(data)?;
        let mut axioms = Vec::with_capacity(axiom_count);
        for _ in 0..axiom_count { axioms.push(string(data)?); }
        let extern_count = count32(data)?;
        let mut extern_fns = Vec::with_capacity(extern_count);
        for _ in 0..extern_count {
            let name = string(data)?;
            let abi = string(data)?;
            let symbol = string(data)?;
            extern_fns.push(super::ExternFnDecl { name, abi, symbol });
        }
        let raw_tail: Box<[u8]> = (*data).into();
        Some(Self {
            text, stamp,
            offer: Offer { names, proofs, assumes, axioms: kernel_axioms },
            declared: Declared { count, tests, axioms, extern_fns, kernel_axioms },
            warnings,
            tests_checked,
            own_outline,
            own_proofs,
            tail: Tail::Raw { bytes: raw_tail, parsed: std::sync::OnceLock::new() },
        })
    }

    pub fn write(&self, dir: &Path, name: &str) -> Result<()> {
        let tail_hint = match &self.tail {
            Tail::Raw { bytes, .. } => bytes.len(),
            Tail::Parsed(_) => 512,
        };
        let mut bytes = Vec::with_capacity(256 + tail_hint);
        bytes.extend(b"K1R2");
        bytes.extend(self.text);
        bytes.extend(self.stamp);
        bytes.extend(self.offer.names);
        bytes.extend(self.offer.proofs);
        bytes.extend(self.own_outline);
        bytes.extend(self.own_proofs);
        bytes.push(self.offer.assumes.into());
        bytes.push(self.tests_checked.into());
        write_warnings(&mut bytes, &self.warnings);
        bytes.extend((self.declared.count as u64).to_le_bytes());
        bytes.extend((self.declared.tests as u64).to_le_bytes());
        bytes.extend((self.declared.kernel_axioms as u64).to_le_bytes());
        write_strings(&mut bytes, &self.declared.axioms);
        put_u32(&mut bytes, self.declared.extern_fns.len());
        for ext in &self.declared.extern_fns {
            put_str(&mut bytes, &ext.name);
            put_str(&mut bytes, &ext.abi);
            put_str(&mut bytes, &ext.symbol);
        }
        match &self.tail {
            Tail::Raw { bytes: raw, .. } => bytes.extend_from_slice(raw),
            Tail::Parsed(boxed) => {
                let (own, skip) = &**boxed;
                write_own(&mut bytes, own);
                match skip {
                    None => bytes.push(0),
                    Some(skip) => {
                        bytes.push(1);
                        write_skip(&mut bytes, skip);
                    }
                }
            }
        }
        bytes.extend(digest(&bytes));
        publish(&path(dir, name), &bytes).map(drop)
    }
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
fn u16_le(data: &mut &[u8]) -> Option<u16> {
    Some(u16::from_le_bytes(data.split_off(..2)?.try_into().ok()?))
}
fn string(data: &mut &[u8]) -> Option<String> {
    let len = count32(data)?;
    String::from_utf8(data.split_off(..len)?.to_vec()).ok()
}
fn read_strings(data: &mut &[u8]) -> Option<Vec<String>> {
    let n = count32(data)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n { out.push(string(data)?); }
    Some(out)
}
fn read_named_hashes(data: &mut &[u8]) -> Option<Vec<(String, Hash)>> {
    let n = count32(data)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n { out.push((string(data)?, hash(data)?)); }
    Some(out)
}
fn read_u64s(data: &mut &[u8]) -> Option<Vec<u64>> {
    let n = count32(data)?;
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
    let row_count = count32(data)?;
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
    let mod_count = count32(data)?;
    let mut age_mods = Vec::with_capacity(mod_count);
    for _ in 0..mod_count { age_mods.push((string(data)?, u16_le(data)?)); }
    let pair_count = count32(data)?;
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

