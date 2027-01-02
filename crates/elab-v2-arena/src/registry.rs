//! Scoped, immutable, content-hashed registry snapshots for `instance`,
//! `designation`, and `register` metadata exported alongside K1DB segments.
//!
//! See `docs/kernel/k1-registry-snapshot-design.md`.

use super::sha::{Sha256, digest};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Result;

type Hash = [u8; 32];

fn invalid(message: &'static str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, message)
}

fn field(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u64).to_le_bytes());
    out.extend(bytes);
}

const MAGIC: &[u8; 8] = b"K1REG001";
const CHECKSUM_LEN: usize = 32;
// Smallest encoded sizes for each row kind, used to bound allocation on decode.
const MIN_INSTANCE_BYTES: usize = 4 + 4 + 4 + 4 + 1;
const MIN_DESIGNATION_BYTES: usize = 4 + 4 + 4;
const MIN_ENTRY_BYTES: usize = 4 + 4 + 4 + 4 + 32;

/// Typeclass / dictionary instance exported by a module.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstanceRow {
    pub class_sym: String,
    pub heads: Vec<String>,
    pub decl_id: u32,
    pub priority: i32,
    pub specificity: u8,
}

/// Operator designation linked to a class method.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DesignationRow {
    pub op: String,
    pub class_sym: String,
    pub method_sym: String,
}

/// The tactics that take rules by `register tactic name;`.
pub const LAWS: &[&str] = &["rw", "positivity"];

/// Declarative tactic/deriver/reflection metadata row.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegistryRow {
    pub table: String,
    pub head: String,
    pub decl_id: u32,
    pub priority: i32,
    pub payload_hash: Hash,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum TacticEntry { BoolTaut, Program, Lemma }

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct GrindRule<'a> {
    pub group: &'a str,
    pub trigger: &'a str,
    pub lemma: &'a str,
}

// A NUL cannot occur in a source identifier. Keep the v1 row layout so
// relocation, hashing and unknown extension tables share one codec.
impl RegistryRow {
    pub fn tactic(&self) -> Option<(TacticEntry, &str)> {
        if self.table != "tactic" { return None }
        let (tag, name) = self.head.split_once('\0')?;
        Some((match tag {
            "bool" => TacticEntry::BoolTaut,
            "program" => TacticEntry::Program,
            "lemma" => TacticEntry::Lemma,
            _ => return None,
        }, name))
    }

    /// A rule of a tactic: a theorem, or a class and the name of one of its laws.
    pub fn law(&self) -> Option<(&str, Option<&str>)> {
        if !LAWS.contains(&&*self.table) { return None }
        Some(self.head.split_once('\0').map_or((&*self.head, None), |(class, law)| (class, Some(law))))
    }

    /// A theorem for `omega`: the names in the term it is about, and its own.
    pub fn fact(&self) -> Option<(impl Iterator<Item = &str>, &str)> {
        if self.table != "omega" { return None }
        let (names, lemma) = self.head.split_once('\0')?;
        Some((names.split(' '), lemma))
    }

    pub fn grind_rule(&self) -> Option<GrindRule<'_>> {
        if !matches!(self.table.as_str(), "GrindRule" | "grind") { return None }
        let (group, rest) = self.head.split_once('\0')?;
        let (trigger, lemma) = rest.split_once('\0')?;
        Some(GrindRule { group, trigger, lemma })
    }

    /// An `extern C fn` declaration: its qualified Heather name and C link symbol.
    pub fn extern_c(&self) -> Option<(&str, &str)> {
        if self.table != "extern_c" { return None }
        self.head.split_once('\0')
    }
}

/// Immutable registry metadata emitted by a single compiled module.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegistryDelta {
    pub instances: Vec<InstanceRow>,
    pub designations: Vec<DesignationRow>,
    pub entries: Vec<RegistryRow>,
}

impl RegistryDelta {
    pub fn is_empty(&self) -> bool {
        self.instances.is_empty() && self.designations.is_empty() && self.entries.is_empty()
    }

    /// Per-class content hash over `instances`, independent of input order and duplicates.
    pub fn class_hashes(&self) -> BTreeMap<String, Hash> {
        let mut grouped: BTreeMap<&str, Vec<&InstanceRow>> = BTreeMap::new();
        for row in &self.instances {
            grouped.entry(row.class_sym.as_str()).or_default().push(row);
        }
        grouped
            .into_iter()
            .map(|(class_sym, mut rows)| {
                rows.sort();
                rows.dedup();
                (class_sym.to_owned(), hash_class_rows(class_sym, &rows))
            })
            .collect()
    }

    /// Per-table content hash over `entries`, independent of input order and duplicates.
    pub fn table_hashes(&self) -> BTreeMap<String, Hash> {
        let mut grouped: BTreeMap<&str, Vec<&RegistryRow>> = BTreeMap::new();
        for row in &self.entries {
            grouped.entry(row.table.as_str()).or_default().push(row);
        }
        grouped
            .into_iter()
            .map(|(table, mut rows)| {
                rows.sort();
                rows.dedup();
                (table.to_owned(), hash_table_rows(table, &rows))
            })
            .collect()
    }

    /// Lossless compact binary encoding with a trailing SHA-256 checksum.
    pub fn encode(&self) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);

        put_count(&mut out, self.instances.len())?;
        for row in &self.instances {
            put_str(&mut out, &row.class_sym)?;
            put_count(&mut out, row.heads.len())?;
            for head in &row.heads {
                put_str(&mut out, head)?;
            }
            out.extend_from_slice(&row.decl_id.to_le_bytes());
            out.extend_from_slice(&row.priority.to_le_bytes());
            out.push(row.specificity);
        }

        put_count(&mut out, self.designations.len())?;
        for row in &self.designations {
            put_str(&mut out, &row.op)?;
            put_str(&mut out, &row.class_sym)?;
            put_str(&mut out, &row.method_sym)?;
        }

        put_count(&mut out, self.entries.len())?;
        for row in &self.entries {
            put_str(&mut out, &row.table)?;
            put_str(&mut out, &row.head)?;
            out.extend_from_slice(&row.decl_id.to_le_bytes());
            out.extend_from_slice(&row.priority.to_le_bytes());
            out.extend_from_slice(&row.payload_hash);
        }

        let checksum = digest(&out);
        out.extend_from_slice(&checksum);
        Ok(out)
    }

    /// Decode bytes produced by [`Self::encode`], rejecting truncated, corrupt,
    /// invalid UTF-8, or trailing-byte inputs without panicking.
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        if bytes.len() < MAGIC.len() + CHECKSUM_LEN {
            return Err(invalid("registry segment too short"));
        }
        let (payload, checksum) = bytes.split_at(bytes.len() - CHECKSUM_LEN);
        if digest(payload) != checksum {
            return Err(invalid("registry checksum mismatch"));
        }

        let mut input = payload;
        if take(&mut input, MAGIC.len())? != MAGIC {
            return Err(invalid("registry magic mismatch"));
        }

        let instance_count = take_count(&mut input, MIN_INSTANCE_BYTES)?;
        let mut instances = Vec::with_capacity(instance_count);
        for _ in 0..instance_count {
            let class_sym = take_str(&mut input)?;
            let head_count = take_count(&mut input, 4)?;
            let mut heads = Vec::with_capacity(head_count);
            for _ in 0..head_count {
                heads.push(take_str(&mut input)?);
            }
            let decl_id = take_u32(&mut input)?;
            let priority = take_i32(&mut input)?;
            let specificity = take_u8(&mut input)?;
            instances.push(InstanceRow {
                class_sym,
                heads,
                decl_id,
                priority,
                specificity,
            });
        }

        let designation_count = take_count(&mut input, MIN_DESIGNATION_BYTES)?;
        let mut designations = Vec::with_capacity(designation_count);
        for _ in 0..designation_count {
            let op = take_str(&mut input)?;
            let class_sym = take_str(&mut input)?;
            let method_sym = take_str(&mut input)?;
            designations.push(DesignationRow {
                op,
                class_sym,
                method_sym,
            });
        }

        let entry_count = take_count(&mut input, MIN_ENTRY_BYTES)?;
        let mut entries = Vec::with_capacity(entry_count);
        for _ in 0..entry_count {
            let table = take_str(&mut input)?;
            let head = take_str(&mut input)?;
            let decl_id = take_u32(&mut input)?;
            let priority = take_i32(&mut input)?;
            let payload_hash = take_hash(&mut input)?;
            entries.push(RegistryRow {
                table,
                head,
                decl_id,
                priority,
                payload_hash,
            });
        }

        if !input.is_empty() {
            return Err(invalid("trailing registry bytes"));
        }

        Ok(Self {
            instances,
            designations,
            entries,
        })
    }
}

/// Immutable merged view over a set of module [`RegistryDelta`]s.
///
/// Merging is independent of input order and duplicate deltas: rows are
/// deduplicated and sorted canonically with higher `priority` and higher
/// `specificity` first.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegistryView {
    instances: BTreeMap<String, Vec<InstanceRow>>,
    designations: BTreeMap<String, Vec<DesignationRow>>,
    entries: BTreeMap<String, Vec<RegistryRow>>,
}

impl RegistryView {
    pub fn merge(deltas: &[&RegistryDelta]) -> Self {
        Self::merge_relocated::<std::convert::Infallible>(deltas, |_, id| Ok(id)).unwrap()
    }

    /// Merge `deltas` while relocating each `decl_id` in place via `relocate(delta_idx, old_id)`,
    /// avoiding cloning every input `RegistryDelta` before merging.
    pub fn merge_relocated<E>(
        deltas: &[&RegistryDelta],
        mut relocate: impl FnMut(usize, u32) -> std::result::Result<u32, E>,
    ) -> std::result::Result<Self, E> {
        let mut instances: BTreeMap<String, Vec<InstanceRow>> = BTreeMap::new();
        let mut designations: BTreeMap<String, Vec<DesignationRow>> = BTreeMap::new();
        let mut entries: BTreeMap<String, Vec<RegistryRow>> = BTreeMap::new();

        for (delta_idx, delta) in deltas.iter().enumerate() {
            for row in &delta.instances {
                let mut cloned = row.clone();
                cloned.decl_id = relocate(delta_idx, cloned.decl_id)?;
                if let Some(bucket) = instances.get_mut(&cloned.class_sym) {
                    bucket.push(cloned);
                } else {
                    instances.insert(cloned.class_sym.clone(), vec![cloned]);
                }
            }
            for row in &delta.designations {
                if let Some(bucket) = designations.get_mut(&row.op) {
                    bucket.push(row.clone());
                } else {
                    designations.insert(row.op.clone(), vec![row.clone()]);
                }
            }
            for row in &delta.entries {
                let mut cloned = row.clone();
                cloned.decl_id = relocate(delta_idx, cloned.decl_id)?;
                if let Some(bucket) = entries.get_mut(&cloned.table) {
                    bucket.push(cloned);
                } else {
                    entries.insert(cloned.table.clone(), vec![cloned]);
                }
            }
        }

        for rows in instances.values_mut() {
            if rows.len() > 1 {
                rows.sort_by(|a, b| {
                    (Reverse(a.priority), Reverse(a.specificity), &a.heads, a.decl_id)
                        .cmp(&(Reverse(b.priority), Reverse(b.specificity), &b.heads, b.decl_id))
                });
                rows.dedup();
            }
        }

        for rows in designations.values_mut() {
            if rows.len() > 1 {
                rows.sort();
                rows.dedup();
            }
        }

        for rows in entries.values_mut() {
            if rows.len() > 1 {
                rows.sort_by(|a, b| {
                    (Reverse(a.priority), &a.head, a.decl_id, a.payload_hash)
                        .cmp(&(Reverse(b.priority), &b.head, b.decl_id, b.payload_hash))
                });
                rows.dedup();
            }
        }

        Ok(Self {
            instances,
            designations,
            entries,
        })
    }

    pub fn instances(&self, class_sym: &str) -> &[InstanceRow] {
        self.instances.get(class_sym).map_or(&[], Vec::as_slice)
    }

    pub fn all_instances(&self) -> &BTreeMap<String, Vec<InstanceRow>> {
        &self.instances
    }

    pub fn designations(&self, op: &str) -> &[DesignationRow] {
        self.designations.get(op).map_or(&[], Vec::as_slice)
    }

    pub fn all_designations(&self) -> &BTreeMap<String, Vec<DesignationRow>> {
        &self.designations
    }

    pub fn table(&self, table: &str) -> &[RegistryRow] {
        self.entries.get(table).map_or(&[], Vec::as_slice)
    }

    pub fn all_tables(&self) -> &BTreeMap<String, Vec<RegistryRow>> {
        &self.entries
    }

    pub fn lookup_table(&self, table: &str, head: &str) -> Vec<&RegistryRow> {
        self.table(table).iter().filter(|row| row.head == head
            || row.grind_rule().is_some_and(|r| r.lemma == head)
            || row.tactic().is_some_and(|(_, target)| target == head)).collect()
    }

    pub fn class_hashes(&self) -> BTreeMap<String, Hash> {
        self.instances
            .iter()
            .map(|(class_sym, rows)| {
                let mut sorted: Vec<&InstanceRow> = rows.iter().collect();
                sorted.sort();
                (class_sym.clone(), hash_class_rows(class_sym, &sorted))
            })
            .collect()
    }

    pub fn table_hashes(&self) -> BTreeMap<String, Hash> {
        self.entries
            .iter()
            .map(|(table, rows)| {
                let mut sorted: Vec<&RegistryRow> = rows.iter().collect();
                sorted.sort();
                (table.clone(), hash_table_rows(table, &sorted))
            })
            .collect()
    }
}

/// Set of registry keys actually consulted while elaborating a declaration,
/// used for per-class / per-table early-cutoff cache validation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegistryReads {
    pub classes: BTreeSet<String>,
    pub tables: BTreeSet<String>,
}

impl RegistryReads {
    pub fn record_class(&mut self, class_sym: impl Into<String>) {
        self.classes.insert(class_sym.into());
    }

    pub fn record_table(&mut self, table: impl Into<String>) {
        self.tables.insert(table.into());
    }

    pub fn is_empty(&self) -> bool {
        self.classes.is_empty() && self.tables.is_empty()
    }

    /// Returns `true` iff every recorded class and table has the exact same
    /// hash (or absence) between the old and new registry snapshots.
    pub fn matches_hashes(
        &self,
        old_classes: &BTreeMap<String, Hash>,
        new_classes: &BTreeMap<String, Hash>,
        old_tables: &BTreeMap<String, Hash>,
        new_tables: &BTreeMap<String, Hash>,
    ) -> bool {
        self.classes
            .iter()
            .all(|class_sym| old_classes.get(class_sym) == new_classes.get(class_sym))
            && self
                .tables
                .iter()
                .all(|table| old_tables.get(table) == new_tables.get(table))
    }
}

fn hash_class_rows(class_sym: &str, rows: &[&InstanceRow]) -> Hash {
    let mut bytes = b"K1REG/class/v1".to_vec();
    field(&mut bytes, class_sym.as_bytes());
    bytes.extend_from_slice(&(rows.len() as u64).to_le_bytes());
    for row in rows {
        bytes.extend_from_slice(&(row.heads.len() as u64).to_le_bytes());
        for head in &row.heads {
            field(&mut bytes, head.as_bytes());
        }
        bytes.extend_from_slice(&row.decl_id.to_le_bytes());
        bytes.extend_from_slice(&row.priority.to_le_bytes());
        bytes.push(row.specificity);
    }
    let mut h = Sha256::new();
    h.update(&bytes);
    h.finish()
}

fn hash_table_rows(table: &str, rows: &[&RegistryRow]) -> Hash {
    let mut bytes = b"K1REG/table/v1".to_vec();
    field(&mut bytes, table.as_bytes());
    bytes.extend_from_slice(&(rows.len() as u64).to_le_bytes());
    for row in rows {
        field(&mut bytes, row.head.as_bytes());
        bytes.extend_from_slice(&row.decl_id.to_le_bytes());
        bytes.extend_from_slice(&row.priority.to_le_bytes());
        bytes.extend_from_slice(&row.payload_hash);
    }
    let mut h = Sha256::new();
    h.update(&bytes);
    h.finish()
}

fn put_count(out: &mut Vec<u8>, n: usize) -> Result<()> {
    let n = u32::try_from(n).map_err(|_| invalid("registry count overflow"))?;
    out.extend_from_slice(&n.to_le_bytes());
    Ok(())
}

fn put_str(out: &mut Vec<u8>, s: &str) -> Result<()> {
    put_count(out, s.len())?;
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    input.split_off(..n).ok_or_else(|| invalid("truncated registry input"))
}

fn take_u8(input: &mut &[u8]) -> Result<u8> {
    Ok(take(input, 1)?[0])
}

fn take_u32(input: &mut &[u8]) -> Result<u32> {
    let bytes: [u8; 4] = take(input, 4)?.try_into().unwrap();
    Ok(u32::from_le_bytes(bytes))
}

fn take_i32(input: &mut &[u8]) -> Result<i32> {
    let bytes: [u8; 4] = take(input, 4)?.try_into().unwrap();
    Ok(i32::from_le_bytes(bytes))
}

fn take_hash(input: &mut &[u8]) -> Result<Hash> {
    Ok(take(input, 32)?.try_into().unwrap())
}

fn take_count(input: &mut &[u8], min_item_bytes: usize) -> Result<usize> {
    let n = take_u32(input)? as usize;
    let max_possible = input.len() / min_item_bytes;
    if n > max_possible {
        return Err(invalid("registry count exceeds remaining bytes"));
    }
    Ok(n)
}

fn take_str(input: &mut &[u8]) -> Result<String> {
    let len = take_u32(input)? as usize;
    let bytes = take(input, len)?;
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|_| invalid("invalid utf-8 in registry string"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inst(class_sym: &str, heads: &[&str], decl_id: u32, priority: i32, specificity: u8) -> InstanceRow {
        InstanceRow {
            class_sym: class_sym.to_owned(),
            heads: heads.iter().map(|s| (*s).to_owned()).collect(),
            decl_id,
            priority,
            specificity,
        }
    }

    fn desig(op: &str, class_sym: &str, method_sym: &str) -> DesignationRow {
        DesignationRow {
            op: op.to_owned(),
            class_sym: class_sym.to_owned(),
            method_sym: method_sym.to_owned(),
        }
    }

    fn entry(table: &str, head: &str, decl_id: u32, priority: i32, tag: u8) -> RegistryRow {
        RegistryRow {
            table: table.to_owned(),
            head: head.to_owned(),
            decl_id,
            priority,
            payload_hash: [tag; 32],
        }
    }

    fn re_sign(payload: &[u8]) -> Vec<u8> {
        let mut out = payload.to_vec();
        out.extend_from_slice(&digest(payload));
        out
    }

    #[test]
    fn round_trip_encode_decode_empty_and_populated() {
        let empty = RegistryDelta::default();
        assert!(empty.is_empty());
        let bytes = empty.encode().unwrap();
        assert_eq!(RegistryDelta::decode(&bytes).unwrap(), empty);

        let delta = RegistryDelta {
            instances: vec![
                inst("Eq", &["Nat"], 10, 0, 2),
                inst("Add", &["List", "α"], 11, -5, 1),
            ],
            designations: vec![
                desig("+", "Add", "Add::add"),
                desig("==", "Eq", "Eq::eq"),
            ],
            entries: vec![
                entry("simp_rule", "add_zero", 20, 100, 0xaa),
                entry("grind_rule", "len_append", 21, -1, 0x55),
            ],
        };
        assert!(!delta.is_empty());
        let encoded = delta.encode().unwrap();
        let decoded = RegistryDelta::decode(&encoded).unwrap();
        assert_eq!(decoded, delta);
    }

    #[test]
    fn decode_rejects_corrupt_truncated_and_crafted_inputs() {
        let delta = RegistryDelta {
            instances: vec![inst("Eq", &["Nat"], 1, 0, 1)],
            designations: vec![desig("+", "Add", "Add::add")],
            entries: vec![entry("simp_rule", "id", 2, 0, 7)],
        };
        let valid = delta.encode().unwrap();

        // Every strict truncation must return Err without panicking.
        for len in 0..valid.len() {
            assert!(RegistryDelta::decode(&valid[..len]).is_err(), "len={len}");
        }

        // Single-bit flips anywhere (magic, counts, UTF-8, payload, checksum).
        for idx in 0..valid.len() {
            let mut damaged = valid.clone();
            damaged[idx] ^= 0x01;
            assert!(RegistryDelta::decode(&damaged).is_err(), "flip idx={idx}");
        }

        // Valid checksum over wrong magic.
        let mut bad_magic = valid[..valid.len() - CHECKSUM_LEN].to_vec();
        bad_magic[7] = b'9';
        assert!(RegistryDelta::decode(&re_sign(&bad_magic)).is_err());

        // Valid checksum over inflated instance count (must not OOM).
        let mut huge_count = MAGIC.to_vec();
        huge_count.extend_from_slice(&u32::MAX.to_le_bytes());
        huge_count.extend_from_slice(&0u32.to_le_bytes());
        huge_count.extend_from_slice(&0u32.to_le_bytes());
        assert!(RegistryDelta::decode(&re_sign(&huge_count)).is_err());

        // Valid checksum over invalid UTF-8 string.
        let mut bad_utf8 = MAGIC.to_vec();
        bad_utf8.extend_from_slice(&1u32.to_le_bytes()); // 1 instance
        bad_utf8.extend_from_slice(&2u32.to_le_bytes()); // class_sym len = 2
        bad_utf8.extend_from_slice(&[0xff, 0xfe]); // invalid UTF-8
        bad_utf8.extend_from_slice(&0u32.to_le_bytes()); // 0 heads
        bad_utf8.extend_from_slice(&0u32.to_le_bytes()); // decl_id
        bad_utf8.extend_from_slice(&0i32.to_le_bytes()); // priority
        bad_utf8.push(0); // specificity
        bad_utf8.extend_from_slice(&0u32.to_le_bytes()); // 0 designations
        bad_utf8.extend_from_slice(&0u32.to_le_bytes()); // 0 entries
        assert!(RegistryDelta::decode(&re_sign(&bad_utf8)).is_err());

        // Valid checksum with trailing unconsumed bytes.
        let mut trailing = valid[..valid.len() - CHECKSUM_LEN].to_vec();
        trailing.push(0x42);
        assert!(RegistryDelta::decode(&re_sign(&trailing)).is_err());

        // Valid checksum with string length beyond remaining bytes.
        let mut bad_str_len = MAGIC.to_vec();
        bad_str_len.extend_from_slice(&0u32.to_le_bytes()); // 0 instances
        bad_str_len.extend_from_slice(&1u32.to_le_bytes()); // 1 designation
        bad_str_len.extend_from_slice(&9999u32.to_le_bytes()); // bogus op len
        bad_str_len.extend_from_slice(b"++++++++++++++++++++++++");
        assert!(RegistryDelta::decode(&re_sign(&bad_str_len)).is_err());
    }

    #[test]
    fn merge_is_deterministic_independent_of_delta_order_and_duplicates() {
        let a = RegistryDelta {
            instances: vec![
                inst("Eq", &["Nat"], 1, 0, 2),
                inst("Ord", &["Nat"], 2, 10, 2),
            ],
            designations: vec![desig("==", "Eq", "Eq::eq")],
            entries: vec![entry("simp_rule", "add_zero", 3, 5, 1)],
        };
        let b = RegistryDelta {
            instances: vec![
                inst("Eq", &["List"], 4, 0, 1),
                inst("Eq", &["Nat"], 1, 0, 2), // diamond duplicate
            ],
            designations: vec![
                desig("+", "Add", "Add::add"),
                desig("==", "Eq", "Eq::eq"),
            ],
            entries: vec![
                entry("simp_rule", "mul_one", 5, 5, 2),
                entry("grind_rule", "len_nil", 6, 0, 3),
            ],
        };
        let c = RegistryDelta {
            instances: vec![inst("Eq", &["Bool"], 7, 50, 1)],
            designations: vec![desig("<", "LT", "LT::lt")],
            entries: vec![entry("simp_rule", "add_zero", 8, 100, 4)],
        };

        let expected = RegistryView::merge(&[&a, &b, &c]);
        for perm in [
            vec![&a, &c, &b],
            vec![&b, &a, &c],
            vec![&b, &c, &a],
            vec![&c, &a, &b],
            vec![&c, &b, &a],
            vec![&c, &a, &b, &a, &b, &c],
        ] {
            let actual = RegistryView::merge(&perm);
            assert_eq!(actual, expected);
            assert_eq!(actual.class_hashes(), expected.class_hashes());
            assert_eq!(actual.table_hashes(), expected.table_hashes());
        }

        // Exact duplicate rows are collapsed.
        assert_eq!(expected.instances("Eq").len(), 3);
        assert_eq!(expected.designations("==").len(), 1);
    }

    #[test]
    fn priority_and_specificity_tie_breaking() {
        let delta = RegistryDelta {
            instances: vec![
                inst("Ring", &["Fallback"], 1, 0, 1),
                inst("Ring", &["Concrete"], 2, 0, 3),
                inst("Ring", &["Mid"], 3, 0, 2),
                inst("Ring", &["HighPrioGeneric"], 4, 10, 0),
                inst("Ring", &["NegPrio"], 5, -10, 255),
                inst("Ring", &["TieB"], 6, 0, 2),
                inst("Ring", &["TieA"], 7, 0, 2),
                inst("Ring", &["TieA"], 5, 0, 2),
            ],
            designations: Vec::new(),
            entries: vec![
                entry("simp_rule", "f", 10, 1, 1),
                entry("simp_rule", "f", 11, 50, 2),
                entry("simp_rule", "f", 12, -3, 3),
                entry("simp_rule", "f", 9, 50, 4),
                entry("simp_rule", "g", 13, 100, 5),
            ],
        };

        let view = RegistryView::merge(&[&delta]);
        let ordered_ids: Vec<u32> = view.instances("Ring").iter().map(|r| r.decl_id).collect();
        // Order: (priority DESC, specificity DESC, heads ASC, decl_id ASC)
        assert_eq!(ordered_ids, vec![4, 2, 3, 5, 7, 6, 1, 5]);

        let simp_f: Vec<u32> = view
            .lookup_table("simp_rule", "f")
            .iter()
            .map(|r| r.decl_id)
            .collect();
        assert_eq!(simp_f, vec![9, 11, 10, 12]);
        assert!(view.lookup_table("simp_rule", "missing").is_empty());
        assert!(view.instances("Unknown").is_empty());
        assert!(view.designations("*").is_empty());
    }

    #[test]
    fn early_cutoff_class_and_table_hashes() {
        let base = RegistryDelta {
            instances: vec![
                inst("Eq", &["Nat"], 1, 0, 2),
                inst("Ord", &["Nat"], 2, 0, 2),
            ],
            designations: vec![desig("==", "Eq", "Eq::eq")],
            entries: vec![
                entry("simp_rule", "add_zero", 3, 0, 1),
                entry("grind_rule", "len_append", 4, 0, 2),
            ],
        };

        // Reordering rows inside a delta leaves hashes untouched.
        let reordered = RegistryDelta {
            instances: base.instances.iter().rev().cloned().collect(),
            designations: base.designations.clone(),
            entries: base.entries.iter().rev().cloned().collect(),
        };
        assert_eq!(base.class_hashes(), reordered.class_hashes());
        assert_eq!(base.table_hashes(), reordered.table_hashes());

        // Add a new simp_rule; pure decls and Eq/grind_rule readers keep warm hits.
        let mut simp_changed = base.clone();
        simp_changed.entries.push(entry("simp_rule", "mul_zero", 5, 0, 9));

        let old_c = base.class_hashes();
        let new_c = simp_changed.class_hashes();
        let old_t = base.table_hashes();
        let new_t = simp_changed.table_hashes();

        assert_eq!(old_c, new_c);
        assert_eq!(old_t.get("grind_rule"), new_t.get("grind_rule"));
        assert_ne!(old_t.get("simp_rule"), new_t.get("simp_rule"));

        let pure_reads = RegistryReads::default();
        assert!(pure_reads.is_empty());
        assert!(pure_reads.matches_hashes(&old_c, &new_c, &old_t, &new_t));

        let mut eq_reads = RegistryReads::default();
        eq_reads.record_class("Eq");
        eq_reads.record_table("grind_rule");
        assert!(eq_reads.matches_hashes(&old_c, &new_c, &old_t, &new_t));

        let mut simp_reads = RegistryReads::default();
        simp_reads.record_table("simp_rule");
        assert!(!simp_reads.matches_hashes(&old_c, &new_c, &old_t, &new_t));

        // Adding an instance for Ord invalidates Ord readers and absent-class
        // readers once Show appears, without invalidating Eq or simp_rule readers.
        let mut class_changed = base.clone();
        class_changed.instances.push(inst("Ord", &["Bool"], 6, 0, 2));
        class_changed.instances.push(inst("Show", &["Nat"], 7, 0, 2));
        let new_c2 = class_changed.class_hashes();
        let new_t2 = class_changed.table_hashes();

        assert!(eq_reads.matches_hashes(&old_c, &new_c2, &old_t, &new_t2));
        assert!(simp_reads.matches_hashes(&old_c, &new_c2, &old_t, &new_t2));

        let mut ord_reads = RegistryReads::default();
        ord_reads.record_class("Ord");
        assert!(!ord_reads.matches_hashes(&old_c, &new_c2, &old_t, &new_t2));

        let mut show_reads = RegistryReads::default();
        show_reads.record_class("Show");
        assert!(!show_reads.matches_hashes(&old_c, &new_c2, &old_t, &new_t2));

        // An unrelated absent table remains unaffected.
        let mut absent_table_reads = RegistryReads::default();
        absent_table_reads.record_table("derive_rule");
        assert!(absent_table_reads.matches_hashes(&old_c, &new_c2, &old_t, &new_t2));
    }
}
