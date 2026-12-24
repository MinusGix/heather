//! Import-scoped registry dependencies for the segment cache.
use heather_k1::hash::{HashMap, HashSet};
use super::registry::*;
use super::{Finished, Hash, Module, Symbol, Unit, digest, field, invalid};
use std::{collections::BTreeMap, io::Result};

type Hashes = BTreeMap<String, Hash>;

pub(super) struct Imports<'a> {
    pub flat: Option<(Vec<u8>, Vec<&'a super::Signature>)>,
    pub view: RegistryView,
    pub instances: BTreeMap<u32, String>,
    /// The instances of each class, and what they are.
    classes: BTreeMap<String, (RegistryDelta, Vec<u8>)>,
    tables: Hashes,
}

/// What these modules register, in the numbering of `slots`, by module and as
/// one view.
pub(super) fn registered<'a>(order: &[String], done: &'a impl Finished, slots: &[Symbol])
    -> Result<(Vec<(&'a super::Segment, RegistryDelta)>, RegistryView)>
{
    let mut deltas = Vec::new();
    let mut ids = HashMap::default();
    for name in order {
        let seg = &done[name.as_str()];
        if seg.registry_delta.is_empty() { continue }
        if ids.is_empty() {
            ids.extend(slots.iter().enumerate().map(|(i, sym)| (sym, i as u32)));
        }
        let relocate = |id| {
            let sym = seg.symbol(id).ok_or_else(|| invalid("registry slot"))?;
            ids.get(sym).copied().ok_or_else(|| invalid("registry import"))
        };
        let mut delta = seg.registry_delta.clone();
        for row in &mut delta.entries { row.decl_id = relocate(row.decl_id)? }
        for row in &mut delta.instances { row.decl_id = relocate(row.decl_id)? }
        deltas.push((seg, delta));
    }
    let view = RegistryView::merge(&deltas.iter().map(|d| &d.1).collect::<Vec<_>>());
    // Two classes can have one name, so ask for the class and not for the row.
    let mut links: HashMap<&str, (&Symbol, &DesignationRow)> = HashMap::default();
    for (seg, _) in &deltas {
        for row in seg.registry_delta.designations.iter().filter(|r| matches!(Module::linked_operator(r), Some((_, false)))) {
            let class = seg.known_as(&row.class_sym).ok_or_else(|| invalid("unknown designation class"))?;
            let (old, first) = *links.entry(&row.op).or_insert((class, row));
            if (old, &first.method_sym) != (class, &row.method_sym) {
                return Err(invalid(format_args!("imported modules give `{}` two meanings, `{}::{}` and `{}::{}`",
                    row.op, old.module, first.method_sym, class.module, row.method_sym)))
            }
        }
    }
    Ok((deltas, view))
}

impl<'a> Imports<'a> {
    pub fn collect(order: &[String], done: &'a impl Finished, slots: &[Symbol], unit: &Unit<'_>,
        context: &mut Vec<u8>) -> Result<Self>
    {
        let (mut deltas, view) = registered(order, done, slots)?;
        // Of instances that are the same, the one from the oldest module is
        // taken. So their order matters, also between classes with one operator.
        deltas.sort_by_key(|(seg, _)| (seg.dependencies.len(), &seg.name));
        for (seg, _) in deltas.iter().filter(|(seg, _)| !seg.registry_delta.instances.is_empty()) { field(context, seg.name.as_bytes()) }
        let mut instances = BTreeMap::new();
        let mut classes = BTreeMap::<String, (RegistryDelta, Vec<u8>)>::new();
        for (seg, delta) in &deltas {
            for (row, own) in delta.instances.iter().zip(&seg.registry_delta.instances) {
                let sym = &slots[row.decl_id as usize];
                let local = (own.decl_id as usize).checked_sub(seg.import_count())
                    .ok_or_else(|| invalid("nonlocal instance"))?;
                let sig = &seg.declarations()[local];
                instances.insert(row.decl_id, sym.name.clone());
                // Tie order, types and reducible bodies matter even when head keys agree.
                let (rows, bytes) = classes.entry(row.class_sym.clone()).or_default();
                // The view uses replay IDs. Take class-local ordinals instead so
                // an earlier unrelated instance cannot perturb a queried class.
                rows.instances.push(InstanceRow { decl_id: rows.instances.len() as u32, ..row.clone() });
                field(bytes, sym.module.as_bytes());
                field(bytes, sym.name.as_bytes());
                bytes.extend(sig.interface);
            }
        }
        let found = Self { flat: None, tables: view.table_hashes(), view, instances, classes };
        // Direct references to named dictionaries are ordinary dependencies.
        if !found.instances.is_empty() {
            let names: HashSet<_> = unit.symbols.iter().copied().collect();
            for (class, rows) in found.view.all_instances() {
                if rows.iter().any(|r| names.contains(found.instances[&r.decl_id].rsplit("::").next().unwrap())) {
                    context.extend(found.class_hash(class).unwrap());
                }
            }
        }
        let designations = found.view.all_designations();
        context.extend((designations.len() as u64).to_le_bytes());
        for rows in designations.values() {
            for row in rows {
                field(context, row.op.as_bytes());
                field(context, row.method_sym.as_bytes());
            }
        }
        Ok(found)
    }

    /// Most modules use the instances of a few classes.
    fn class_hash(&self, class: &str) -> Option<Hash> {
        let (rows, bytes) = self.classes.get(class)?;
        Some(digest(&[rows.class_hashes()[class].as_slice(), bytes].concat()))
    }

    fn hashes(&self, reads: &RegistryReads) -> [Hashes; 2] {
        let classes = reads.classes.iter().filter_map(|c| Some((c.clone(), self.class_hash(c)?))).collect();
        [classes, self.tables.clone()]
    }

    pub fn stamp(&self, reads: &RegistryReads) -> Vec<u8> {
        let mut bytes = Vec::new();
        for (keys, hashes) in [&reads.classes, &reads.tables].into_iter().zip(self.hashes(reads)) {
            bytes.extend((keys.len() as u32).to_le_bytes());
            for key in keys {
                field(&mut bytes, key.as_bytes());
                bytes.push(hashes.contains_key(key) as u8);
                if let Some(hash) = hashes.get(key) { bytes.extend(hash) }
            }
        }
        bytes
    }

    pub fn validate(&self, reads: &RegistryReads, classes: &Hashes, tables: &Hashes) -> Result<()> {
        let [own, own_tables] = self.hashes(reads);
        if reads.matches_hashes(classes, &own, tables, &own_tables) { Ok(()) }
        else { Err(invalid("registry dependency changed")) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn segment_registry_sidecar_round_trip_and_missing_default() {
        let dir = std::env::temp_dir().join(format!("k1-reg-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let build = super::super::build(&dir, &[("m", "axiom x: Nat;")]).unwrap();
        let seg = &build.modules["m"];

        assert_eq!(seg.load_registry().unwrap(), RegistryDelta::default());

        let delta = RegistryDelta {
            instances: vec![InstanceRow { class_sym: "Eq".into(), heads: vec!["Nat".into()],
                decl_id: 0, priority: 10, specificity: 2 }],
            designations: vec![DesignationRow { op: "==".into(), class_sym: "Eq".into(),
                method_sym: "Eq::eq".into() }],
            entries: vec![RegistryRow { table: "simp_rule".into(), head: "x".into(),
                decl_id: 0, priority: 0, payload_hash: [0x11; 32] }],
        };
        seg.write_registry(&delta).unwrap();
        assert_eq!(seg.load_registry().unwrap(), delta);

        // Corrupting the sidecar is rejected cleanly.
        let mut raw = std::fs::read(seg.registry_path()).unwrap();
        *raw.last_mut().unwrap() ^= 0xff;
        std::fs::write(seg.registry_path(), raw).unwrap();
        assert!(seg.load_registry().is_err());

        std::fs::remove_dir_all(&dir).unwrap();
    }
}
