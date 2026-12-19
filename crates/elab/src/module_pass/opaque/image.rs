//! Static demand tables for an exact, single-target proof checkpoint.
//! Only the target needs an AST. An isolated attempt stops on *any*
//! outstanding demand, before the driver could visit another module.
//! The cache binds these bytes to the original exact bundle and verifies
//! its checksum before decoding. No bindings or verdicts come from here.

use super::*;
use crate::demand_index::*;
use heather_syntax::Visibility;

const MAGIC: &[u8] = b"HDMD02";

struct Input<'a> {
    bytes: &'a [u8],
    counts: Vec<usize>,
}

impl Input<'_> {
    fn take(&mut self, n: usize) -> Option<&[u8]> {
        let (head, tail) = self.bytes.split_at_checked(n)?;
        self.bytes = tail;
        Some(head)
    }

    fn number(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }

    fn len(&mut self) -> Option<usize> {
        let n = self.number()?;
        (n <= self.bytes.len()).then_some(n)
    }
}

fn number(out: &mut Vec<u8>, n: usize) -> Option<()> {
    out.extend_from_slice(&u32::try_from(n).ok()?.to_le_bytes());
    Some(())
}

// Fixed-depth schema. Decode collections incrementally so a bad length
// cannot cause an allocation before the corresponding entries are read.
trait Field: Sized {
    fn write(&self, out: &mut Vec<u8>) -> Option<()>;
    fn read(input: &mut Input<'_>) -> Option<Self>;
}

impl Field for u8 {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> { out.push(*self); Some(()) }
    fn read(r: &mut Input<'_>) -> Option<Self> { Some(r.take(1)?[0]) }
}

impl Field for bool {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> { (*self as u8).write(out) }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        match u8::read(r)? { 0 => Some(false), 1 => Some(true), _ => None }
    }
}

// All bare usize fields in DemandIndex are module ordinals. Item and
// byte offsets have their own representations below.
impl Field for usize {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> { number(out, *self) }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let m = r.number()?;
        (m < r.counts.len()).then_some(m)
    }
}

impl Field for ItemId {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        self.module_idx.write(out)?;
        number(out, self.item_idx)
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let module_idx = usize::read(r)?;
        let item_idx = r.number()?;
        (item_idx < r.counts[module_idx]).then_some(Self { module_idx, item_idx })
    }
}

impl Field for Span {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        number(out, self.start)?;
        number(out, self.end)
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let (start, end) = (r.number()?, r.number()?);
        (start <= end).then_some(Self { start, end })
    }
}

impl Field for String {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        number(out, self.len())?;
        out.extend_from_slice(self.as_bytes());
        Some(())
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let len = r.len()?;
        Some(std::str::from_utf8(r.take(len)?).ok()?.to_owned())
    }
}

impl<T: Field> Field for Option<T> {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        self.is_some().write(out)?;
        if let Some(value) = self { value.write(out)?; }
        Some(())
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        Some(if bool::read(r)? { Some(T::read(r)?) } else { None })
    }
}

macro_rules! tuple {
    ($($t:ident $i:tt),+) => {
        impl<$($t: Field),+> Field for ($($t,)+) {
            fn write(&self, out: &mut Vec<u8>) -> Option<()> {
                $(self.$i.write(out)?;)+
                Some(())
            }
            fn read(r: &mut Input<'_>) -> Option<Self> { Some(($($t::read(r)?,)+)) }
        }
    }
}
tuple!(A 0, B 1);
tuple!(A 0, B 1, C 2);

impl<T: Field> Field for Vec<T> {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        number(out, self.len())?;
        for value in self { value.write(out)?; }
        Some(())
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let mut values = Vec::new();
        for _ in 0..r.len()? { values.push(T::read(r)?); }
        Some(values)
    }
}

impl<T: Field + Ord> Field for BTreeSet<T> {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        number(out, self.len())?;
        for key in self { key.write(out)?; }
        Some(())
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let values = Vec::<T>::read(r)?;
        let n = values.len();
        let set = Self::from_iter(values);
        (set.len() == n).then_some(set)
    }
}

impl<K: Field + Ord, V: Field> Field for BTreeMap<K, V> {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        number(out, self.len())?;
        for (k, v) in self { k.write(out)?; v.write(out)?; }
        Some(())
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        let entries = Vec::<(K, V)>::read(r)?;
        let n = entries.len();
        let map = Self::from_iter(entries);
        (map.len() == n).then_some(map)
    }
}

macro_rules! tags {
    ($ty:ident { $($variant:ident = $tag:literal),+ }) => {
        impl Field for $ty {
            fn write(&self, out: &mut Vec<u8>) -> Option<()> {
                out.push(match self { $(Self::$variant => $tag,)+ });
                Some(())
            }
            fn read(r: &mut Input<'_>) -> Option<Self> {
                Some(match u8::read(r)? { $($tag => Self::$variant,)+ _ => return None })
            }
        }
    };
}
tags!(Visibility { Public = 0, Package = 1, Private = 2 });
tags!(SymbolKind { Fn = 0, Theorem = 1, Axiom = 2, Inductive = 3, Ctor = 4, Class = 5,
    Datarepr = 6, Prefixed = 7, PrefixedRecord = 8 });

impl Field for HeadKey {
    fn write(&self, out: &mut Vec<u8>) -> Option<()> {
        match self {
            Self::Wildcard => 0u8.write(out),
            Self::Named(s) => { 1u8.write(out)?; s.write(out) }
        }
    }
    fn read(r: &mut Input<'_>) -> Option<Self> {
        match u8::read(r)? {
            0 => Some(Self::Wildcard), 1 => Some(Self::Named(String::read(r)?)), _ => None,
        }
    }
}

// Exhaustive construction makes adding a lookup table a compile-time
// reminder to persist it. The elaborator fingerprint versions this schema.
macro_rules! fields {
    ($ty:ident { $($field:ident),+ $(,)? }) => {
        impl Field for $ty {
            fn write(&self, out: &mut Vec<u8>) -> Option<()> {
                $(self.$field.write(out)?;)+
                Some(())
            }
            fn read(r: &mut Input<'_>) -> Option<Self> {
                Some(Self { $($field: Field::read(r)?,)+ })
            }
        }
    };
}
fields!(SymbolOrigin { origin_module, item, kind });
fields!(SymbolEntry { name, origin, vis });
fields!(ResolvedImport {
    target, target_name, reexport, whole, tactic, hide_instances, hide_designations,
    hide_evidence, alias, listed, module_span, span,
});
fields!(ModuleIndex {
    idx, name, pkg_private, local, exported, imports, implicit_common, induction_heads,
    listed_disambigs, short_qualifiers, tactic_short_qualifiers, external_qualifiers,
    external_listed, prefix_hooks, generators, member_bases, ordinary_closure,
    tactic_closure, instance_closure, tactic_instance_closure, designation_closure,
    tactic_designation_closure, evidence_closure, tactic_evidence_closure, use_instances,
});
fields!(RegistryHeadIndex {
    classes, class_extends, class_subclasses, use_instance_targets, instance_class,
    instances, instance_indices, designations, evidence, registered, datareprs, impls,
    cimps, meta_slots, item_vis, record_fields,
});

pub(super) type Schedule = Vec<Vec<ItemId>>;

pub(super) fn schedule(
    prep: &PreparedDemand, modules: &[(&str, &str, LintProfile)], target: usize, records: &[DeclRecord],
) -> Option<Schedule> {
    let order = proof_schedule(records, None, &prep.files, modules, &prep.plans, &prep.scc_by_name, target)?;
    order.into_iter().zip(records).map(|((id, _), rec)| {
        let m = id.module_idx;
        let plan = &prep.plans[m];
        if !matches_source_slice(&rec.source, &prep.files[m], modules[m].1, id.item_idx, plan) {
            return None;
        }
        Some(match plan.in_group.get(&id.item_idx) {
            Some(&g) => plan.groups[g].iter().map(|&item_idx| ItemId { module_idx: m, item_idx }).collect(),
            None => vec![id],
        })
    }).collect()
}

pub(in crate::module_pass) fn encode(
    prep: &PreparedDemand, index: &DemandIndex, modules: &[(&str, &str, LintProfile)],
    target: usize, outcome: &crate::decl_record::CyclicElabOutcome,
) -> Option<Vec<u8>> {
    if !primeable(&prep.files[target]) { return None; }
    let order = schedule(prep, modules, target, &outcome.records)?;
    // The cache checksums this plan together with the binding identities
    // and links it to this exact full bundle. Never issue it for a record
    // that needs a position missing from the published dependency slots.
    for rec in &outcome.records { rec.check_identity_relocation()?; }
    let mut bytes = MAGIC.to_vec();
    let mut imports = Vec::new();
    for (module_idx, file) in prep.files.iter().enumerate() {
        number(&mut bytes, file.items.len())?;
        for (item_idx, item) in file.items.iter().enumerate() {
            if matches!(item, Item::Import(_)) { imports.push(ItemId { module_idx, item_idx }); }
        }
    }
    target.write(&mut bytes)?;
    for (module, scope) in index.modules.iter().zip(&outcome.scopes) {
        module.write(&mut bytes)?;
        scope.paths.write(&mut bytes)?;
    }
    index.registries.write(&mut bytes)?;
    prep.all_scc_inductive_members.write(&mut bytes)?;
    imports.write(&mut bytes)?;
    order.write(&mut bytes)?;
    Some(bytes)
}

pub(super) fn restore(
    bytes: &[u8], elab: &mut Elaborator, modules: &[(&str, &str, LintProfile)],
    target: usize, scopes: &[Scope], records: &[DeclRecord],
) -> Option<(PreparedDemand, Rc<DemandContext>, Schedule)> {
    if scopes.len() != modules.len() { return None; }
    let mut r = Input { bytes: bytes.strip_prefix(MAGIC)?, counts: Vec::new() };
    for &(_, src, _) in modules {
        let count = r.number()?;
        if count > src.len() { return None; }
        r.counts.push(count);
    }
    if usize::read(&mut r)? != target { return None; }
    let mut scopes = scopes.to_vec();
    let mut canon_names = Vec::new();
    let mut by_name = BTreeMap::new();
    let mut tables = Vec::new();
    for (i, scope) in scopes.iter_mut().enumerate() {
        let table = ModuleIndex::read(&mut r)?;
        let name = canonical_module_name(modules[i].0);
        if table.idx != i || table.name != name || scope.module != name
            || by_name.insert(name.clone(), i).is_some()
        {
            return None;
        }
        tables.push(table);
        canon_names.push(name);
        scope.paths = Field::read(&mut r)?;
    }
    let index = DemandIndex { modules: tables, by_name, registries: Field::read(&mut r)? };
    let heads = BTreeSet::read(&mut r)?;
    let imports = Vec::<ItemId>::read(&mut r)?;
    let order = Schedule::read(&mut r)?;
    if !r.bytes.is_empty() || order.len() != records.len() { return None; }

    // Only check_one can consume this partial preparation. Its attempt
    // must stop before following any demand, even into a target sibling.
    let mut files = vec![heather_syntax::File {
        pkg_private: false, items: Vec::new(), section_typarams: Vec::new(),
    }; modules.len()];
    let mut file = stats::timed(stats::Timer::Parse, || parse_file(modules[target].1)).ok()?;
    crate::return_tuples::expand(&mut file.items).ok()?;
    if !primeable(&file) || file.items.len() != r.counts[target] { return None; }
    files[target] = file;
    let prep = PreparedDemand::from_files(elab, canon_names, files, Vec::new(), scopes, &index, heads);
    for (members, rec) in order.iter().zip(records) {
        let id = members.first()?;
        let m = id.module_idx;
        if rec.module != prep.canon_names[m] || members.iter().any(|item| item.module_idx != m) {
            return None;
        }
        if m == target {
            let file = &prep.files[m];
            if lint::item_span(&file.items[id.item_idx]).start != rec.span_start
                || rec.source != slice_source(file, modules[m].1, id.item_idx, &prep.plans[m])
            {
                return None;
            }
        }
    }
    // No mutation of the live fork until all fallible decoding is complete.
    elab.names.finish_layer();
    for scope in &prep.scopes { elab.names.register_module_scope(scope.clone()); }
    ModulePassMut(elab).propagate_scc_reexports(&prep.canon_names, &index);
    let ctx = DemandContext::for_modules(index, &r.counts);
    ctx.mark_committed(&imports);
    stats::count(stats::Counter::DeclProofIndexHits);
    Some((prep, ctx, order))
}
