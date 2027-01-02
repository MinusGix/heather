use super::*;
use heather_k1_store as store;
use std::{fs::File, io::{Read, Seek, Write}, path::PathBuf,
    sync::{OnceLock, atomic::{AtomicU64, Ordering}}};

/// Process-local verified import snapshot captured after `Contents::check`,
/// allowing subsequent importers to bypass wire decoding, `FactTable` lookup,
/// `head_keys` WHNF reduction, and `Speller::write`.
#[derive(Debug)]
pub(super) struct VerifiedImport {
    pub entry: k1_arena::CheckedEntry,
    /// `(segment_compacted_slot, verified_content_hash)` for each dependency in `entry`.
    pub deps: Box<[(u32, Hash)]>,
    pub head_keys: Option<heather_elab_v2_arena::CachedHeadKeys>,
    pub parent_keys: Option<heather_elab_v2_arena::CachedParentKeys>,
    pub calling: OnceLock<heather_elab_v2_arena::CachedCalling>,
}

/// Lock-free location of a packed body slice (either inline in `seg-*.k1p` or
/// lazily opened from `proof-*.k1p` only when an opaque proof is requested).
#[derive(Debug)]
enum BodyLoc {
    Hot {
        file: Arc<pack::PackFile>,
        offset: u64,
        len: u32,
        checksum: u64,
    },
    Cold {
        store: Arc<pack::PackStore>,
        pack_id: u64,
        offset: u64,
        len: u32,
        checksum: u64,
    },
}

impl BodyLoc {
    fn read(&self) -> Result<Vec<u8>> {
        match self {
            BodyLoc::Hot { file, offset, len, checksum } => file.read_checked(*offset, *len, *checksum),
            BodyLoc::Cold { store, pack_id, offset, len, checksum } => {
                let pf = store.open_cold(*pack_id)?;
                pf.read_checked(*offset, *len, *checksum)
            }
        }
    }

    fn read_from_snapshots<'a>(
        &self,
        hot_base: u64,
        hot: &'a [u8],
        cold_base: u64,
        cold: Option<&'a [u8]>,
    ) -> Result<&'a [u8]> {
        let (slice, checksum) = match *self {
            BodyLoc::Hot { offset, len, checksum, .. } => {
                let rel = usize::try_from(offset.checked_sub(hot_base).ok_or_else(|| invalid("body bounds"))?).map_err(invalid)?;
                let end = rel.checked_add(len as usize).ok_or_else(|| invalid("body bounds"))?;
                (hot.get(rel..end).ok_or_else(|| invalid("body bounds"))?, checksum)
            }
            BodyLoc::Cold { offset, len, checksum, .. } => {
                let cold = cold.ok_or_else(|| invalid("missing cold snapshot"))?;
                let rel = usize::try_from(offset.checked_sub(cold_base).ok_or_else(|| invalid("body bounds"))?).map_err(invalid)?;
                let end = rel.checked_add(len as usize).ok_or_else(|| invalid("body bounds"))?;
                (cold.get(rel..end).ok_or_else(|| invalid("body bounds"))?, checksum)
            }
        };
        if store::checksum(slice) != checksum { return Err(invalid("pack checksum")) }
        Ok(slice)
    }
}

#[derive(Debug)]
struct Body {
    location: Option<BodyLoc>,
    signature: std::ops::Range<usize>,
    ty: OnceLock<Expr>,
    decoded: OnceLock<Decl>,
    // For importers: the checked wire bytes, and the constants that occur in
    // the declaration without its body, and in the body.
    bytes: OnceLock<Vec<u8>>,
    constants: [OnceLock<Vec<Symbol>>; 2],
    written: OnceLock<Box<[u8]>>,
    verified: OnceLock<VerifiedImport>,
    support_verified: OnceLock<Box<[Hash]>>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RawInstBinder {
    pub head: Option<&'static str>,
    pub is_must: bool,
    pub same_arg: bool,
}

#[derive(Clone, Debug)]
pub(super) struct PhasePart {
    pub roots: std::ops::Range<usize>,
    pub rows: std::ops::Range<usize>,
    pub phase: u8,
}

pub(super) type InstBinderSlot = OnceLock<Option<Box<[RawInstBinder]>>>;

/// Compact DAG node retained by every opened [`Segment`], enabling lazy on-demand
/// reconstruction of transitive `dependencies`, `visible` slot order, and
/// `RegistryView` without eagerly allocating 30,000-slot tables on every settled import.
#[derive(Debug)]
pub(super) struct SettledNode {
    pub name: String,
    pub direct_deps: Box<[Arc<SettledNode>]>,
    deps_cell: OnceLock<Arc<[String]>>,
    trans_cell: OnceLock<Box<[Arc<SettledNode>]>>,
    pub own_symbols: Box<[Symbol]>,
    pub slots: Box<[Symbol]>,
    pub has_helpers: bool,
    pub phase_parts: Box<[PhasePart]>,
    pub registry_delta: Arc<RegistryDelta>,
}

impl SettledNode {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        name: String,
        direct_deps: Box<[Arc<SettledNode>]>,
        deps_opt: Option<Arc<[String]>>,
        own_symbols: Box<[Symbol]>,
        slots: Box<[Symbol]>,
        has_helpers: bool,
        phase_parts: Box<[PhasePart]>,
        registry_delta: Arc<RegistryDelta>,
    ) -> Arc<Self> {
        let deps_cell = OnceLock::new();
        if let Some(d) = deps_opt {
            let _ = deps_cell.set(d);
        }
        Arc::new(Self {
            name,
            direct_deps,
            deps_cell,
            trans_cell: OnceLock::new(),
            own_symbols,
            slots,
            has_helpers,
            phase_parts,
            registry_delta,
        })
    }

    pub(super) fn transitive_nodes(&self) -> &[Arc<SettledNode>] {
        self.trans_cell.get_or_init(|| {
            let mut seen = HashSet::default();
            let mut nodes = Vec::new();
            for dep in &self.direct_deps {
                for anc in dep.transitive_nodes() {
                    if seen.insert(anc.name.as_str()) {
                        nodes.push(Arc::clone(anc));
                    }
                }
                if seen.insert(dep.name.as_str()) {
                    nodes.push(Arc::clone(dep));
                }
            }
            nodes.into_boxed_slice()
        })
    }

    pub(super) fn dependencies(&self) -> &Arc<[String]> {
        self.deps_cell.get_or_init(|| {
            self.transitive_nodes().iter().map(|n| n.name.clone()).collect::<Vec<_>>().into()
        })
    }

    pub(super) fn imported_slots(&self) -> Vec<Symbol> {
        let trans = self.transitive_nodes();
        let mut parts: Vec<(&SettledNode, &PhasePart)> = Vec::with_capacity(trans.len());
        let mut cap = 0usize;
        for node in trans {
            cap += node.own_symbols.len();
            for p in &node.phase_parts {
                parts.push((node, p));
            }
        }
        parts.sort_by_key(|&(_, p)| p.phase);
        let mut slots = Vec::with_capacity(cap);
        let mut seen_helpers = HashSet::default();
        for (node, part) in parts {
            let own = &node.own_symbols[part.rows.clone()];
            if !node.has_helpers {
                slots.extend_from_slice(own);
            } else {
                for &sym in own {
                    if sym.is_helper() && !seen_helpers.insert(sym.text()) {
                        continue;
                    }
                    slots.push(sym);
                }
            }
        }
        slots
    }

    pub(super) fn try_registry_view_with_ids(&self, ids: &Slots) -> Result<Arc<RegistryView>> {
        let trans = self.transitive_nodes();
        let mut nodes: Vec<&SettledNode> = Vec::new();
        let mut raw_deltas: Vec<&RegistryDelta> = Vec::new();
        for node in trans {
            if node.registry_delta.is_empty() { continue; }
            nodes.push(node);
            raw_deltas.push(&node.registry_delta);
        }
        let view = RegistryView::merge_relocated(&raw_deltas, |idx, id| {
            let sym = nodes[idx].slots.get(id as usize).ok_or_else(|| invalid("registry slot"))?;
            ids.get(sym).ok_or_else(|| invalid("registry import"))
        })?;
        Ok(Arc::new(view))
    }

    pub(super) fn try_registry_view(&self) -> Result<Arc<RegistryView>> {
        let slots = self.imported_slots();
        let ids = Slots::of(&slots);
        self.try_registry_view_with_ids(&ids)
    }
}

/// On-demand [`RegistryView`] handle on [`Segment`]. Pre-populated when a segment
/// is compiled or planned directly, and computed lazily on first dereference for
/// Case-A settled dependency segments.
#[derive(Clone)]
pub struct LazyRegistryView {
    cell: Arc<OnceLock<Arc<RegistryView>>>,
    node: Option<Arc<SettledNode>>,
}

impl LazyRegistryView {
    pub(super) fn ready(view: Arc<RegistryView>) -> Self {
        Self { cell: Arc::new(OnceLock::from(view)), node: None }
    }

    pub(super) fn deferred(node: Arc<SettledNode>) -> Self {
        Self { cell: Arc::new(OnceLock::new()), node: Some(node) }
    }

    pub(super) fn is_ready(&self) -> bool {
        self.cell.get().is_some()
    }

    pub(super) fn try_arc(&self) -> Result<&Arc<RegistryView>> {
        if let Some(view) = self.cell.get() {
            return Ok(view);
        }
        let built = match &self.node {
            Some(n) => n.try_registry_view()?,
            None => Arc::new(RegistryView::default()),
        };
        let _ = self.cell.set(built);
        Ok(self.cell.get().expect("just initialized"))
    }

    pub(super) fn try_arc_with(&self, ids: &Slots) -> Result<&Arc<RegistryView>> {
        if let Some(view) = self.cell.get() {
            return Ok(view);
        }
        let built = match &self.node {
            Some(n) => n.try_registry_view_with_ids(ids)?,
            None => Arc::new(RegistryView::default()),
        };
        let _ = self.cell.set(built);
        Ok(self.cell.get().expect("just initialized"))
    }
}

impl std::ops::Deref for LazyRegistryView {
    type Target = RegistryView;
    fn deref(&self) -> &RegistryView {
        self.try_arc().expect("validated segment registry view")
    }
}

impl PartialEq for LazyRegistryView {
    fn eq(&self, other: &Self) -> bool { **self == **other }
}

impl std::fmt::Debug for LazyRegistryView {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { (**self).fmt(f) }
}

pub(super) struct CachedSlots(pub(super) Arc<Slots>);

impl std::fmt::Debug for CachedSlots {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CachedSlots(..)")
    }
}

/// Precomputed per-segment intrinsic metadata, computed once at segment creation
/// so every downstream importer avoids rescanning declarations or re-parsing names.
#[derive(Debug)]
pub(super) struct SegmentMeta {
    pub init_phase: u8,
    pub has_helpers: bool,
    pub phase_parts: Box<[PhasePart]>,
    pub widths: Box<[u16]>,
    pub runs: Box<[(String, Box<[String]>)]>,
    /// For each own row when `!has_helpers`: `(root, group_first_local, group_width)`.
    pub row_groups: Box<[(u32, u32, u32)]>,
    pub nominal_heads: Box<[(&'static str, Symbol)]>,
    pub reducible_heads: Box<[&'static str]>,
    pub reducible_class_aliases: Box<[Symbol]>,
    /// One lazy cell per entry in `registry_delta.instances`.
    pub instance_binders: Box<[InstBinderSlot]>,
}

#[derive(Debug)]
pub struct Segment {
    pub(super) name: String,
    /// Local names that importers cannot use, even by full module path.
    pub(super) private: BTreeSet<String>,
    /// Number of imported slots in this build's elaboration arena on a miss.
    pub hydrated: usize,
    /// How often that elaboration began again from the first declaration.
    pub restarts: usize,
    pub(super) source: String,
    key: Hash,
    header_hash: Hash,
    exported_rows_hash: Hash,
    has_test_reads: bool,
    seen_ok: bool,
    row_tags: Box<[u8]>,
    pack: Arc<pack::PackStore>,
    hot_file: Arc<pack::PackFile>,
    hot_off: u64,
    hot_len: u32,
    cold_pack: u64,
    cold_off: u64,
    cold_len: u32,
    registry_hash: Hash,
    delta_location: Option<BodyLoc>,
    /// Only declarations and directives published by this unit.
    pub registry_delta: RegistryDelta,
    pub registry_reads: RegistryReads,
    /// Deduplicated transitive imports in this segment's slot numbering.
    /// With the numbers that [Self::visible] takes.
    pub registry_view: LazyRegistryView,
    pub(super) settled_node: Arc<SettledNode>,
    imports: Vec<String>,
    /// The declarations that a number in here stands for: the imports that it
    /// loaded, and then its own. So nothing here changes if an import has one more.
    slots: Vec<Symbol>,
    /// Lazy reverse map from `Symbol` to compacted index in `slots`.
    slot_index: OnceLock<HashMap<Symbol, u32>>,
    /// Bitset of all transitive imported symbols (`slots` before `own_symbols`).
    pub(super) imported_set: Symbols,
    /// Bitset of all transitive imported + own symbols.
    pub(super) all_set: Symbols,
    /// Ordered `[imported_slots..., own_symbols...]`, materialized on demand for settled modules.
    visible_cell: OnceLock<Vec<Symbol>>,
    /// Cached symbol-to-imported-slot map (`Slots::of(imported)`) for client indexing.
    pub(super) cached_slots: OnceLock<CachedSlots>,
    /// Reusable import `Catalog` / `MentionTable` / `Row` index for `with_client`.
    pub(super) prepared_index: OnceLock<Arc<lazy::PreparedIndex>>,
    pub(super) hidden: Symbols,
    pub(super) scope: Option<Symbols>,
    public: OnceLock<Symbols>,
    rests: OnceLock<Hash>,
    /// One hash for what the numbers in here stand for.
    numbers: OnceLock<Hash>,
    rows: Vec<Signature>,
    pub(super) blocks: BTreeMap<usize, Decl>,
    /// By row, for those that have any.
    pub(super) learned: BTreeMap<usize, Learned>,
    /// What this file writes differently than agreed.
    pub warnings: Vec<Warning>,
    interface: Hash,
    // Packed one-axiom envelopes for direct replay, independent of Signature.ty.
    signatures: Vec<u8>,
    bodies: Vec<Body>,
    pub(super) meta: SegmentMeta,
    pub(super) own: Option<receipt::OwnSurface>,
    pub(super) skip: Option<receipt::SkipInfo>,
}

impl Segment {
    fn rows_opaque(&self) -> bool {
        self.rows.iter().any(|row| row.module_opaque)
    }
    pub(super) fn own_opt(&self) -> Option<&receipt::OwnSurface> {
        self.own.as_ref()
    }
    pub(super) fn dependencies(&self) -> &[String] {
        self.settled_node.dependencies()
    }
    pub(super) fn dependencies_arc(&self) -> Arc<[String]> {
        Arc::clone(self.settled_node.dependencies())
    }
    pub(super) fn has_visible(&self) -> bool {
        self.visible_cell.get().is_some()
    }
    pub(super) fn init_visible_from_imported(&self, mut imported: Vec<Symbol>) -> &[Symbol] {
        let v = self.visible_cell.get_or_init(|| {
            imported.extend_from_slice(self.own_symbols());
            imported
        });
        &v[..v.len() - self.rows.len()]
    }
    pub(super) fn slot_ids_or_init(&self, imported: &[Symbol]) -> Arc<Slots> {
        Arc::clone(&self.cached_slots.get_or_init(|| CachedSlots(Arc::new(Slots::of(imported)))).0)
    }
    pub(super) fn visible_slice(&self) -> &[Symbol] {
        self.visible_cell.get_or_init(|| {
            let mut v = self.settled_node.imported_slots();
            v.extend_from_slice(self.own_symbols());
            v
        })
    }
    pub(super) fn settled_pin_opt(&self, filters: &[Filter]) -> Option<Box<receipt::SettledPin>> {
        self.seen_ok.then(|| Box::new(self.settled_pin(filters)))
    }
    pub(super) fn settled_pin(&self, filters: &[Filter]) -> receipt::SettledPin {
        let rows = self.rows.iter().zip(&self.row_tags).map(|(r, &t)| (r.name.clone(), t)).collect();
        let runs = self.meta.runs.iter().map(|(h, ts)| (h.clone(), ts.to_vec())).collect();
        receipt::SettledPin {
            segment_key: self.key,
            header_hash: self.header_hash,
            interface: self.interface,
            exported_rows_hash: self.exported_rows_hash,
            import_phase: self.meta.init_phase,
            has_test_reads: self.has_test_reads,
            scope_is_none: self.scope.is_none(),
            trivial_vis: self.scope.is_none() && self.hidden.is_empty(),
            rows,
            widths: self.meta.widths.to_vec(),
            private: self.private.clone(),
            filters: filters.to_vec(),
            runs,
        }
    }
    pub(super) fn local_symbol(&self, i: usize) -> &Symbol {
        &self.slots[self.slots.len() - self.rows.len() + i]
    }
    pub(super) fn own_symbols(&self) -> &[Symbol] {
        &self.slots[self.slots.len() - self.rows.len()..]
    }
    pub(super) fn slot_of(&self, sym: &Symbol) -> Option<u32> {
        let index = self.slot_index.get_or_init(|| {
            let mut map = HashMap::with_capacity_and_hasher(self.slots.len(), Default::default());
            for (i, &s) in self.slots.iter().enumerate() {
                map.entry(s).or_insert(i as u32);
            }
            map
        });
        index.get(sym).copied()
    }
    pub(super) fn raw_instance_binders(&self, inst_idx: usize) -> Option<&[RawInstBinder]> {
        self.meta.instance_binders[inst_idx]
            .get_or_init(|| registry_cache::extract_raw_inst_binders(self, inst_idx))
            .as_deref()
    }
    /// What a full name in its registrations is about.
    pub(super) fn known_as(&self, name: &str) -> Option<Symbol> {
        if let Some(s) = Symbol::find(&self.name, name)
            && self.all_set.contains(&s)
            && self.own_symbols().contains(&s)
        {
            return Some(s);
        }
        let table = Symbol::read_table();
        let mut first = None;
        let mut second = false;
        for &s in table.named(name) {
            if self.imported_set.contains(&s) && self.scope.as_ref().is_none_or(|sc| sc.contains(&s)) {
                if first.is_none() {
                    first = Some(s);
                } else {
                    second = true;
                    break;
                }
            }
        }
        drop(table);
        if !second {
            return first;
        }
        known_as_in(&self.name, self.visible_slice(), self.scope.as_ref(), name).copied()
    }
    pub(super) fn import_count(&self) -> usize { self.slots.len() - self.rows.len() }
    /// All that it could import.
    pub(super) fn imported(&self) -> &[Symbol] {
        let v = self.visible_slice();
        &v[..v.len() - self.rows.len()]
    }
    /// How many slots a row takes with those that are generated for it.
    pub(super) fn width(&self, i: usize) -> usize { self.blocks.get(&i).and_then(nominal::layout).map_or(1, |(_, width)| width) }
    /// What an importer had for this row, once one was compared with its content.
    pub(super) fn written(&self, i: usize) -> &OnceLock<Box<[u8]>> { &self.bodies[i].written }
    /// Process-local verified import snapshot, populated on first verified import.
    pub(super) fn verified(&self, i: usize) -> &OnceLock<VerifiedImport> { &self.bodies[i].verified }
    /// Verified `#nat/0` / `#acc/0` support run hashes, populated on first verified import.
    pub(super) fn support_verified(&self, i: usize) -> &OnceLock<Box<[Hash]>> { &self.bodies[i].support_verified }
    /// One hash for the modules behind it, in whatever order.
    pub(super) fn rests(&self) -> Hash {
        *self.rests.get_or_init(|| {
            let mut names: Vec<_> = self.dependencies().iter().collect();
            names.sort_unstable();
            let mut bytes = vec![];
            for name in names { field(&mut bytes, name.as_bytes()) }
            digest(&bytes)
        })
    }
    /// The names that an import can have from here.
    pub(super) fn public(&self) -> &Symbols {
        self.public.get_or_init(|| {
            let mut all = self.all_set.clone();
            all.remove(&self.hidden);
            all
        })
    }
    /// Content-addressed cache key for this checked module.
    pub fn key(&self) -> Hash { self.key }
    /// Path of the hot pack file (`seg-*.k1p`) holding this segment.
    pub fn path(&self) -> &Path { &self.hot_file.path }
    /// Total packed bytes stored on disk for this segment (hot + cold tiers).
    pub fn disk_bytes(&self) -> u64 { u64::from(self.hot_len) + u64::from(self.cold_len) }
    /// Pack file path and byte range of this segment's hot K1DB slice.
    pub fn hot_slice(&self) -> (&Path, u64, u32) { (&self.hot_file.path, self.hot_off, self.hot_len) }
    /// Pack file path and byte range of this segment's cold proof blob, if any.
    pub fn cold_slice(&self) -> Option<(PathBuf, u64, u32)> {
        (self.cold_len > 0 && self.cold_pack != 0)
            .then(|| (pack::cold_pack_path(self.pack.dir(), self.cold_pack), self.cold_off, self.cold_len))
    }
    /// Read this segment as a standalone K1DB buffer, rehydrating any cold
    /// opaque proof rows from `proof-*.k1p`.
    pub fn read_k1db(&self) -> Result<Vec<u8>> {
        let hot = self.hot_file.read_exact_at(self.hot_off, self.hot_len)?;
        let db = store::Segment::open(&hot).map_err(invalid)?;
        let mut owned_bodies: Vec<Vec<u8>> = Vec::with_capacity(db.len());
        let mut metas: Vec<(u16, u16, Vec<u8>)> = Vec::with_capacity(db.len());
        for i in 0..db.len() {
            let e = db.get(i).ok_or_else(|| invalid("row"))?;
            let iface = e.interface().map_err(invalid)?.to_vec();
            if i > 0 && (e.flags & COLD_BODY_FLAG) != 0 {
                let (rel_off, len, sum) = decode_cold_stub(e.body().map_err(invalid)?)?;
                let pf = self.pack.open_cold(self.cold_pack)?;
                let body = pf.read_checked(self.cold_off + u64::from(rel_off), len, sum)?;
                metas.push((e.kind, e.flags & !COLD_BODY_FLAG, iface));
                owned_bodies.push(body);
            } else {
                metas.push((e.kind, e.flags, iface));
                owned_bodies.push(e.body().map_err(invalid)?.to_vec());
            }
        }
        let decls: Vec<_> = metas.iter().zip(&owned_bodies).map(|((kind, flags, iface), body)| {
            store::Decl { kind: *kind, flags: *flags, interface: iface, body }
        }).collect();
        store::encode(&decls).map_err(invalid)
    }
    /// Overwrite this segment's cache entry `(key, 0)` with standalone K1DB bytes.
    pub fn overwrite_k1db(&self, bytes: &[u8]) -> Result<()> {
        self.pack.overwrite_key(self.key, bytes, &[])
    }
    /// Remove this segment's cache entry from `segments.idx`.
    pub fn remove_from_cache(&self) -> Result<()> {
        self.pack.remove_key(self.key)
    }
    /// Read and verify the inlined registry delta stored in K1DB row 0 of this segment.
    pub fn load_registry(&self) -> Result<RegistryDelta> {
        let Some(loc) = &self.delta_location else {
            return if self.registry_hash == [0; 32] {
                Ok(RegistryDelta::default())
            } else {
                Err(invalid("missing registry"))
            };
        };
        let bytes = loc.read()?;
        if digest(&bytes) != self.registry_hash { return Err(invalid("stale registry")) }
        RegistryDelta::decode(&bytes)
    }
    pub fn imports(&self) -> &[String] { &self.imports }
    pub fn interface(&self) -> Hash { self.interface }
    pub fn declarations(&self) -> &[Signature] { &self.rows }
    /// Number of kernel `Decl::Axiom` declarations stored in this segment.
    pub fn kernel_axioms(&self) -> usize { self.rows.iter().filter(|row| row.is_axiom()).count() }
    pub fn symbol(&self, id: u32) -> Option<&Symbol> { self.slots.get(id as usize) }
    /// Compacted symbols loaded during elaboration (imported + own declarations).
    pub fn loaded_symbols(&self) -> &[Symbol] { &self.slots }
    /// Whether this segment's elaborated slots mention `sym`.
    pub fn mentions_symbol(&self, sym: &Symbol) -> bool { self.slots.contains(sym) }
    /// Constants occurring in local declaration `row` (`body = false` for signature, `true` for body).
    pub fn row_constants(&self, row: usize, body: bool) -> Result<&[Symbol]> { self.constants(row, body) }
    /// Whether local declaration `name` is marked `priv`.
    pub fn is_private(&self, name: &str) -> bool { self.private.contains(name) }
    /// All that it could use has another number, which changes with its imports.
    pub fn visible(&self, id: u32) -> Option<&Symbol> { self.visible_slice().get(id as usize) }
    /// The number of a declaration in here, if it is one of its own or was loaded.
    pub fn id(&self, module: &str, name: &str) -> Option<u32> {
        self.slots.iter().position(|s| s.module == module && s.name == name).map(|i| i as u32)
    }
    /// Translate an owner's term to this segment's Const numbering.
    pub fn relocate(&self, owner: &Segment, term: &Expr) -> Result<Expr> {
        relocate(owner, &self.slots, term)
    }
    pub fn decoded_bodies(&self) -> usize {
        self.bodies.iter().filter(|b| b.decoded.get().is_some()).count()
    }
    /// Local Const ID. Imported declarations belong to their defining segment.
    /// Nominal blocks are interface data, returned at their first family ID.
    pub fn body(&self, id: u32) -> Result<Option<&Decl>> {
        let i = (id as usize).wrapping_sub(self.slots.len() - self.rows.len());
        if let Some(d) = self.blocks.get(&i) { return Ok(Some(d)) }
        let b = self.bodies.get(i).ok_or_else(|| invalid(("not local", id)))?;
        if b.location.is_none() { return Ok(None) }
        if let Some(d) = b.decoded.get() { return Ok(Some(d)) }
        let bytes = b.read()?;
        let decl = self.check_body(i, &bytes)?;
        Ok(Some(b.decoded.get_or_init(|| decl)))
    }

    /// The committed type of local declaration `i`, decoded lazily from the
    /// packed wire signature buffer.
    pub fn row_ty(&self, i: usize) -> Result<&Expr> {
        let b = self.bodies.get(i).ok_or_else(|| invalid(("not local", i)))?;
        if let Some(ty) = b.ty.get() { return Ok(ty) }
        let ds = wire::decode(&self.signatures[b.signature.clone()]).map_err(invalid)?;
        let Some(Decl::Axiom { ty, .. }) = ds.into_iter().next() else {
            return Err(invalid("signature"))
        };
        Ok(b.ty.get_or_init(|| ty))
    }

    /// The signature of a flat row, as wire bytes.
    pub(super) fn signature_bytes(&self, i: usize) -> &[u8] { &self.signatures[self.bodies[i].signature.clone()] }

    /// A definition with its body, as wire bytes. Many modules import the
    /// same ones, so keep the bytes once they are checked.
    pub(super) fn body_bytes(&self, i: usize) -> Result<&[u8]> {
        let b = &self.bodies[i];
        if let Some(bytes) = b.bytes.get() { return Ok(bytes) }
        let bytes = b.read()?;
        self.check_body(i, &bytes)?;
        Ok(b.bytes.get_or_init(|| bytes))
    }

    /// Whether the body of a row was read already.
    pub(super) fn has_read(&self, i: usize) -> bool { self.bodies[i].constants[1].get().is_some() }

    /// The constants that a row mentions, or with `body` those in its body.
    /// Generated rows of a block mention what the block does. Default values
    /// count as mentioned.
    pub(super) fn constants(&self, i: usize, body: bool) -> Result<&[Symbol]> {
        let cell = &self.bodies[i].constants[usize::from(body)];
        if let Some(found) = cell.get() { return Ok(found) }
        let mut ids = BTreeSet::new();
        let mut seen = HashSet::default();
        let mut rows = i..i + 1;
        if let Some(block) = self.blocks.get(&i) {
            nominal::visit_exprs(block, |e| collect_constants(e, &mut seen, &mut ids))?;
            rows.end = i + nominal::layout(block).ok_or_else(|| invalid("block"))?.1;
        } else {
            let bytes = if body { self.body_bytes(i)? } else { self.signature_bytes(i) };
            wire_constants(bytes, &mut ids)?;
        }
        if !body {
            for (_, learned) in self.learned.range(rows) {
                for (_, default) in &learned.defaults {
                    if let LeftOut::Value(e) = default {
                        collect_constants(e, &mut seen, &mut ids);
                    }
                }
            }
        }
        let found = ids.into_iter().map(|id| self.symbol(id).copied().ok_or_else(|| invalid(k::Error::Unknown(id)))).collect::<Result<_>>()?;
        Ok(cell.get_or_init(|| found))
    }

    fn check_body(&self, i: usize, bytes: &[u8]) -> Result<Decl> {
        let sig = &self.rows[i];
        let names = self.numbers.get_or_init(|| names_hash(&self.slots));
        if Some(value_hash(bytes, names)) != sig.unfolding.or(sig.proof) { return Err(invalid("body signature")) }
        let decl = decode_one(bytes)?;
        let expected_ty = self.row_ty(i)?;
        match &decl {
            Decl::Def { univ_params, ty, reducible, .. }
                if *univ_params == sig.univ_params && *ty == *expected_ty && *reducible == sig.reducible() => {}
            _ => return Err(invalid("body signature")),
        }
        Ok(decl)
    }
}

/// Scan a K1 v2 wire buffer's flat node table and collect every `Node::Const` ID
/// without constructing an arena or AST.
fn wire_constants(mut data: &[u8], out: &mut BTreeSet<u32>) -> Result<()> {
    fn skip_level(data: &mut &[u8]) -> Result<()> {
        let _floor = take(data, 8)?;
        let n = number(data)? as usize;
        let bytes = n.checked_mul(10).ok_or_else(|| invalid("wire level"))?;
        take(data, bytes)?;
        Ok(())
    }
    if take(&mut data, 4)? != b"K1\0\x02" { return Err(invalid("wire magic")) }
    let count = number(&mut data)?;
    for _ in 0..count {
        match take(&mut data, 1)?[0] {
            25 | 26 => {}
            0 | 8 | 9 | 21 | 24 | 27 => { take(&mut data, 4)?; }
            3 | 4 | 5 | 6 | 13 | 15 | 18 | 20 | 22 | 28 => { take(&mut data, 8)?; }
            7 | 14 | 16 | 17 | 23 => { take(&mut data, 12)?; }
            29 => { take(&mut data, 16)?; }
            2 | 10 | 11 | 12 | 19 => skip_level(&mut data)?,
            1 => {
                out.insert(number(&mut data)?);
                let n = number(&mut data)?;
                for _ in 0..n { skip_level(&mut data)?; }
            }
            30 => {
                let n = number(&mut data)? as usize;
                let bytes = n.checked_mul(8).ok_or_else(|| invalid("wire nat"))?;
                take(&mut data, bytes)?;
            }
            _ => return Err(invalid("wire tag")),
        }
    }
    Ok(())
}

impl Body {
    fn read(&self) -> Result<Vec<u8>> {
        self.location.as_ref().ok_or_else(|| invalid("missing body"))?.read()
    }
}

fn names_hash(slots: &[Symbol]) -> Hash {
    let mut bytes = vec![];
    for name in slots {
        field(&mut bytes, name.module.as_bytes());
        field(&mut bytes, name.name.as_bytes());
    }
    digest(&bytes)
}

/// For a stored definition or proof. The numbers in it mean nothing without `names`.
fn value_hash(bytes: &[u8], names: &Hash) -> Hash {
    let mut hash = Sha256::new();
    hash.update(names);
    hash.update(bytes);
    hash.finish()
}

fn decode_one(bytes: &[u8]) -> Result<Decl> {
    let mut ds = wire::decode(bytes).map_err(invalid)?;
    if ds.len() != 1 { return Err(invalid("expected one declaration")) }
    Ok(ds.pop().unwrap())
}

pub(super) fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    input.split_off(..n).ok_or_else(|| invalid("short interface"))
}

pub(super) fn hash(input: &mut &[u8]) -> Result<Hash> {
    Ok(take(input, 32)?.try_into().unwrap())
}

// K1DB row zero binds the source tokens and dependency context to this file.
// Local declaration i occupies row i+1. Its interface is frontend facts,
// content hash, optional value hash, then a wire signature.
// A block head appends its nominal declaration to the signature envelope.
// Bound temporary memory per worker while validating a complete segment.
const MAX_BYTES: u64 = 512 << 20;
const MODULE: u16 = u16::MAX;

// Each installation is (local offset, width, declaration kinds). The
// prelude publishes the built-in Nat block (`#nat/0`), then Acc (`#acc/0`)
// when a root requests both. Pin their widths to this cache version and
// reject partial or repeated blocks.
pub(super) fn expand(unit: &Unit<'_>, mut layout: &[u8], name: &str, imports: &[Symbol])
    -> Result<(Vec<Row>, Vec<Symbol>)>
{
    const NAT: usize = 60;
    const ACC: usize = 7;
    let mut rows = unit.rows.clone();
    let mut slots = imports.to_vec();
    let mut installed = BTreeSet::new();
    let mut next = 0;
    while !layout.is_empty() {
        let start = u32::from_le_bytes(take(&mut layout, 4)?.try_into().unwrap()) as usize;
        let width = take(&mut layout, 1)?[0] as usize;
        if width == 0 {
            let count = u16::from_le_bytes(take(&mut layout, 2)?.try_into().unwrap()) as usize;
            if start < next || count == 0 || !matches!(rows.get(start), Some((_, 1 | 2 | MODULE_OPAQUE, _))) {
                return Err(invalid("helper offset"))
            }
            let mut generated = Vec::with_capacity(count);
            for _ in 0..count {
                let len = u16::from_le_bytes(take(&mut layout, 2)?.try_into().unwrap()) as usize;
                let id = std::str::from_utf8(take(&mut layout, len)?).map_err(invalid)?.to_owned();
                if !is_lifted(&id) { return Err(invalid("helper kind")) }
                let facts = digest(id.as_bytes());
                generated.push((id, 2, facts));
            }
            rows.splice(start..start, generated);
            next = start + count;
            continue;
        }
        if start < next || !matches!(rows.get(start), Some((_, 0..=2 | MODULE_OPAQUE, _))) {
            return Err(invalid("helper offset"))
        }
        let mut kinds = take(&mut layout, width)?;
        let mut generated = Vec::with_capacity(width);
        for (producer, n) in [("nat", NAT), ("acc", ACC)] {
            if kinds.len() < n { continue }
            let first = format!("#{producer}/0");
            if !installed.insert(producer) || imports.iter().any(|s| s.name == first) {
                return Err(invalid("duplicate helpers"))
            }
            for (i, &tag) in take(&mut kinds, n)?.iter().enumerate() {
                let valid = match (producer, i) {
                    ("acc", 0) => tag == nominal::IND,
                    ("acc", 1 | 2) => tag == nominal::GENERATED,
                    _ => matches!(tag, 1 | 2),
                };
                if !valid { return Err(invalid("helper kind")) }
                let id = format!("#{producer}/{i}");
                let facts = digest(id.as_bytes());
                generated.push((id, tag, facts));
            }
        }
        if !kinds.is_empty() { return Err(invalid("helper count")) }
        rows.splice(start..start, generated);
        next = start + width;
    }
    // Importers find a declaration by its name. With two of one name, a theorem
    // about one would be about the other for them. The elaborator refuses these
    // with a better message.
    let mut names = HashSet::default();
    if let Some((twice, ..)) = rows.iter().find(|row| !names.insert(&row.0)) {
        return Err(invalid(format_args!("`{name}` has two declarations with the name `{twice}`")))
    }
    slots.extend(rows.iter().map(|(id, ..)| symbol(name, id)));
    u32::try_from(slots.len()).map_err(invalid)?;
    Ok((rows, slots))
}

// Pin the local installations in each row independently of row zero.
// Even if a whole block and its layout disappear together, the triggering
// declaration still requires those helpers. Imported slots are in the key.
fn helper_flags(rows: &[Row]) -> impl Iterator<Item = u16> {
    rows.iter().scan(0, |flags, (name, ..)| {
        *flags |= match name.as_str() {
            "#nat/0" => 1,
            "#acc/0" => 2,
            _ => 0,
        };
        Some(*flags)
    })
}

/// A declaration that the kernel accepts, and that is too deep to be stored.
fn too_deep(unit: &Unit<'_>, rows: &[Row], i: usize) -> std::io::Error {
    let ast = unit.ast();
    // Shared helpers and lifted proof theorems belong to no declaration of their own in the source.
    let mut left = rows[..i].iter().filter(|row| !row.0.starts_with('#') && !is_lifted(&row.0)).count();
    let root = unit.widths.iter().position(|&width| { let here = left < width; left = left.saturating_sub(width); here });
    let owner = rows[i].0.split_once("#proof/").map_or(rows[i].0.as_str(), |(owner, _)| owner);
    let message = format!("the term that `{owner}` was elaborated to nests more than {} levels deep, and none that is deeper can be stored. Split it into shorter ones",
        k::nesting::limit());
    root.map_or_else(|| invalid(&message), |r| refuse_storage(ast[leaf(&ast, ast.roots[r]).1].span, message.as_str()))
}

const CLASS_ALIAS_FLAG: u16 = 4;
const COLD_BODY_FLAG: u16 = 8;

fn encode_cold_stub(rel_off: u32, len: u32, checksum: u64) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&rel_off.to_le_bytes());
    out[4..8].copy_from_slice(&len.to_le_bytes());
    out[8..16].copy_from_slice(&checksum.to_le_bytes());
    out
}

fn decode_cold_stub(bytes: &[u8]) -> Result<(u32, u32, u64)> {
    if bytes.len() != 16 { return Err(invalid("cold body stub")) }
    let rel_off = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
    let len = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
    let checksum = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
    Ok((rel_off, len, checksum))
}

/// Encoded row bytes alongside metadata for in-memory Segment construction.
#[derive(Debug)]
struct EncodedPart {
    kind: u16,
    interface: Vec<u8>,
    sig_offset: usize,
    stored: Vec<u8>,
    univ_params: u16,
    value: Hash,
    block: Option<Decl>,
    may_be_class_alias: bool,
}

fn push_field_roots(fields: &[k1_arena::check::FieldDecl], out: &mut Vec<k1_arena::ExprId>) {
    for f in fields {
        match f {
            k1_arena::check::FieldDecl::Plain(t) => out.push(*t),
            k1_arena::check::FieldDecl::Rec { tele, indices, .. } => {
                out.extend_from_slice(tele);
                out.extend_from_slice(indices);
            }
        }
    }
}

fn collect_local_hyps_roots(
    module: &Module,
    roots: &[RootRows],
) -> Result<(Vec<k1_arena::ExprId>, Vec<registry_cache::RawHypDom>)> {
    let arena = module.arena();
    let mut local_roots = Vec::new();
    let mut remote_doms = Vec::new();
    for root in roots {
        match root {
            RootRows::Local { start, batch } => {
                let mut id = *start as u32;
                for item in batch {
                    match item {
                        heather_elab_v2_arena::Checked::Term(t) => {
                            match t.decl {
                                k1_arena::check::Decl::Axiom(ty) => local_roots.push(ty),
                                k1_arena::check::Decl::Def(ty, body)
                                | k1_arena::check::Decl::Theorem(ty, body) => {
                                    local_roots.push(ty);
                                    local_roots.push(body);
                                }
                            }
                            id += 1;
                        }
                        heather_elab_v2_arena::Checked::Block(b) => {
                            let width = item.width();
                            for k in 0..width {
                                local_roots.push(arena.decl_type(id + k as u32).map_err(invalid)?);
                            }
                            local_roots.extend_from_slice(&b.params);
                            for m in &b.members {
                                local_roots.extend_from_slice(&m.indices);
                                for c in &m.ctors {
                                    push_field_roots(&c.fields, &mut local_roots);
                                    local_roots.extend_from_slice(&c.result_indices);
                                }
                            }
                            id += width as u32;
                        }
                        heather_elab_v2_arena::Checked::Coind(b) => {
                            let width = item.width();
                            for k in 0..width {
                                local_roots.push(arena.decl_type(id + k as u32).map_err(invalid)?);
                            }
                            local_roots.extend_from_slice(&b.params);
                            local_roots.extend_from_slice(&b.indices);
                            push_field_roots(&b.fields, &mut local_roots);
                            id += width as u32;
                        }
                    }
                }
            }
            RootRows::Remote { binder_doms, .. } => {
                remote_doms.extend_from_slice(binder_doms);
            }
        }
    }
    Ok((local_roots, remote_doms))
}

#[allow(clippy::too_many_arguments)]
fn encode_from_arena(
    module: &Module,
    roots: &[RootRows],
    names: &Hash,
    rows: &[Row],
    contents: &[Hash],
    unit: &Unit<'_>,
    imports: Option<&registry_cache::Imports>,
    place: &mut impl FnMut(u32) -> k::Result<u32>,
) -> Result<Vec<EncodedPart>> {
    let total: usize = roots.iter().map(RootRows::len).sum();
    if total != rows.len() || contents.len() != rows.len() { return Err(invalid("declaration count")) }
    let arena = module.arena();
    let mut enc = k1_arena::WireV2Encoder::new();
    let mut parts = Vec::with_capacity(rows.len());
    let mut block_end = 0usize;
    let mut i = 0usize;
    for root in roots {
        match root {
            RootRows::Local { start, batch } => {
                let mut id = *start as u32;
                for item in batch {
                    match item {
                        heather_elab_v2_arena::Checked::Term(t) => {
                            let (_, tag, facts) = &rows[i];
                            let content = &contents[i];
                            if (i < block_end) != (*tag == nominal::GENERATED) {
                                return Err(invalid("declaration kind"))
                            }
                            let univ_params = arena.decl_params(id).map_err(invalid)?;
                            match t.decl {
                                k1_arena::check::Decl::Def(ty, body)
                                | k1_arena::check::Decl::Theorem(ty, body) => {
                                    if !matches!(*tag, 1 | 2 | MODULE_OPAQUE) {
                                        return Err(invalid("declaration kind"))
                                    }
                                    let is_def = matches!(t.decl, k1_arena::check::Decl::Def(..));
                                    let reducible = is_def && *tag != MODULE_OPAQUE;
                                    let may_be_class_alias = *tag == 1
                                        && imports.is_some_and(|imp| imp.may_return_class_arena(&arena, ty, body));
                                    let mut interface = Vec::with_capacity(128);
                                    interface.extend(facts);
                                    interface.extend(content);
                                    let value_offset = interface.len();
                                    interface.extend([0u8; 32]);
                                    let sig_offset = interface.len();
                                    let stored = enc.encode_def_and_sig(
                                        &arena,
                                        univ_params,
                                        ty,
                                        body,
                                        reducible,
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, i),
                                        e => invalid(e),
                                    })?;
                                    let value = value_hash(&stored, names);
                                    interface[value_offset..sig_offset].copy_from_slice(&value);
                                    parts.push(EncodedPart {
                                        kind: u16::from(*tag), interface, sig_offset, stored,
                                        univ_params, value, block: None, may_be_class_alias,
                                    });
                                }
                                k1_arena::check::Decl::Axiom(ty) => {
                                    if !matches!(*tag, 0 | nominal::GENERATED) {
                                        return Err(invalid("declaration kind"))
                                    }
                                    let mut interface = Vec::with_capacity(128);
                                    interface.extend(facts);
                                    interface.extend(content);
                                    let sig_offset = interface.len();
                                    enc.encode_into(
                                        &arena,
                                        &[k1_arena::WireDecl::Axiom { univ_params, ty }],
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, i),
                                        e => invalid(e),
                                    })?;
                                    parts.push(EncodedPart {
                                        kind: u16::from(*tag), interface, sig_offset, stored: Vec::new(),
                                        univ_params, value: [0; 32], block: None, may_be_class_alias: false,
                                    });
                                }
                            }
                            id += 1;
                            i += 1;
                        }
                        heather_elab_v2_arena::Checked::Block(b) => {
                            let width = item.width();
                            let (_, head_tag, _) = &rows[i];
                            if (i < block_end) != (*head_tag == nominal::GENERATED) {
                                return Err(invalid("declaration kind"))
                            }
                            if *head_tag != nominal::IND || width == 0 || width > rows.len() - i {
                                return Err(invalid("block layout"))
                            }
                            block_end = i + width;
                            for k in 0..width {
                                let r = i + k;
                                let did = id + k as u32;
                                let (_, tag, facts) = &rows[r];
                                let content = &contents[r];
                                if k > 0 && *tag != nominal::GENERATED {
                                    return Err(invalid("declaration kind"))
                                }
                                let univ_params = arena.decl_params(did).map_err(invalid)?;
                                let ty = arena.decl_type(did).map_err(invalid)?;
                                let mut interface = Vec::with_capacity(128);
                                interface.extend(facts);
                                interface.extend(content);
                                let sig_offset = interface.len();
                                let block = if k == 0 {
                                    enc.encode_into(
                                        &arena,
                                        &[k1_arena::WireDecl::Axiom { univ_params, ty }, k1_arena::WireDecl::Ind(b)],
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, r),
                                        e => invalid(e),
                                    })?;
                                    let mut ds = wire::decode(&interface[sig_offset..]).map_err(invalid)?;
                                    if ds.len() != 2 { return Err(invalid("block")) }
                                    Some(ds.pop().unwrap())
                                } else {
                                    enc.encode_into(
                                        &arena,
                                        &[k1_arena::WireDecl::Axiom { univ_params, ty }],
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, r),
                                        e => invalid(e),
                                    })?;
                                    None
                                };
                                parts.push(EncodedPart {
                                    kind: u16::from(*tag), interface, sig_offset, stored: Vec::new(),
                                    univ_params, value: [0; 32], block, may_be_class_alias: false,
                                });
                            }
                            id += width as u32;
                            i += width;
                        }
                        heather_elab_v2_arena::Checked::Coind(b) => {
                            let width = item.width();
                            let (_, head_tag, _) = &rows[i];
                            if (i < block_end) != (*head_tag == nominal::GENERATED) {
                                return Err(invalid("declaration kind"))
                            }
                            if *head_tag != nominal::COIND || width == 0 || width > rows.len() - i {
                                return Err(invalid("block layout"))
                            }
                            block_end = i + width;
                            for k in 0..width {
                                let r = i + k;
                                let did = id + k as u32;
                                let (_, tag, facts) = &rows[r];
                                let content = &contents[r];
                                if k > 0 && *tag != nominal::GENERATED {
                                    return Err(invalid("declaration kind"))
                                }
                                let univ_params = arena.decl_params(did).map_err(invalid)?;
                                let ty = arena.decl_type(did).map_err(invalid)?;
                                let mut interface = Vec::with_capacity(128);
                                interface.extend(facts);
                                interface.extend(content);
                                let sig_offset = interface.len();
                                let block = if k == 0 {
                                    enc.encode_into(
                                        &arena,
                                        &[k1_arena::WireDecl::Axiom { univ_params, ty }, k1_arena::WireDecl::CoInd(b)],
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, r),
                                        e => invalid(e),
                                    })?;
                                    let mut ds = wire::decode(&interface[sig_offset..]).map_err(invalid)?;
                                    if ds.len() != 2 { return Err(invalid("block")) }
                                    Some(ds.pop().unwrap())
                                } else {
                                    enc.encode_into(
                                        &arena,
                                        &[k1_arena::WireDecl::Axiom { univ_params, ty }],
                                        true,
                                        place,
                                        &mut interface,
                                    ).map_err(|e| match e {
                                        k::Error::Wire | k::Error::Depth => too_deep(unit, rows, r),
                                        e => invalid(e),
                                    })?;
                                    None
                                };
                                parts.push(EncodedPart {
                                    kind: u16::from(*tag), interface, sig_offset, stored: Vec::new(),
                                    univ_params, value: [0; 32], block, may_be_class_alias: false,
                                });
                            }
                            id += width as u32;
                            i += width;
                        }
                    }
                }
            }
            RootRows::Remote { rows: rrows, .. } => {
                for rrow in rrows {
                    let (_, tag, facts) = &rows[i];
                    let content = &contents[i];
                    if (i < block_end) != (*tag == nominal::GENERATED) {
                        return Err(invalid("declaration kind"))
                    }
                    if rrow.too_deep { return Err(too_deep(unit, rows, i)) }
                    match (rrow.tag, rrow.body_bytes.is_some(), *tag) {
                        (0, false, 0 | nominal::GENERATED) | (1, true, 1) | (2, true, 2) => {}
                        _ => return Err(invalid("declaration kind")),
                    }
                    let mut sig_bytes = rrow.sig_bytes.clone();
                    k1_arena::remap_wire_v2_slots(&mut sig_bytes, place).map_err(invalid)?;
                    let (stored, value) = if let Some(body) = &rrow.body_bytes {
                        let mut stored = body.clone();
                        k1_arena::remap_wire_v2_slots(&mut stored, place).map_err(invalid)?;
                        let value = value_hash(&stored, names);
                        (stored, value)
                    } else {
                        (Vec::new(), [0; 32])
                    };
                    let mut interface = Vec::with_capacity(64 + if stored.is_empty() { 0 } else { 32 } + sig_bytes.len());
                    interface.extend(facts);
                    interface.extend(content);
                    if !stored.is_empty() { interface.extend(value); }
                    let sig_offset = interface.len();
                    interface.extend_from_slice(&sig_bytes);
                    parts.push(EncodedPart {
                        kind: u16::from(*tag), interface, sig_offset, stored,
                        univ_params: rrow.univ_params, value, block: None,
                        may_be_class_alias: rrow.tag == 1,
                    });
                    i += 1;
                }
            }
        }
    }
    Ok(parts)
}

#[allow(clippy::type_complexity)]
fn join_tiered(
    header: &[u8],
    delta_bytes: &[u8],
    parts: &[EncodedPart],
    rows: &[Row],
) -> Result<(Vec<u8>, Vec<u8>, Vec<Option<store::BodyRef>>, Vec<Option<(u32, u32, u64)>>)> {
    let mut cold = Vec::new();
    let mut stubs: Vec<Option<[u8; 16]>> = Vec::with_capacity(parts.len());
    let mut cold_locs: Vec<Option<(u32, u32, u64)>> = Vec::with_capacity(parts.len());
    for part in parts {
        let is_opaque = part.kind == 2 || part.kind == u16::from(MODULE_OPAQUE);
        if is_opaque && !part.stored.is_empty() {
            let rel_off = u32::try_from(cold.len()).map_err(|_| invalid("segment size"))?;
            let len = u32::try_from(part.stored.len()).map_err(|_| invalid("segment size"))?;
            let sum = store::checksum(&part.stored);
            cold.extend_from_slice(&part.stored);
            stubs.push(Some(encode_cold_stub(rel_off, len, sum)));
            cold_locs.push(Some((rel_off, len, sum)));
        } else {
            stubs.push(None);
            cold_locs.push(None);
        }
    }
    let mut entries = Vec::with_capacity(parts.len() + 1);
    entries.push(store::Decl { kind: MODULE, flags: 0, interface: header, body: delta_bytes });
    for ((part, flags), stub) in parts.iter().zip(helper_flags(rows)).zip(&stubs) {
        let mut row_flags = flags | if part.may_be_class_alias { CLASS_ALIAS_FLAG } else { 0 };
        let body: &[u8] = if let Some(s) = stub {
            row_flags |= COLD_BODY_FLAG;
            s
        } else {
            &part.stored
        };
        entries.push(store::Decl {
            kind: part.kind,
            flags: row_flags,
            interface: &part.interface,
            body,
        });
    }
    let (hot, refs) = store::encode_with_refs(&entries).map_err(invalid)?;
    if hot.len() as u64 + cold.len() as u64 > MAX_BYTES {
        return Err(invalid("segment size"));
    }
    Ok((hot, cold, refs, cold_locs))
}

pub(super) fn publish(path: &Path, bytes: &[u8]) -> Result<File> {
    if bytes.len() as u64 > MAX_BYTES { return Err(invalid("segment size")) }
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let tmp = path.with_extension(format!("{}.{}.tmp", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let mut f = File::options().read(true).write(true).create_new(true).open(&tmp)?;
    // Not flushed to the disk: a segment that a crash damages is found by its
    // checksums, and checked again.
    let result = (|| {
        f.write_all(bytes)?;
        fs::rename(&tmp, path)?;
        Ok(f)
    })();
    if result.is_err() { let _ = fs::remove_file(tmp); }
    result
}

#[allow(clippy::type_complexity)]
fn module_header<'a>(db: &store::Segment<'a>) -> Result<(Hash, &'a [u8], &'a [u8], Option<store::BodyRef>)> {
    let header = db.get(0).ok_or_else(|| invalid("module header"))?;
    let mut data = header.interface().map_err(invalid)?;
    if header.kind != MODULE || header.flags != 0 {
        return Err(invalid("module header"))
    }
    let body = header.body().map_err(invalid)?;
    let body_ref = header.body_ref().map_err(invalid)?;
    Ok((hash(&mut data)?, data, body, body_ref))
}

fn read_segment(file: &mut File) -> Result<Vec<u8>> {
    file.rewind()?;
    // Bound allocation even for a damaged or concurrently grown file.
    let size = file.metadata()?.len();
    if size > MAX_BYTES { return Err(invalid("segment size")) }
    let mut bytes = Vec::with_capacity(size as usize + 1);
    file.take(size + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != size { return Err(invalid("segment changed")) }
    Ok(bytes)
}

fn encode_delta(delta: &RegistryDelta) -> Result<(Hash, Vec<u8>)> {
    if delta.is_empty() { return Ok(([0; 32], Vec::new())) }
    let bytes = delta.encode()?;
    Ok((digest(&bytes), bytes))
}

fn decode_inline_delta(body: &[u8], expected: Hash) -> Result<RegistryDelta> {
    if expected == [0; 32] {
        if !body.is_empty() { return Err(invalid("stale registry")) }
        return Ok(RegistryDelta::default())
    }
    if digest(body) != expected { return Err(invalid("stale registry")) }
    RegistryDelta::decode(body)
}

pub(super) fn number(data: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(take(data, 4)?.try_into().unwrap()))
}

/// What [field] wrote.
fn bytes<'a>(data: &mut &'a [u8]) -> Result<&'a [u8]> {
    let len = u64::from_le_bytes(take(data, 8)?.try_into().unwrap());
    take(data, usize::try_from(len).map_err(invalid)?)
}

pub(super) fn text<'a>(data: &mut &'a [u8]) -> Result<&'a str> { std::str::from_utf8(bytes(data)?).map_err(invalid) }
fn string(data: &mut &[u8]) -> Result<String> { text(data).map(str::to_owned) }

fn known_as_in<'a>(module: &str, visible: &'a [Symbol], scope: Option<&Symbols>, name: &str) -> Option<&'a Symbol> {
    let named = || visible.iter().filter(|s| s.name == name);
    named().find(|s| s.module == module).or_else(|| named().find(|s| scope.is_none_or(|scope| scope.contains(s))))
}

type AgePairList<'a> = (Vec<(&'a str, &'a str)>, Vec<&'a str>);

fn reads_header<'a>(
    header: &mut Vec<u8>,
    imports: &registry_cache::Imports<'a>,
    reads: &RegistryReads,
    loaded: &[u32],
    local_hyps: Option<&[String]>,
) -> (Vec<u8>, AgePairList<'a>) {
    for keys in [&reads.classes, &reads.tables] {
        header.extend((keys.len() as u32).to_le_bytes());
        for key in keys { field(header, key.as_bytes()) }
    }
    match local_hyps {
        None => header.push(0),
        Some(hyps) => {
            header.push(1);
            header.extend((hyps.len() as u32).to_le_bytes());
            for h in hyps { field(header, h.as_bytes()) }
        }
    }
    let (stamped, reads_stamp, age_pairs, brings_dst) = imports.stamp_with_brings(reads, loaded, local_hyps);
    header.extend(digest(&stamped));
    (reads_stamp, (age_pairs, brings_dst))
}

#[allow(clippy::type_complexity)]
fn read_reads<'a>(
    data: &mut &[u8],
    imports: &registry_cache::Imports<'a>,
    loaded: &[u32],
) -> Result<(RegistryReads, Option<Vec<String>>, Vec<u8>, AgePairList<'a>)> {
    let mut reads = RegistryReads::default();
    for keys in [&mut reads.classes, &mut reads.tables] {
        for _ in 0..number(data)? { keys.insert(string(data)?); }
    }
    let local_hyps = match take(data, 1)?[0] {
        0 => None,
        1 => {
            let n = number(data)? as usize;
            let mut hyps = Vec::with_capacity(n);
            for _ in 0..n { hyps.push(string(data)?); }
            Some(hyps)
        }
        _ => return Err(invalid("local hyps flag")),
    };
    let (stamped, reads_stamp, age_pairs, brings_dst) = imports.stamp_with_brings(&reads, loaded, local_hyps.as_deref());
    if digest(&stamped) != hash(data)? {
        return Err(invalid("registry dependency changed"))
    }
    Ok((reads, local_hyps, reads_stamp, (age_pairs, brings_dst)))
}

fn read_reads_fast(data: &mut &[u8]) -> Result<RegistryReads> {
    let mut reads = RegistryReads::default();
    for keys in [&mut reads.classes, &mut reads.tables] {
        for _ in 0..number(data)? { keys.insert(string(data)?); }
    }
    match take(data, 1)?[0] {
        0 => {}
        1 => {
            let n = number(data)? as usize;
            for _ in 0..n { let _ = text(data)?; }
        }
        _ => return Err(invalid("local hyps flag")),
    }
    let _ = hash(data)?;
    Ok(reads)
}

#[allow(clippy::too_many_arguments)]
fn build_receipt_meta<'a, 'b>(
    name: &str,
    unit: &Unit<'_>,
    phase: u8,
    dependencies: &[String],
    rows: &[Signature],
    numbered: &[Symbol],
    visible: &[Symbol],
    scope: Option<&Symbols>,
    registry_hash: Hash,
    delta: &RegistryDelta,
    registry_reads: &RegistryReads,
    reads_stamp: &[u8],
    test_reads: Option<&RegistryReads>,
    reads_age: AgePairList<'a>,
    test_age: Option<AgePairList<'a>>,
    imports: &registry_cache::Imports<'a>,
    targets: &BTreeMap<String, Hash>,
    asked: impl Iterator<Item = &'b str>,
    eligible: bool,
    selection_names: &[String],
) -> Result<(receipt::OwnSurface, Option<receipt::SkipInfo>)> {
    let mut fbytes = Vec::new();
    for (dep, filter) in unit.imports.iter().zip(&unit.filters) {
        if !filter.export && filter.selection.is_none() { continue }
        field(&mut fbytes, dep.as_bytes());
        fbytes.extend([filter.export as u8, filter.selection.is_some() as u8]);
        if let Some(names) = &filter.selection {
            fbytes.extend((names.len() as u64).to_le_bytes());
            for n in names { field(&mut fbytes, n.as_bytes()); }
        }
    }
    let filters_hash = if fbytes.is_empty() { [0; 32] } else { digest(&fbytes) };
    let has_facade = unit.filters.iter().any(|f| f.export);

    let mut helpers_bytes = Vec::new();
    for row in rows {
        if row.name.starts_with('#') { field(&mut helpers_bytes, row.name.as_bytes()); }
    }
    let helpers_hash = if helpers_bytes.is_empty() { [0; 32] } else { digest(&helpers_bytes) };

    let designations_hash = if delta.designations.is_empty() {
        [0; 32]
    } else {
        let mut desigs: Vec<_> = delta.designations.iter().map(|r| {
            let class_mod = known_as_in(name, visible, scope, &r.class_sym).map_or("", |s| s.module.as_str());
            (r.op.as_str(), r.method_sym.as_str(), r.class_sym.as_str(), class_mod)
        }).collect();
        desigs.sort_unstable();
        let mut bytes = Vec::new();
        for (op, m, c, cm) in desigs {
            for s in [op, m, c, cm] { field(&mut bytes, s.as_bytes()); }
        }
        digest(&bytes)
    };

    let mut laws_bytes = Vec::new();
    let mut by_table: BTreeMap<&str, Vec<&RegistryRow>> = BTreeMap::new();
    for row in &delta.entries {
        by_table.entry(row.table.as_str()).or_default().push(row);
        if registry::LAWS.contains(&row.table.as_str()) || matches!(row.table.as_str(), "tactic" | "omega") {
            let sym = numbered.get(row.decl_id as usize).ok_or_else(|| invalid("registry slot"))?;
            for s in [&row.table, &row.head, &sym.module, &sym.name] { field(&mut laws_bytes, s.as_bytes()); }
            laws_bytes.extend(row.priority.to_le_bytes());
            laws_bytes.extend(row.payload_hash);
        }
    }
    let laws_hash = if laws_bytes.is_empty() { [0; 32] } else { digest(&laws_bytes) };

    let runs_hash = if unit.runs.is_empty() {
        [0; 32]
    } else {
        let mut runs: Vec<_> = unit.runs.iter().collect();
        runs.sort_unstable();
        let mut bytes = Vec::new();
        for (sym_name, tactics) in runs {
            field(&mut bytes, sym_name.as_bytes());
            bytes.extend((tactics.len() as u32).to_le_bytes());
            for t in tactics { field(&mut bytes, t.as_bytes()); }
        }
        digest(&bytes)
    };

    let mut by_class: BTreeMap<&str, Vec<u8>> = BTreeMap::new();
    let import_count = numbered.len() - rows.len();
    for row in &delta.instances {
        let local = (row.decl_id as usize).checked_sub(import_count).ok_or_else(|| invalid("nonlocal instance"))?;
        let sig = &rows[local];
        let out = by_class.entry(row.class_sym.as_str()).or_default();
        out.extend((row.heads.len() as u32).to_le_bytes());
        for h in &row.heads { field(out, h.as_bytes()); }
        out.extend(row.priority.to_le_bytes());
        out.extend(row.specificity.to_le_bytes());
        field(out, sig.name.as_bytes());
        out.extend(sig.interface);
    }
    let instance_classes: Vec<(String, Hash)> = by_class.into_iter().map(|(c, b)| (c.to_owned(), digest(&b))).collect();

    let mut tables = Vec::with_capacity(by_table.len());
    for (tbl, entries) in by_table {
        let mut bytes = Vec::new();
        for row in entries {
            let sym = numbered.get(row.decl_id as usize).ok_or_else(|| invalid("registry slot"))?;
            for s in [&row.head, &sym.module, &sym.name] { field(&mut bytes, s.as_bytes()); }
            bytes.extend(row.priority.to_le_bytes());
            bytes.extend(row.payload_hash);
        }
        tables.push((tbl.to_owned(), digest(&bytes)));
    }

    let mut outline_bytes = Vec::with_capacity(256);
    field(&mut outline_bytes, name.as_bytes());
    outline_bytes.extend(filters_hash);
    outline_bytes.extend((unit.private.len() as u32).to_le_bytes());
    for p in &unit.private { field(&mut outline_bytes, p.as_bytes()); }
    outline_bytes.extend(registry_hash);
    outline_bytes.push(phase);
    outline_bytes.extend(runs_hash);
    outline_bytes.extend(digest(reads_stamp));
    outline_bytes.extend((targets.len() as u32).to_le_bytes());
    for (k, h) in targets {
        field(&mut outline_bytes, k.as_bytes());
        outline_bytes.extend(h);
    }
    let mut proofs_bytes = Vec::with_capacity(rows.len() * 33);
    let mut own_rows = Vec::with_capacity(rows.len());
    outline_bytes.extend((rows.len() as u32).to_le_bytes());
    for row in rows {
        field(&mut outline_bytes, row.name.as_bytes());
        outline_bytes.extend(row.interface);
        outline_bytes.push(((row.axiom as u8) << 2) | ((row.reducible() as u8) << 1) | (row.module_opaque as u8));
        proofs_bytes.push(row.proof.is_some().into());
        proofs_bytes.extend(row.proof.unwrap_or_default());
        own_rows.push((row.name.clone(), row.interface, unit.private.contains(&row.name)));
    }

    let own = receipt::OwnSurface {
        own_outline: digest(&outline_bytes),
        own_proofs: digest(&proofs_bytes),
        filters_hash,
        has_facade,
        phase,
        dependencies: dependencies.to_vec(),
        rows: own_rows,
        helpers_hash,
        designations_hash,
        laws_hash,
        runs_hash,
        instance_classes,
        tables,
    };

    let skip = eligible.then(|| {
        let mut loaded_mods_set: BTreeSet<&str> = BTreeSet::new();
        for sym in &numbered[..import_count] {
            if sym.module == "#tactics" { continue }
            loaded_mods_set.insert(sym.module.as_str());
        }
        let loaded_mods: Vec<String> = loaded_mods_set.into_iter().map(str::to_owned).collect();
        let loaded_bloom = receipt::bloom_build_pairs(
            numbered[..import_count].iter()
                .filter(|s| s.module != "#tactics")
                .map(|s| (s.module.as_str(), s.name.as_str())),
        );
        let mut asked_has_member = false;
        let asked_bloom = receipt::bloom_build(asked.inspect(|s| {
            if s.starts_with(heather_elab_v2_arena::MEMBER) {
                asked_has_member = true;
            }
        }));
        let mut reads_classes: BTreeSet<String> = registry_reads.classes.iter().cloned().collect();
        let mut reads_tables: BTreeSet<String> = registry_reads.tables.iter().cloned().collect();
        if let Some(tr) = test_reads {
            reads_classes.extend(tr.classes.iter().cloned());
            reads_tables.extend(tr.tables.iter().cloned());
        }
        let (age_mods, age_pairs, brings_dst) =
            imports.skip_dep_mods_from(reads_age.0, reads_age.1, test_age);
        let has_glob_export = unit.filters.iter().any(|f| f.export && f.selection.is_none());
        let glob_bloom = if has_glob_export {
            receipt::bloom_build(visible.iter().filter(|s| !s.name.starts_with(['#', '$'])).map(|s| s.name.as_str()))
        } else {
            Vec::new()
        };
        receipt::SkipInfo {
            loaded_mods,
            loaded_bloom,
            asked_bloom,
            asked_has_member,
            reads_classes: reads_classes.into_iter().collect(),
            reads_tables: reads_tables.into_iter().collect(),
            age_mods,
            age_pairs,
            brings_dst,
            selection_names: selection_names.to_vec(),
            glob_bloom,
        }
    });

    Ok((own, skip))
}

fn relearn(learned: &Learned, mut term: impl FnMut(&Expr) -> Result<Expr>) -> Result<Learned> {
    let defaults = learned.defaults.iter().map(|(i, d)| Ok((*i, match d {
        LeftOut::Value(x) => LeftOut::Value(term(x)?),
        LeftOut::Tactic(name) => LeftOut::Tactic(name.clone()),
    }))).collect::<Result<_>>()?;
    Ok(Learned { params: learned.params.clone(), defaults })
}

fn learned_hash(learned: &Learned, slots: &[Symbol], arity: u16) -> Result<Hash> {
    let mut bytes = params_bytes(&learned.params);
    for (i, default) in &learned.defaults {
        bytes.extend(i.to_le_bytes());
        match default {
            LeftOut::Value(x) => { bytes.push(0); bytes.extend(term_hash(x, slots, arity)?); }
            LeftOut::Tactic(name) => { bytes.push(1); field(&mut bytes, name.as_bytes()); }
        }
    }
    Ok(digest(&bytes))
}

fn params_bytes(params: &[(s::Mode, String)]) -> Vec<u8> {
    let mut bytes = (params.len() as u32).to_le_bytes().to_vec();
    for (mode, name) in params {
        bytes.push(*mode as u8);
        field(&mut bytes, name.as_bytes());
    }
    bytes
}

fn write_learned(header: &mut Vec<u8>, all: &BTreeMap<usize, Learned>, arities: &[u16]) -> Result<()> {
    header.extend((all.len() as u32).to_le_bytes());
    for (&row, learned) in all {
        let &univ_params = arities.get(row).ok_or_else(|| invalid("unsupported declaration"))?;
        header.extend((row as u32).to_le_bytes());
        header.extend(params_bytes(&learned.params));
        header.extend((learned.defaults.len() as u32).to_le_bytes());
        for (i, default) in &learned.defaults {
            header.extend(u32::from(*i).to_le_bytes());
            match default {
                LeftOut::Value(x) => {
                    header.push(0);
                    field(header, &wire::encode(&[Decl::Axiom { univ_params, ty: x.clone() }]).map_err(invalid)?);
                }
                LeftOut::Tactic(name) => { header.push(1); field(header, name.as_bytes()); }
            }
        }
    }
    Ok(())
}

pub(super) fn write_warnings(header: &mut Vec<u8>, all: &[Warning]) {
    header.extend((all.len() as u32).to_le_bytes());
    for w in all {
        header.push(w.wrong as u8);
        for span in [w.head, w.name, w.brackets] { header.extend([span.start, span.end].iter().flat_map(|n| n.to_le_bytes())); }
    }
}

pub(super) fn read_warnings(data: &mut &[u8]) -> Result<Vec<Warning>> {
    let span = |data: &mut &[u8]| Ok::<_, io::Error>(s::Span { start: number(data)?, end: number(data)? });
    (0..number(data)?).map(|_| {
        let wrong = Wrong::ALL.get(usize::from(take(data, 1)?[0])).copied().ok_or_else(|| invalid("warning"))?;
        Ok(Warning { wrong, head: span(data)?, name: span(data)?, brackets: span(data)? })
    }).collect()
}

fn read_learned(data: &mut &[u8]) -> Result<BTreeMap<usize, Learned>> {
    let mut all = BTreeMap::new();
    for _ in 0..number(data)? {
        let row = number(data)? as usize;
        let mut learned = Learned::default();
        for _ in 0..number(data)? {
            // The modes that a call can meet.
            let mode = match take(data, 1)?[0] {
                x if x == s::Mode::Explicit as u8 => s::Mode::Explicit,
                x if x == s::Mode::Implicit as u8 => s::Mode::Implicit,
                x if x == s::Mode::Inst as u8 => s::Mode::Inst,
                _ => return Err(invalid("parameter mode")),
            };
            learned.params.push((mode, string(data)?));
        }
        for _ in 0..number(data)? {
            let i = u16::try_from(number(data)?).map_err(invalid)?;
            let value = take(data, 1)?[0] == 0;
            let default = if value {
                let Decl::Axiom { ty, .. } = decode_one(bytes(data)?)? else { return Err(invalid("default")) };
                LeftOut::Value(ty)
            } else { LeftOut::Tactic(string(data)?) };
            learned.defaults.push((i, default));
        }
        if all.insert(row, learned).is_some() { return Err(invalid("repeated row")) }
    }
    Ok(all)
}

/// Remap learned defaults and registry delta entries to the module's compacted
/// slot numbering, returning the import-slot lookup map for on-the-fly encoding.
fn compact_metadata(compiled: &mut Compiled, imports: usize) -> Result<HashMap<u32, u32>> {
    let places: HashMap<_, _> = compiled.touched.iter().zip(0..).map(|(&slot, i)| (slot as u32, i)).collect();
    let (first, count) = (imports as u32, places.len() as u32);
    let mut place = |id: u32| if id >= first { Ok(id - first + count) } else { places.get(&id).copied().ok_or(k::Error::Unknown(id)) };
    let old_learned = std::mem::take(&mut compiled.learned);
    let mut memo = HashMap::default();
    let mut new_learned = BTreeMap::new();
    for (&row, learned) in &old_learned {
        new_learned.insert(row, relearn(learned, |e| remap_with(e, &mut memo, &mut place))?);
    }
    drop(memo);
    compiled.learned = new_learned;
    let ids = compiled.delta.entries.iter_mut().map(|r| &mut r.decl_id).chain(compiled.delta.instances.iter_mut().map(|r| &mut r.decl_id));
    for id in ids { *id = place(*id).map_err(invalid)?; }
    Ok(places)
}

fn build_segment_meta(
    unit: &Unit<'_>,
    rows: &[Signature],
    own_syms: &[Symbol],
    blocks: &BTreeMap<usize, Decl>,
    init_phase: u8,
    instance_binders: Box<[InstBinderSlot]>,
) -> SegmentMeta {
    let widths: Box<[u16]> = unit.widths.iter().map(|&w| u16::try_from(w).unwrap_or(u16::MAX)).collect();
    let runs: Box<[(String, Box<[String]>)]> = unit.runs.iter()
        .map(|(h, ts)| ((*h).to_owned(), ts.clone().into_boxed_slice()))
        .collect();
    build_segment_meta_from_parts(&widths, runs, rows, own_syms, blocks, init_phase, instance_binders)
}

fn build_segment_meta_from_parts(
    widths: &[u16],
    runs: Box<[(String, Box<[String]>)]>,
    rows: &[Signature],
    own_syms: &[Symbol],
    blocks: &BTreeMap<usize, Decl>,
    init_phase: u8,
    instance_binders: Box<[InstBinderSlot]>,
) -> SegmentMeta {
    let has_helpers = own_syms.iter().any(|s| s.is_helper());
    let mut phase_parts = Vec::new();
    let mut cur_phase = init_phase;
    let mut row = 0usize;
    let mut first_root = 0usize;
    let mut start_row = 0usize;
    for (root, &w16) in widths.iter().enumerate() {
        let width = usize::from(w16);
        let mut new_phase = cur_phase;
        let before = row;
        while width != 0 && own_syms[row].is_helper() {
            new_phase = new_phase.max(own_syms[row].phase());
            row += 1;
        }
        if new_phase != cur_phase {
            if first_root != root {
                phase_parts.push(PhasePart { roots: first_root..root, rows: start_row..before, phase: cur_phase });
            }
            first_root = root;
            start_row = before;
            cur_phase = new_phase;
        }
        let mut seen = 0usize;
        while seen < width {
            if !own_syms[row].is_lifted() { seen += 1; }
            row += 1;
        }
    }
    phase_parts.push(PhasePart { roots: first_root..widths.len(), rows: start_row..row, phase: cur_phase });

    let mut row_groups = Vec::new();
    if !has_helpers {
        row_groups.reserve(rows.len());
        let mut local = 0usize;
        for (root, &w16) in widths.iter().enumerate() {
            let width = usize::from(w16);
            if width == 0 { continue }
            let group_start = local;
            let mut seen = 0usize;
            while seen < width {
                if !own_syms[local].is_lifted() { seen += 1; }
                local += 1;
            }
            let group_width = (local - group_start) as u32;
            for _ in group_start..local {
                row_groups.push((root as u32, group_start as u32, group_width));
            }
        }
    }

    let mut nominal_heads = Vec::with_capacity(blocks.len());
    let mut reducible_seen = HashSet::default();
    let mut reducible_heads = Vec::new();
    let mut reducible_class_aliases = Vec::new();
    for (i, (sig, &sym)) in rows.iter().zip(own_syms).enumerate() {
        if blocks.contains_key(&i) {
            nominal_heads.push((sym.text(), sym));
        } else if sig.reducible() {
            if reducible_seen.insert(sym.text()) {
                reducible_heads.push(sym.text());
            }
            if sig.may_be_class_alias {
                reducible_class_aliases.push(sym);
            }
        }
    }

    SegmentMeta {
        init_phase,
        has_helpers,
        phase_parts: phase_parts.into_boxed_slice(),
        widths: widths.into(),
        runs,
        row_groups: row_groups.into_boxed_slice(),
        nominal_heads: nominal_heads.into_boxed_slice(),
        reducible_heads: reducible_heads.into_boxed_slice(),
        reducible_class_aliases: reducible_class_aliases.into_boxed_slice(),
        instance_binders,
    }
}

/// Eagerly capture process-local `VerifiedImport` and support verification
/// snapshots for a freshly checked module's own declarations before `Module`
/// is dropped, so even the first downstream importer skips wire decoding,
/// `FactTable` lookup, WHNF head/parent key computation, and `Speller::write`.
#[allow(clippy::type_complexity)]
fn capture_own_verified(
    module: &Module,
    schema: &[Row],
    private: &BTreeSet<String>,
    content_hashes: &[Hash],
    contents: &Contents<'_>,
    places: &HashMap<u32, u32>,
) -> (Vec<Option<VerifiedImport>>, Vec<Option<Box<[Hash]>>>) {
    let (first, count) = (contents.names.len() as u32, places.len() as u32);
    let mut verified: Vec<Option<VerifiedImport>> = (0..schema.len()).map(|_| None).collect();
    let mut support: Vec<Option<Box<[Hash]>>> = (0..schema.len()).map(|_| None).collect();
    let map_slot = |cid: u32| -> Option<u32> {
        if cid >= first { Some(cid - first + count) } else { places.get(&cid).copied() }
    };
    let hash_at = |cid: u32| -> Option<Hash> {
        let c = cid as usize;
        if cid < first { contents.hash_opt(c) } else { content_hashes.get(c - first as usize).copied() }
    };
    let map_dep = |cid: u32| -> Option<(u32, Hash)> {
        Some((map_slot(cid)?, hash_at(cid)?))
    };
    let mut i = 0;
    while i < schema.len() {
        let (ref row_name, tag, _) = schema[i];
        let width = 1 + schema[i + 1..].iter().take_while(|row| row.1 == nominal::GENERATED).count();
        let slot = first + i as u32;
        if row_name.starts_with('#') {
            if row_name == "#nat/0"
                && i + 60 <= schema.len()
                && schema[i..i + 60].iter().all(|r| r.0.starts_with("#nat/"))
            {
                support[i] = Some(Box::new([]));
            } else if row_name == "#acc/0"
                && i + 7 <= schema.len()
                && schema[i..i + 7].iter().all(|r| r.0.starts_with("#acc/"))
                && let Some(ops) = module.operations()
            {
                let nb = ops[0];
                if let Some(hashes) = (0..60u32).map(|k| hash_at(nb + k)).collect::<Option<Box<[Hash]>>>() {
                    support[i] = Some(hashes);
                }
            }
            i += width;
            continue;
        }
        if tag == MODULE_OPAQUE || private.contains(row_name) || row_name.contains("#proof/") {
            i += width;
            continue;
        }
        if matches!(tag, nominal::IND | nominal::COIND) {
            if let Some((entry, raw_deps, raw_parents)) = module.capture_verified_block(slot, width)
                && let Some(deps) = raw_deps.into_iter().map(map_dep).collect::<Option<Box<[_]>>>()
            {
                let parent_keys = raw_parents.and_then(|p| p.remap(&mut |cid| map_slot(cid)));
                verified[i] = Some(VerifiedImport {
                    entry,
                    deps,
                    head_keys: None,
                    parent_keys,
                    calling: OnceLock::new(),
                });
            }
        } else if matches!(tag, 0..=2)
            && width == 1
            && let Some((entry, raw_deps, raw_heads)) = module.capture_verified_own_term(slot, tag == 2)
            && let Some(deps) = raw_deps.into_iter().map(map_dep).collect::<Option<Box<[_]>>>()
        {
            let head_keys = raw_heads.and_then(|h| h.remap(&mut |cid| map_slot(cid)));
            verified[i] = Some(VerifiedImport {
                entry,
                deps,
                head_keys,
                parent_keys: None,
                calling: OnceLock::new(),
            });
        }
        i += width;
    }
    (verified, support)
}

fn helper_flags_pairs(rows: &[(String, u8)]) -> impl Iterator<Item = u16> + '_ {
    rows.iter().scan(0, |flags, (name, _)| {
        *flags |= match name.as_str() {
            "#nat/0" => 1,
            "#acc/0" => 2,
            _ => 0,
        };
        Some(*flags)
    })
}

/// Fast `O(|own_rows| + |direct_imports|)` segment opener for Case-A settled
/// modules whose [`Receipt`] stamp already matched `KEY`, source text hash, and
/// direct dependency offers. Verifies hot pack slice checksum, cold pack bounds,
/// `header_hash`, `segment_key`, inline `RegistryDelta` digest, row tags/flags/layout,
/// and `exported_rows_hash`. Any mismatch returns `Err` so the caller falls back
/// cleanly to full `build_one`.
pub(super) fn open_settled(
    pack: &Arc<pack::PackStore>,
    name: &str,
    source: &str,
    imports: &[String],
    pin: &receipt::SettledPin,
    done: &impl Finished,
) -> Result<Segment> {
    let _reading = trace::phase("read cache");
    let try_slot = |slot: u8| -> Result<Segment> {
        let pack_entry = pack.lookup(pin.segment_key, slot).ok_or_else(|| invalid("cache miss"))?;
        let (hot_file, bytes) = pack.read_hot(&pack_entry)?;
        if pack_entry.cold_len > 0 {
            let cold_end = pack_entry.cold_off.checked_add(u64::from(pack_entry.cold_len))
                .ok_or_else(|| invalid("cold bounds"))?;
            pack.check_cold_bounds(pack_entry.cold_pack, cold_end)?;
        }
        let db = store::Segment::open(&bytes).map_err(invalid)?;
        let header_entry = db.get(0).ok_or_else(|| invalid("module header"))?;
        if header_entry.kind != MODULE || header_entry.flags != 0 {
            return Err(invalid("module header"));
        }
        let raw_header = header_entry.interface().map_err(invalid)?;
        if digest(raw_header) != pin.header_hash {
            return Err(invalid("module header hash"));
        }
        let (actual, mut data, delta_body, delta_ref) = module_header(&db)?;
        if actual != pin.segment_key {
            return Err(invalid("module header"));
        }
        let delta_location = delta_ref.map(|r| BodyLoc::Hot {
            file: Arc::clone(&hot_file),
            offset: pack_entry.hot_off + u64::from(r.offset()),
            len: r.len(),
            checksum: r.checksum(),
        });
        let mut imported_set = Symbols::new();
        let mut direct_deps = Vec::with_capacity(imports.len());
        for dep in imports {
            let dseg = &done[dep.as_str()];
            imported_set.add(&dseg.all_set);
            direct_deps.push(Arc::clone(&dseg.settled_node));
        }
        let registry_hash = hash(&mut data)?;
        let loaded_codes = seen::Record::read_loaded_only(&mut data)?;
        let loaded_len = loaded_codes.len();
        let mut numbered = Vec::with_capacity(loaded_len + pin.rows.len());
        {
            let table = Symbol::read_table();
            for code in loaded_codes {
                let sym = table.by_code(code).ok_or_else(|| invalid("missing loaded symbol"))?;
                if !imported_set.contains(&sym) {
                    return Err(invalid("loaded symbol outside imports"));
                }
                numbered.push(sym);
            }
        }
        for (rname, _) in &pin.rows {
            numbered.push(symbol(name, rname));
        }
        let registry_reads = read_reads_fast(&mut data)?;
        if pin.has_test_reads {
            let _ = read_reads_fast(&mut data)?;
        }
        let delta = decode_inline_delta(delta_body, registry_hash)?;
        for row in &delta.instances {
            if !(loaded_len..numbered.len()).contains(&(row.decl_id as usize)) {
                return Err(invalid("registry slot"));
            }
        }
        for row in &delta.entries {
            if (row.decl_id as usize) >= numbered.len() {
                return Err(invalid("registry slot"));
            }
        }
        let learned = read_learned(&mut data)?;
        let warnings = read_warnings(&mut data)?;
        if heather_elab_v2_arena::strict() && !warnings.is_empty() {
            return Err(invalid("checked for `scripts/respell`"));
        }
        if db.len() != pin.rows.len() + 1 {
            return Err(invalid("row count"));
        }

        let instance_ids: BTreeSet<_> = delta.instances.iter().map(|r| r.decl_id as usize).collect();
        let mut exported_rows = Sha256::new();
        let mut rows = Vec::with_capacity(pin.rows.len());
        let mut row_tags = Vec::with_capacity(pin.rows.len());
        let mut signatures = Vec::new();
        let mut blocks = BTreeMap::new();
        let mut block_end = 0;
        let mut bodies = Vec::with_capacity(pin.rows.len());

        for (i, ((rname, tag), flags)) in pin.rows.iter().zip(helper_flags_pairs(&pin.rows)).enumerate() {
            let entry = db.get(i + 1).unwrap();
            let mut rdata = entry.interface().map_err(invalid)?;
            if entry.kind != u16::from(*tag) || (entry.flags & !(CLASS_ALIAS_FLAG | COLD_BODY_FLAG)) != flags {
                return Err(invalid("frontend facts"));
            }
            let facts = hash(&mut rdata)?;
            let may_be_class_alias = (entry.flags & CLASS_ALIAS_FLAG) != 0;
            let is_cold = (entry.flags & COLD_BODY_FLAG) != 0;
            if !matches!(*tag, 0 | 1 | 2 | MODULE_OPAQUE | nominal::IND | nominal::COIND | nominal::GENERATED) {
                return Err(invalid("declaration kind"));
            }
            let has_body = matches!(*tag, 1 | 2 | MODULE_OPAQUE);
            let location = if is_cold {
                if !matches!(*tag, 2 | MODULE_OPAQUE) { return Err(invalid("body presence")) }
                let (rel_off, len, checksum) = decode_cold_stub(entry.body().map_err(invalid)?)?;
                let end = u64::from(rel_off).checked_add(u64::from(len)).ok_or_else(|| invalid("cold body bounds"))?;
                if len == 0 || pack_entry.cold_pack == 0 || end > u64::from(pack_entry.cold_len) {
                    return Err(invalid("cold body bounds"));
                }
                Some(BodyLoc::Cold {
                    store: Arc::clone(pack),
                    pack_id: pack_entry.cold_pack,
                    offset: pack_entry.cold_off + u64::from(rel_off),
                    len,
                    checksum,
                })
            } else {
                let body_ref = entry.body_ref().map_err(invalid)?;
                if body_ref.is_some() != has_body { return Err(invalid("body presence")) }
                body_ref.map(|r| BodyLoc::Hot {
                    file: Arc::clone(&hot_file),
                    offset: pack_entry.hot_off + u64::from(r.offset()),
                    len: r.len(),
                    checksum: r.checksum(),
                })
            };
            let content = hash(&mut rdata)?;
            let value = if has_body { hash(&mut rdata)? } else { [0; 32] };
            if (i < block_end) != (*tag == nominal::GENERATED) {
                return Err(invalid("block width"));
            }
            let (univ_params, ty_cell) = if matches!(*tag, nominal::IND | nominal::COIND) {
                let mut envelope = wire::decode(rdata).map_err(invalid)?;
                let block = envelope.pop().ok_or_else(|| invalid("missing block"))?;
                let (kind, width) = nominal::layout(&block).ok_or_else(|| invalid("block"))?;
                if kind != *tag || width == 0 || width > pin.rows.len() - i {
                    return Err(invalid("block layout"));
                }
                block_end = i + width;
                blocks.insert(i, block);
                if envelope.len() != 1 { return Err(invalid("signature count")) }
                let Decl::Axiom { ty, univ_params } = envelope.pop().unwrap()
                    else { return Err(invalid("signature")) };
                (univ_params, OnceLock::from(ty))
            } else {
                (k1_arena::parse_axiom_wire_arity(rdata).map_err(invalid)?, OnceLock::new())
            };
            let learned_by = learned.get(&i).map(|l| learned_hash(l, &numbered, univ_params)).transpose()?;
            let mut iface_hash = Sha256::new();
            iface_hash.update(&facts[..]);
            iface_hash.update(&content);
            if let Some(l) = &learned_by { iface_hash.update(l); }
            let interface = iface_hash.finish();
            if !instance_ids.contains(&(loaded_len + i)) {
                exported_rows.update(&(rname.len() as u64).to_le_bytes());
                exported_rows.update(rname.as_bytes());
                exported_rows.update(&interface);
            }
            rows.push(Signature {
                name: rname.clone(),
                univ_params,
                content,
                interface,
                unfolding: (*tag == 1).then_some(value),
                proof: matches!(*tag, 2 | MODULE_OPAQUE).then_some(value),
                module_opaque: *tag == MODULE_OPAQUE,
                axiom: *tag == 0,
                may_be_class_alias,
            });
            row_tags.push(*tag);
            let start = signatures.len();
            signatures.extend_from_slice(rdata);
            let signature = start..signatures.len();
            bodies.push(Body {
                location,
                signature,
                ty: ty_cell,
                decoded: OnceLock::new(),
                bytes: OnceLock::new(),
                constants: Default::default(),
                written: OnceLock::new(),
                verified: OnceLock::new(),
                support_verified: OnceLock::new(),
            });
        }

        if exported_rows.finish() != pin.exported_rows_hash {
            return Err(invalid("exported rows hash"));
        }

        let own_syms = &numbered[loaded_len..];
        let instance_binders: Box<[_]> = (0..delta.instances.len()).map(|_| OnceLock::new()).collect();
        let widths: Box<[u16]> = pin.widths.clone().into_boxed_slice();
        let runs: Box<[(String, Box<[String]>)]> = pin.runs.iter()
            .map(|(h, ts)| (h.clone(), ts.clone().into_boxed_slice()))
            .collect();
        let meta = build_segment_meta_from_parts(
            &widths, runs, &rows, own_syms, &blocks, pin.import_phase, instance_binders,
        );

        let mut all_set = imported_set.clone();
        all_set.extend(own_syms.iter().copied());

        let (scope, hidden) = if pin.trivial_vis {
            (None, Symbols::new())
        } else if pin.scope_is_none {
            let mut hidden = Symbols::new();
            let table = Symbol::read_table();
            for (rname, _) in &pin.rows {
                if !rname.starts_with(['#', '$']) {
                    for &s in table.named(rname) {
                        if imported_set.contains(&s) {
                            hidden.insert(s);
                        }
                    }
                }
            }
            drop(table);
            for p in &pin.private {
                hidden.insert(symbol(name, p));
            }
            (None, hidden)
        } else {
            let filters: std::borrow::Cow<'_, [Filter]> = if pin.filters.is_empty() && !imports.is_empty() {
                std::borrow::Cow::Owned(vec![Filter { export: false, selection: None }; imports.len()])
            } else {
                std::borrow::Cow::Borrowed(&pin.filters)
            };
            super::visibility_settled(name, imports, &filters, &pin.rows, &pin.private, done, &imported_set)?
        };

        let settled_node = SettledNode::new(
            name.to_owned(),
            direct_deps.into_boxed_slice(),
            None,
            own_syms.to_vec().into_boxed_slice(),
            numbered.clone().into_boxed_slice(),
            meta.has_helpers,
            meta.phase_parts.clone(),
            Arc::new(delta.clone()),
        );
        let registry_view = LazyRegistryView::deferred(Arc::clone(&settled_node));

        Ok(Segment {
            name: name.into(),
            private: pin.private.clone(),
            hydrated: 0,
            restarts: 0,
            source: source.into(),
            key: pin.segment_key,
            header_hash: pin.header_hash,
            exported_rows_hash: pin.exported_rows_hash,
            has_test_reads: pin.has_test_reads,
            seen_ok: true,
            row_tags: row_tags.into_boxed_slice(),
            pack: Arc::clone(pack),
            hot_file,
            hot_off: pack_entry.hot_off,
            hot_len: pack_entry.hot_len,
            cold_pack: pack_entry.cold_pack,
            cold_off: pack_entry.cold_off,
            cold_len: pack_entry.cold_len,
            registry_hash,
            delta_location,
            registry_delta: delta,
            registry_reads,
            registry_view,
            settled_node,
            imports: imports.to_vec(),
            slots: numbered,
            slot_index: OnceLock::new(),
            imported_set,
            all_set,
            visible_cell: OnceLock::new(),
            cached_slots: OnceLock::new(),
            prepared_index: OnceLock::new(),
            hidden,
            scope,
            public: OnceLock::new(),
            rests: OnceLock::new(),
            numbers: OnceLock::new(),
            rows,
            blocks,
            learned,
            warnings,
            interface: pin.interface,
            signatures,
            bodies,
            meta,
            own: None,
            skip: None,
        })
    };
    try_slot(0).or_else(|_| try_slot(1))
}

/// `context` is all that the module depends on whatever it asks for, and `forwarded` what
/// its imports offer. With `whole`, it depends on all of that plus `whole_behind`.
#[allow(clippy::type_complexity)]
pub(super) fn materialize(pack: &Arc<pack::PackStore>, name: &str, unit: &Unit<'_>,
    (context, forwarded, whole_behind, whole, test_context, check_tests, need_receipt_meta): (Vec<u8>, Vec<u8>, Vec<u8>, bool, Option<(Vec<u8>, bool)>, bool, bool),
    (contents, slot_ids, scope, hidden, imported_set, direct_deps, selection_names): (&Contents<'_>, Arc<Slots>, Option<Symbols>, Symbols, Symbols, Box<[Arc<SettledNode>]>, Vec<String>),
    (dependencies, imports, targets, import_phase): (Vec<String>, registry_cache::Imports, BTreeMap<String, Hash>, u8),
    compile: impl FnOnce(&[Symbol], &Arc<Slots>, Option<&Symbols>, &Arc<RegistryView>, bool) -> Result<(Compiled, Module)>)
    -> Result<(Segment, bool, bool)>
{
    let slots = contents.names;
    let reading = trace::phase("read cache");
    let seen = Seen::new(contents, Arc::clone(&slot_ids), scope.as_ref(), &imports.view);
    // Local names are already bound by the non-test token hash. The visible interface
    // never depends on `test theorem`s so importers' keys and `Offer` stay identical.
    let mut visible = Sha256::new();
    visible.update(&context);
    let mut input_notest = visible.clone();
    if whole {
        input_notest.update(&forwarded);
        input_notest.update(&whole_behind);
    }
    input_notest.update(&unit.tokens);
    let key_notest = input_notest.finish();
    let whole_with_tests = test_context.as_ref().is_some_and(|t| t.1);
    let withtest = test_context.map(|(extra, whole_with_tests)| {
        let mut input = visible.clone();
        if whole || whole_with_tests {
            input.update(&forwarded);
            input.update(&whole_behind);
        }
        input.update(&unit.tokens);
        input.update(b"with-tests/v1");
        input.update(&extra);
        input.finish()
    });
    visible.update(&forwarded);
    drop((context, forwarded, whole_behind));
    // What a data type is, by the names in it.
    let target = |of: &str, own: Option<Hash>| targets.get(of).copied().or(own).ok_or_else(|| invalid("missing derivation target"));
    let verify_derives = |rows: &[Signature], delta: &RegistryDelta, numbered: &[Symbol]| -> Result<()> {
        for req in &unit.derives {
            let expected = target(&req.target, rows.iter().find(|row| row.name == req.target).map(|row| row.content))?;
            let generated = req.name();
            let table = format!("derive::{}", req.kind);
            if !delta.entries.iter().any(|r| r.table == table && r.head == req.target
                && r.payload_hash == expected && numbered.get(r.decl_id as usize)
                    .is_some_and(|sym| sym.name == generated && sym.module == name))
            { return Err(invalid("stale derivation")) }
        }
        Ok(())
    };
    let open = |pack_entry: pack::PackEntry, key: Hash, has_test_reads: bool| -> Result<_> {
        let (hot_file, bytes) = pack.read_hot(&pack_entry)?;
        if pack_entry.cold_len > 0 {
            let cold_end = pack_entry.cold_off.checked_add(u64::from(pack_entry.cold_len))
                .ok_or_else(|| invalid("cold bounds"))?;
            pack.check_cold_bounds(pack_entry.cold_pack, cold_end)?;
        }
        let db = store::Segment::open(&bytes).map_err(invalid)?;
        let header_hash = digest(db.get(0).ok_or_else(|| invalid("module header"))?.interface().map_err(invalid)?);
        let (actual, mut data, delta_body, delta_ref) = module_header(&db)?;
        if actual != key { return Err(invalid("module header")) }
        let delta_location = delta_ref.map(|r| BodyLoc::Hot {
            file: Arc::clone(&hot_file),
            offset: pack_entry.hot_off + u64::from(r.offset()),
            len: r.len(),
            checksum: r.checksum(),
        });
        let registry_hash = hash(&mut data)?;
        let record = seen::Record::read(&mut data)?;
        let loaded = seen.again(&record)?;
        let (registry_reads, _local_hyps, reads_stamp, reads_age) = read_reads(&mut data, &imports, &loaded)?;
        let (test_reads, test_age) = if has_test_reads {
            let (tr, _, _, ta) = read_reads(&mut data, &imports, &loaded)?;
            (Some(tr), Some(ta))
        } else {
            (None, None)
        };
        let delta = decode_inline_delta(delta_body, registry_hash)?;
        let learned = read_learned(&mut data)?;
        let warnings = read_warnings(&mut data)?;
        if heather_elab_v2_arena::strict() && !warnings.is_empty() { return Err(invalid("checked for `scripts/respell`")) }
        let (schema, all) = expand(unit, data, name, slots)?;
        let mut numbered: Vec<_> = loaded.iter().map(|&slot| slots[slot as usize]).collect();
        numbered.extend_from_slice(&all[slots.len()..]);
        if db.len() != schema.len() + 1 { return Err(invalid("row count")) }
        for row in &delta.instances {
            if !(loaded.len()..numbered.len()).contains(&(row.decl_id as usize)) {
                return Err(invalid("registry slot"));
            }
        }
        for row in &delta.entries {
            if (row.decl_id as usize) >= numbered.len() {
                return Err(invalid("registry slot"));
            }
        }
        let mut exported = visible.clone();
        exported.update(&reads_stamp);
        let mut exported_rows = Sha256::new();
        let instance_ids: BTreeSet<_> = delta.instances.iter().map(|r| r.decl_id as usize).collect();
        let mut rows = Vec::with_capacity(schema.len());
        let mut row_tags = Vec::with_capacity(schema.len());
        let mut signatures = Vec::new();
        let mut blocks = BTreeMap::new();
        let mut block_end = 0;
        let mut bodies = Vec::with_capacity(schema.len());
        for (i, ((rname, tag, facts), flags)) in schema.iter().zip(helper_flags(&schema)).enumerate() {
            let entry = db.get(i + 1).unwrap();
            let mut data = entry.interface().map_err(invalid)?;
            if entry.kind != u16::from(*tag) || (entry.flags & !(CLASS_ALIAS_FLAG | COLD_BODY_FLAG)) != flags || hash(&mut data)? != *facts {
                return Err(invalid("frontend facts"))
            }
            let may_be_class_alias = (entry.flags & CLASS_ALIAS_FLAG) != 0;
            let is_cold = (entry.flags & COLD_BODY_FLAG) != 0;
            if !matches!(*tag, 0 | 1 | 2 | MODULE_OPAQUE | nominal::IND | nominal::COIND | nominal::GENERATED) {
                return Err(invalid("declaration kind"))
            }
            let has_body = matches!(*tag, 1 | 2 | MODULE_OPAQUE);
            let location = if is_cold {
                if !matches!(*tag, 2 | MODULE_OPAQUE) { return Err(invalid("body presence")) }
                let (rel_off, len, checksum) = decode_cold_stub(entry.body().map_err(invalid)?)?;
                let end = u64::from(rel_off).checked_add(u64::from(len)).ok_or_else(|| invalid("cold body bounds"))?;
                if len == 0 || pack_entry.cold_pack == 0 || end > u64::from(pack_entry.cold_len) {
                    return Err(invalid("cold body bounds"))
                }
                Some(BodyLoc::Cold {
                    store: Arc::clone(pack),
                    pack_id: pack_entry.cold_pack,
                    offset: pack_entry.cold_off + u64::from(rel_off),
                    len,
                    checksum,
                })
            } else {
                let body_ref = entry.body_ref().map_err(invalid)?;
                if body_ref.is_some() != has_body { return Err(invalid("body presence")) }
                body_ref.map(|r| BodyLoc::Hot {
                    file: Arc::clone(&hot_file),
                    offset: pack_entry.hot_off + u64::from(r.offset()),
                    len: r.len(),
                    checksum: r.checksum(),
                })
            };
            let content = hash(&mut data)?;
            let value = if has_body { hash(&mut data)? } else { [0; 32] };
            if (i < block_end) != (*tag == nominal::GENERATED) {
                return Err(invalid("block width"))
            }
            let (univ_params, ty_cell) = if matches!(*tag, nominal::IND | nominal::COIND) {
                let mut envelope = wire::decode(data).map_err(invalid)?;
                let block = envelope.pop().ok_or_else(|| invalid("missing block"))?;
                let (kind, width) = nominal::layout(&block).ok_or_else(|| invalid("block"))?;
                if kind != *tag || width == 0 || width > schema.len() - i {
                    return Err(invalid("block layout"))
                }
                block_end = i + width;
                blocks.insert(i, block);
                if envelope.len() != 1 { return Err(invalid("signature count")) }
                let Decl::Axiom { ty, univ_params } = envelope.pop().unwrap()
                    else { return Err(invalid("signature")) };
                (univ_params, OnceLock::from(ty))
            } else {
                (k1_arena::parse_axiom_wire_arity(data).map_err(invalid)?, OnceLock::new())
            };
            let learned_by = learned.get(&i).map(|l| learned_hash(l, &numbered, univ_params)).transpose()?;
            let mut iface_hash = Sha256::new();
            iface_hash.update(&facts[..]);
            iface_hash.update(&content);
            if let Some(l) = &learned_by { iface_hash.update(l); }
            let interface = iface_hash.finish();
            if !instance_ids.contains(&(loaded.len() + i)) {
                exported.update(&(rname.len() as u64).to_le_bytes());
                exported.update(rname.as_bytes());
                exported.update(&interface);
                exported_rows.update(&(rname.len() as u64).to_le_bytes());
                exported_rows.update(rname.as_bytes());
                exported_rows.update(&interface);
            }
            rows.push(Signature { name: rname.clone(), univ_params, content, interface,
                unfolding: (*tag == 1).then_some(value), proof: matches!(*tag, 2 | MODULE_OPAQUE).then_some(value),
                module_opaque: *tag == MODULE_OPAQUE, axiom: *tag == 0, may_be_class_alias });
            row_tags.push(*tag);
            let start = signatures.len();
            signatures.extend_from_slice(data);
            let signature = start..signatures.len();
            bodies.push(Body { location, signature, ty: ty_cell, decoded: OnceLock::new(), bytes: OnceLock::new(), constants: Default::default(), written: OnceLock::new(), verified: OnceLock::new(), support_verified: OnceLock::new() });
        }
        // Check the inlined registry delta against the actual target, even on a warm hit.
        // The module key also pins the complete source and import interfaces.
        verify_derives(&rows, &delta, &numbered)?;
        let phase = import_phase;
        let instance_binders: Box<[_]> = (0..delta.instances.len()).map(|_| OnceLock::new()).collect();
        let meta = build_segment_meta(unit, &rows, &numbered[loaded.len()..], &blocks, phase, instance_binders);
        let eligible = !whole && (!has_test_reads || !whole_with_tests);
        let (own, skip) = if need_receipt_meta {
            let (own, skip) = build_receipt_meta(
                name, unit, phase, &dependencies, &rows, &numbered, &all, scope.as_ref(),
                registry_hash, &delta, &registry_reads, &reads_stamp, test_reads.as_ref(), reads_age, test_age,
                &imports, &targets, record.asked_strs(),
                eligible, &selection_names,
            )?;
            (Some(own), skip)
        } else {
            (None, None)
        };
        let own_syms = &numbered[loaded.len()..];
        let mut all_set = imported_set.clone();
        all_set.extend(own_syms.iter().copied());
        let deps_arc: Arc<[String]> = dependencies.clone().into();
        let settled_node = SettledNode::new(
            name.to_owned(),
            direct_deps.clone(),
            Some(deps_arc),
            own_syms.to_vec().into_boxed_slice(),
            numbered.clone().into_boxed_slice(),
            meta.has_helpers,
            meta.phase_parts.clone(),
            Arc::new(delta.clone()),
        );
        Ok(Segment { name: name.into(), private: unit.private.clone(), hydrated: 0, restarts: 0, source: unit.source.into(),
            key, header_hash, exported_rows_hash: exported_rows.finish(), has_test_reads, seen_ok: true, row_tags: row_tags.into_boxed_slice(),
            pack: Arc::clone(pack), hot_file, hot_off: pack_entry.hot_off, hot_len: pack_entry.hot_len,
            cold_pack: pack_entry.cold_pack, cold_off: pack_entry.cold_off, cold_len: pack_entry.cold_len,
            registry_hash, delta_location, settled_node,
            imports: unit.imports.clone(), hidden: hidden.clone(), scope: scope.clone(), public: OnceLock::new(), rests: OnceLock::new(), numbers: OnceLock::new(),
            slots: numbered, slot_index: OnceLock::new(), imported_set: imported_set.clone(), all_set, visible_cell: OnceLock::from(all),
            cached_slots: OnceLock::from(CachedSlots(Arc::clone(&slot_ids))), prepared_index: OnceLock::new(),
            rows, blocks, learned, warnings, interface: exported.finish(), signatures,
            bodies, meta, registry_delta: delta, registry_reads, registry_view: LazyRegistryView::ready(Arc::new(RegistryView::default())), own, skip })
    };
    let try_open = |k: Hash, has_test_reads: bool| {
        let one = |slot: u8| {
            let entry = pack.lookup(k, slot).ok_or_else(|| invalid("cache miss"))?;
            open(entry, k, has_test_reads)
        };
        one(0).or_else(|_| one(1))
    };
    let kept = if trace::rechecks(name) {
        Err(invalid("watched"))
    } else if let Some(key_wt) = withtest {
        if check_tests {
            try_open(key_wt, true).map(|seg| (seg, true))
        } else {
            try_open(key_wt, true).map(|seg| (seg, true))
                .or_else(|_| try_open(key_notest, false).map(|seg| (seg, false)))
        }
    } else {
        try_open(key_notest, false).map(|seg| (seg, true))
    };
    if let Ok((mut seg, tests_checked)) = kept {
        seg.registry_view = LazyRegistryView::ready(imports.view);
        return Ok((seg, false, tests_checked))
    }
    drop(reading);
    let (key, has_test_reads, tests_checked) = match withtest {
        Some(k) if check_tests => (k, true, true),
        Some(_) => (key_notest, false, false),
        None => (key_notest, false, true),
    };
    let (mut compiled, module) = compile(slots, &slot_ids, scope.as_ref(), &imports.view, has_test_reads)?;
    let _writing = trace::phase("write cache");
    let (schema, all) = expand(unit, &compiled.layout, name, slots)?;
    let content_hashes = contents.own(&module, &all, &schema)?;
    let (local_roots, remote_doms) = collect_local_hyps_roots(&module, &compiled.roots)?;
    let local_hyps = {
        let arena = module.arena();
        imports.collect_local_hyps_arena(&arena, &local_roots, &remote_doms, &compiled.learned)
    };
    let places = compact_metadata(&mut compiled, slots.len())?;
    let loaded: Vec<_> = compiled.touched.iter().map(|&slot| slot as u32).collect();
    let numbered: Vec<_> = compiled.touched.iter().map(|&slot| slots[slot]).chain(all[slots.len()..].iter().copied()).collect();
    let instance_binders: Box<[_]> = if compiled.delta.instances.is_empty() {
        Box::new([])
    } else {
        let arena = module.arena();
        compiled.delta.instances.iter().map(|row| {
            let extracted = registry_cache::extract_raw_inst_binders_arena(
                &arena, &all, &schema, &compiled.learned, slots.len(), loaded.len(), row,
            );
            OnceLock::from(extracted)
        }).collect()
    };
    let names = names_hash(&numbered);
    let mut learned_bytes = Vec::new();
    write_learned(&mut learned_bytes, &compiled.learned, &compiled.arities)?;
    write_warnings(&mut learned_bytes, &compiled.warnings);
    let (first, count) = (slots.len() as u32, places.len() as u32);
    let mut place = |id: u32| if id >= first { Ok(id - first + count) } else { places.get(&id).copied().ok_or(k::Error::Unknown(id)) };
    let parts = encode_from_arena(&module, &compiled.roots, &names, &schema, &content_hashes, unit, Some(&imports), &mut place)?;
    let (mut eager_verified, mut eager_support) =
        capture_own_verified(&module, &schema, &unit.private, &content_hashes, contents, &places);
    drop(module);
    drop(compiled.roots);
    let mut header = key.to_vec();
    // The elaborator can say what it derived something for only with the numbers of this build.
    for row in compiled.delta.entries.iter_mut().filter(|row| row.table.starts_with("derive::")) {
        row.payload_hash = target(&row.head, schema.iter().position(|own| own.0 == row.head).map(|i| content_hashes[i]))?;
    }
    let (registry_hash, delta_bytes) = encode_delta(&compiled.delta)?;
    header.extend(registry_hash);
    let seen_ok = seen.note(&mut header, &loaded, &compiled.asked);
    if !seen_ok {
        // Whatever is wrong with the record, the module is correct. It's checked again
        // next time, and `scripts/test` looks for this name in the profile.
        let _refused = trace::phase_of("not kept", name);
    }
    let (reads_stamp, reads_age) = reads_header(&mut header, &imports, &compiled.reads, &loaded, Some(&local_hyps));
    let test_age = has_test_reads.then(|| reads_header(&mut header, &imports, &compiled.test_reads, &loaded, None).1);
    header.extend(learned_bytes);
    header.extend(compiled.layout);
    let header_hash = digest(&header);
    let (hot_bytes, cold_bytes, refs, cold_locs) = join_tiered(&header, &delta_bytes, &parts, &schema)?;
    let (pack_entry, hot_file) = pack.append(key, &hot_bytes, &cold_bytes)?;
    drop((hot_bytes, cold_bytes));
    let mut refs = refs.into_iter();
    let delta_location = refs.next().flatten().map(|r| BodyLoc::Hot {
        file: Arc::clone(&hot_file),
        offset: pack_entry.hot_off + u64::from(r.offset()),
        len: r.len(),
        checksum: r.checksum(),
    });

    // Construct the fresh Segment directly from the already-validated in-memory data,
    // avoiding re-reading the segment from disk and re-decoding every signature.
    let mut exported = visible;
    exported.update(&reads_stamp);
    let mut exported_rows = Sha256::new();
    let instance_ids: BTreeSet<_> = compiled.delta.instances.iter().map(|r| r.decl_id as usize).collect();
    let mut rows = Vec::with_capacity(schema.len());
    let mut row_tags = Vec::with_capacity(schema.len());
    let mut signatures = Vec::new();
    let mut blocks = BTreeMap::new();
    let mut bodies = Vec::with_capacity(schema.len());
    for (i, (((row_name, tag, facts), content), ((part, body_ref), cold_loc))) in schema
        .iter()
        .zip(content_hashes)
        .zip(parts.into_iter().zip(refs).zip(cold_locs))
        .enumerate()
    {
        if let Some(block) = part.block {
            blocks.insert(i, block);
        }
        let learned_by = compiled.learned.get(&i).map(|l| learned_hash(l, &numbered, part.univ_params)).transpose()?;
        let mut iface_hash = Sha256::new();
        iface_hash.update(&facts[..]);
        iface_hash.update(&content);
        if let Some(l) = &learned_by { iface_hash.update(l); }
        let interface = iface_hash.finish();
        if !instance_ids.contains(&(loaded.len() + i)) {
            exported.update(&(row_name.len() as u64).to_le_bytes());
            exported.update(row_name.as_bytes());
            exported.update(&interface);
            exported_rows.update(&(row_name.len() as u64).to_le_bytes());
            exported_rows.update(row_name.as_bytes());
            exported_rows.update(&interface);
        }
        rows.push(Signature {
            name: row_name.clone(),
            univ_params: part.univ_params,
            content,
            interface,
            unfolding: (*tag == 1).then_some(part.value),
            proof: matches!(*tag, 2 | MODULE_OPAQUE).then_some(value_or_zero(*tag, part.value)),
            module_opaque: *tag == MODULE_OPAQUE,
            axiom: *tag == 0,
            may_be_class_alias: part.may_be_class_alias,
        });
        row_tags.push(*tag);
        let start = signatures.len();
        signatures.extend_from_slice(&part.interface[part.sig_offset..]);
        let signature = start..signatures.len();
        let location = if let Some((rel_off, len, checksum)) = cold_loc {
            Some(BodyLoc::Cold {
                store: Arc::clone(pack),
                pack_id: pack_entry.cold_pack,
                offset: pack_entry.cold_off + u64::from(rel_off),
                len,
                checksum,
            })
        } else {
            body_ref.map(|r| BodyLoc::Hot {
                file: Arc::clone(&hot_file),
                offset: pack_entry.hot_off + u64::from(r.offset()),
                len: r.len(),
                checksum: r.checksum(),
            })
        };
        // Retain reducible definition bytes in memory so downstream importers in the
        // same build skip disk seeks and body re-decoding; drop opaque proof bytes.
        let cached_bytes = if *tag == 1 { OnceLock::from(part.stored) } else { OnceLock::new() };
        let verified_cell = eager_verified[i].take().map_or_else(OnceLock::new, OnceLock::from);
        let support_cell = eager_support[i].take().map_or_else(OnceLock::new, OnceLock::from);
        bodies.push(Body { location, signature, ty: OnceLock::new(), decoded: OnceLock::new(), bytes: cached_bytes, constants: Default::default(), written: OnceLock::new(), verified: verified_cell, support_verified: support_cell });
    }
    verify_derives(&rows, &compiled.delta, &numbered)?;
    let phase = import_phase;
    let meta = build_segment_meta(unit, &rows, &numbered[loaded.len()..], &blocks, phase, instance_binders);
    let eligible = !whole && (!has_test_reads || !whole_with_tests);
    let (own, skip) = if need_receipt_meta {
        let (own, skip) = build_receipt_meta(
            name, unit, phase, &dependencies, &rows, &numbered, &all, scope.as_ref(),
            registry_hash, &compiled.delta, &compiled.reads, &reads_stamp,
            has_test_reads.then_some(&compiled.test_reads), reads_age, test_age,
            &imports, &targets, compiled.asked.iter().map(Arc::as_ref),
            eligible, &selection_names,
        )?;
        (Some(own), skip)
    } else {
        (None, None)
    };
    let own_syms = &numbered[loaded.len()..];
    let mut all_set = imported_set.clone();
    all_set.extend(own_syms.iter().copied());
    let deps_arc: Arc<[String]> = dependencies.into();
    let settled_node = SettledNode::new(
        name.to_owned(),
        direct_deps,
        Some(deps_arc),
        own_syms.to_vec().into_boxed_slice(),
        numbered.clone().into_boxed_slice(),
        meta.has_helpers,
        meta.phase_parts.clone(),
        Arc::new(compiled.delta.clone()),
    );
    let segment = Segment {
        name: name.into(),
        private: unit.private.clone(),
        hydrated: loaded.len(),
        restarts: compiled.restarts,
        source: unit.source.into(),
        key,
        header_hash,
        exported_rows_hash: exported_rows.finish(),
        has_test_reads,
        seen_ok,
        row_tags: row_tags.into_boxed_slice(),
        pack: Arc::clone(pack),
        hot_file,
        hot_off: pack_entry.hot_off,
        hot_len: pack_entry.hot_len,
        cold_pack: pack_entry.cold_pack,
        cold_off: pack_entry.cold_off,
        cold_len: pack_entry.cold_len,
        registry_hash,
        delta_location,
        settled_node,
        imports: unit.imports.clone(),
        hidden,
        scope,
        public: OnceLock::new(),
        rests: OnceLock::new(),
        numbers: OnceLock::from(names),
        slots: numbered,
        slot_index: OnceLock::new(),
        imported_set,
        all_set,
        visible_cell: OnceLock::from(all),
        cached_slots: OnceLock::from(CachedSlots(slot_ids)),
        prepared_index: OnceLock::new(),
        rows,
        blocks,
        learned: compiled.learned,
        warnings: compiled.warnings,
        interface: exported.finish(),
        signatures,
        bodies,
        meta,
        registry_delta: compiled.delta,
        registry_reads: compiled.reads,
        registry_view: LazyRegistryView::ready(imports.view),
        own,
        skip,
    };
    Ok((segment, true, tests_checked))
}

#[inline]
fn value_or_zero(_tag: u8, v: Hash) -> Hash { v }

/// Checked declarations of a whole project in one slot numbering.
#[derive(Debug, Default)]
pub struct Linked {
    pub decls: Vec<Decl>,
    pub symbols: Vec<Symbol>,
}

impl Linked {
    /// Put a placeholder where these constants need nothing, in types, bodies
    /// or proofs. The numbering stays. A kernel then goes over a fraction of
    /// a library, and still over every proof that the constants rest on.
    pub fn keep(&mut self, roots: impl IntoIterator<Item = u32>) -> Result<()> {
        let mut starts = Vec::with_capacity(self.decls.len());
        let mut next = 0;
        for decl in &self.decls {
            starts.push(next);
            next += nominal::layout(decl).map_or(1, |(_, width)| width as u32);
        }
        let mut pending: Vec<_> = roots.into_iter().collect();
        let mut kept = vec![false; self.decls.len()];
        let mut seen: HashSet<*const Node> = HashSet::default();
        let mut found = BTreeSet::new();
        while let Some(id) = pending.pop() {
            let i = starts.partition_point(|&start| start <= id).checked_sub(1).ok_or_else(|| invalid(id))?;
            if std::mem::replace(&mut kept[i], true) { continue }
            let decl = &self.decls[i];
            found.clear();
            match decl {
                Decl::Def { ty, body, .. } => {
                    collect_constants(ty, &mut seen, &mut found);
                    collect_constants(body, &mut seen, &mut found);
                }
                Decl::Axiom { ty, .. } => collect_constants(ty, &mut seen, &mut found),
                block => nominal::visit_exprs(block, |term| collect_constants(term, &mut seen, &mut found))?,
            }
            pending.extend(&found);
            // A measured function is followed by two theorems that say what it
            // computes. Code generation looks for them there. In a group the
            // name of its equation finds it.
            if matches!(decl, Decl::Def { reducible: true, .. }) {
                pending.extend((starts[i] + 1..=starts[i] + 2).filter(|&id| id < next
                    && self.symbols[id as usize].name.starts_with(&self.symbols[starts[i] as usize].name)))
            }
        }
        let decls = std::mem::take(&mut self.decls);
        for (decl, kept) in decls.into_iter().zip(kept) {
            if kept { self.decls.push(decl); continue }
            let width = nominal::layout(&decl).map_or(1, |(_, width)| width);
            self.decls.extend((0..width).map(|_| Decl::Axiom { univ_params: 0, ty: Node::Nat.expr() }))
        }
        Ok(())
    }
}

struct ReplayRow<'a> {
    module: &'a str,
    owner: &'a Segment,
    row_start: usize,
    block: Option<&'a Decl>,
    rows: &'a [Signature],
    signature: &'a [u8],
    body: Option<&'a [u8]>,
    slots: &'a Arc<[u32]>,
    identity: bool,
}

impl ReplayRow<'_> {
    fn link(&self, ty: &Expr) -> Result<Expr> {
        if self.identity { return Ok(ty.clone()) }
        remap(ty, |id| self.slots.get(id as usize).copied().ok_or(k::Error::Unknown(id)))
    }

    // Local proofs were checked with module-local unfoldings available.
    fn decl(&self) -> Result<Decl> {
        if let Some(block) = self.block { return Ok(block.clone()) }
        let sig = &self.rows[0];
        let Decl::Axiom { univ_params, ty } = decode_one(self.signature)?
            else { return Err(invalid("signature")) };
        Ok(if let Some(bytes) = self.body {
            let Decl::Def { univ_params: arity, ty: actual, body, reducible } = decode_one(bytes)?
                else { return Err(invalid("body kind")) };
            if arity != univ_params || ty != actual || reducible != sig.reducible() {
                return Err(invalid("body signature"))
            }
            Decl::Def { univ_params, ty: self.link(&ty)?, body: self.link(&body)?,
                reducible: reducible || sig.module_opaque }
        } else {
            Decl::Axiom { univ_params, ty: self.link(&ty)? }
        })
    }

    fn check_generated(&self, ids: std::ops::Range<u32>,
        mut matches: impl FnMut(u32, u16, &Expr) -> Result<bool>) -> Result<std::ops::Range<u32>>
    {
        if ids.len() != self.rows.len() { return Err(invalid("block width")) }
        for (offset, (id, sig)) in ids.clone().zip(self.rows).enumerate() {
            let ty = self.owner.row_ty(self.row_start + offset)?;
            if !matches(id, sig.univ_params, &self.link(ty)?)? {
                return Err(invalid(("generated signature", &sig.name)))
            }
        }
        Ok(ids)
    }
}

impl Build {
    // A kernel prefix cannot change transparency in place. Give each owner
    // a fresh linked prefix when local unfoldings occur in the project.
    fn verify_project(&self, fuel: u64, verify: fn(&Self, Option<&str>, u64) -> Result<()>) -> Result<()> {
        if self.modules.values().any(Segment::rows_opaque) {
            self.batches.iter().flatten().try_for_each(|name| verify(self, Some(name), fuel))
        } else { verify(self, None, fuel) }
    }

    /// Verify every declaration, including opaque proofs, with fresh fuel
    /// per declaration. Replay reads pinned K1DB bytes directly into a flat
    /// arena for flat rows. Nominal blocks reuse pinned interface terms.
    /// Neither path populates the body cache.
    /// Source elaboration and loading the Build's public signatures are separate.
    pub fn verify_project_arena(&self, fuel: u64) -> Result<()> {
        self.verify_project(fuel, Self::verify_arena)
    }

    /// Prepare a parallel doubting replay directly from pinned K1DB wire bytes,
    /// avoiding decoding every theorem proof into reference `k1::Decl` trees.
    pub fn doubting(&self) -> Result<(k1_arena::Doubting, usize)> {
        let mut doubting = k1_arena::Doubting::new();
        let mut count = 0usize;
        self.replay(None, |row| {
            count += 1;
            if let Some(block) = row.block {
                let ids = doubting.add_nominal(block).map_err(invalid)?;
                let arity_at = nominal::arities(block)?;
                let end = ids.end;
                return row.check_generated(ids, |id, arity, ty| {
                    let expected = arity_at((end - id) as usize)?;
                    Ok(expected == arity && doubting.decl_type_matches(id, ty).map_err(invalid)?)
                })
            }
            let sig = &row.rows[0];
            let id = doubting.add_local(row.signature, row.body.map(<[u8]>::to_vec),
                row.slots, sig.reducible(), sig.module_opaque).map_err(invalid)?;
            Ok(id..id + 1)
        })?;
        Ok((doubting, count))
    }

    /// Check one segment in its linked namespace. Imported theorems contribute
    /// only their signatures. Local proofs and transparent bodies are checked.
    pub fn verify_segment_arena(&self, name: &str, fuel: u64) -> Result<()> {
        self.verify_arena(Some(name), fuel)
    }

    fn verify_arena(&self, target: Option<&str>, fuel: u64) -> Result<()> {
        use k1_arena::{Arena, check::Decl as Local};

        let mut db = Arena::new(false);
        self.replay(target, |row| {
            if let Some(block) = row.block {
                let ids = nominal::add(&mut db, block, fuel)?;
                let arity_at = nominal::arities(block)?;
                let end = ids.end;
                return row.check_generated(ids, |id, arity, ty| {
                    let expected = arity_at((end - id) as usize)?;
                    let actual = db.decl_type(id).map_err(invalid)?;
                    let advertised = db.import(ty).map_err(invalid)?;
                    Ok(expected == arity && db.equal(actual, advertised))
                })
            }
            let sig = &row.rows[0];
            let ReplayRow { signature, body, slots, .. } = row;
            let mut local = |id: u32| slots.get(id as usize).copied().ok_or(k::Error::Unknown(id));
            let (params, Local::Axiom(ty)) = db.decode_local(signature, &mut local).map_err(invalid)?
                else { return Err(invalid("signature")) };
            let decl = if let Some(bytes) = body {
                let (arity, d) = db.decode_local(bytes, &mut local).map_err(invalid)?;
                let actual = match d {
                    Local::Def(t, _) if sig.reducible() => t,
                    Local::Theorem(t, _) if sig.proof.is_some() => t,
                    _ => return Err(invalid("body kind")),
                };
                if arity != params || !db.equal(actual, ty) {
                    return Err(invalid("body signature"))
                }
                match d {
                    Local::Theorem(t, b) if sig.module_opaque => Local::Def(t, b),
                    _ => d,
                }
            } else {
                Local::Axiom(ty)
            };
            db.add(params, decl, fuel).map(|i| i..i + 1).map_err(invalid)
        })
    }

    /// Reference replay of the same pinned declarations. Fuel costs differ
    /// between kernels.
    pub fn verify_project_k1(&self, fuel: u64) -> Result<()> {
        self.verify_project(fuel, Self::verify_k1)
    }

    /// Reference counterpart of verify_segment_arena, with the same proof cutoff.
    pub fn verify_segment(&self, name: &str, fuel: u64) -> Result<()> {
        self.verify_k1(Some(name), fuel)
    }

    fn verify_k1(&self, target: Option<&str>, fuel: u64) -> Result<()> {
        let mut env = k::Env::default();
        let mut proofs = vec![];
        self.replay(target, |row| {
            if let Some(block) = row.block {
                let ids = env.add(block, fuel).map_err(invalid)?;
                return row.check_generated(ids, |id, arity, ty| {
                    let entry = env.decl(id).map_err(invalid)?;
                    Ok(entry.univ_params == arity && entry.ty == *ty)
                })
            }
            let decl = row.decl()?;
            let Decl::Def { univ_params, ty, reducible: false, .. } = &decl
                else { return env.add(&decl, fuel).map_err(invalid) };
            // Nothing later depends on the proof, so all proofs wait.
            let ids = env.add(&Decl::Axiom { univ_params: *univ_params, ty: ty.clone() }, fuel).map_err(invalid)?;
            proofs.push((ids.start, symbol(row.module, &row.rows[0].name), decl));
            Ok(ids)
        })?;
        let checked = super::reference::check_proofs(&env, proofs.iter().map(|(id, _, d)| (*id, d)).collect(), fuel);
        proofs.iter().zip(checked).try_for_each(|((_, name, _), r)| r.map_err(|e| invalid((name, e))))
    }

    /// Join the checked modules, listed with dependencies first, into one
    /// declaration sequence for wire output or code generation.
    pub fn link<'a>(&self, order: impl IntoIterator<Item = &'a str>) -> Result<Linked> {
        let mut out = Linked::default();
        self.replay_in(order.into_iter().collect(), None, |row| {
            let start = out.symbols.len() as u32;
            out.decls.push(row.decl()?);
            out.symbols.extend(row.rows.iter().map(|sig| symbol(row.module, &sig.name)));
            Ok(start..out.symbols.len() as u32)
        })?;
        Ok(out)
    }

    /// The declaration that a name means at the end of a module.
    pub fn resolve(&self, module: &str, name: &str) -> Result<Option<Symbol>> {
        let seg = self.modules.get(module).ok_or_else(|| invalid(("missing", module)))?;
        if let Some(sym) = seg.own_symbols().iter().find(|s| s.name == name) {
            return Ok(Some(*sym));
        }
        let table = Symbol::read_table();
        let mut first = None;
        let mut many = false;
        for &s in table.named(name) {
            if seg.imported_set.contains(&s) && seg.scope.as_ref().is_none_or(|scope| scope.contains(&s)) {
                if first.is_none() {
                    first = Some(s);
                } else {
                    many = true;
                    break;
                }
            }
        }
        drop(table);
        if !many {
            return Ok(first);
        }
        let open: Vec<_> = seg.imported().iter().filter(|s| s.name == name
            && seg.scope.as_ref().is_none_or(|scope| scope.contains(s))).collect();
        match open.as_slice() {
            [a, b, ..] => Err(io::Error::new(io::ErrorKind::InvalidInput,
                format!("`{name}` is ambiguous: declared by `{}` and `{}`", a.module, b.module))),
            found => Ok(found.first().map(|s| **s)),
        }
    }

    fn replay(&self, target: Option<&str>,
        add: impl FnMut(ReplayRow<'_>) -> Result<std::ops::Range<u32>>) -> Result<()>
    {
        let order = if let Some(name) = target {
            let seg = self.modules.get(name).ok_or_else(|| invalid(("missing", name)))?;
            seg.dependencies().iter().map(String::as_str).chain([name]).collect()
        } else {
            self.batches.iter().flatten().map(String::as_str).collect()
        };
        self.replay_in(order, target, add)
    }

    fn replay_in(&self, order: Vec<&str>, target: Option<&str>,
        mut add: impl FnMut(ReplayRow<'_>) -> Result<std::ops::Range<u32>>) -> Result<()>
    {
        let segment = |name: &str| self.modules.get(name).ok_or_else(|| invalid(("missing", name)));
        // Sibling imports can interleave prefixes and share closed arithmetic
        // blocks. Resolve each pinned symbol to its actual replay ID.
        let mut seen = BTreeSet::new();
        let mut ids = HashMap::<&Symbol, u32>::default();
        let mut helpers = HashMap::<&str, &Signature>::default();
        let mut next = 0u32;
        for name in order {
            let owner = segment(name)?;
            if !seen.insert(name) { return Err(invalid(("duplicate module", name))) }
            let mut slots = Vec::with_capacity(owner.slots.len());
            for sym in &owner.slots[..owner.import_count()] {
                slots.push(*ids.get(sym).ok_or_else(|| invalid(("missing slot", sym)))?);
            }
            let mut end = next;
            for (i, sig) in owner.rows.iter().enumerate() {
                let sym = owner.local_symbol(i);
                if let Some(&id) = ids.get(sym) {
                    let prior = helpers.get(sig.name.as_str()).ok_or_else(|| invalid("duplicate slot"))?;
                    // The interface covers the statement and what unfolds. Any proof will do.
                    if (prior.interface, prior.reducible(), prior.is_theorem()) != (sig.interface, sig.reducible(), sig.is_theorem()) {
                        return Err(invalid("inconsistent helper"))
                    }
                    slots.push(id);
                } else {
                    if sig.name.starts_with('#') { helpers.insert(&sig.name, sig); }
                    ids.insert(sym, end);
                    slots.push(end);
                    end = end.checked_add(1).ok_or_else(|| invalid("too many declarations"))?;
                }
            }
            let slots: Arc<[u32]> = slots.into();
            let identity = slots.iter().copied().eq(0..end);
            let local = target.is_none_or(|t| t == name);
            // A full pass needs every body. Amortize pack reads into one hot
            // and one cold read per local segment while checking each pinned
            // checksum. Imported segments keep sparse hot reads to skip opaque proofs.
            let hot_snapshot = local.then(|| owner.hot_file.read_exact_at(owner.hot_off, owner.hot_len)).transpose()?;
            let cold_snapshot = (local && owner.cold_len > 0)
                .then(|| owner.pack.open_cold(owner.cold_pack)?.read_exact_at(owner.cold_off, owner.cold_len))
                .transpose()?;
            let mut i = 0;
            while i < owner.rows.len() {
                let sig = &owner.rows[i];
                let body = &owner.bodies[i];
                let linked;
                let mut block = owner.blocks.get(&i);
                if !identity && let Some(d) = block {
                    linked = nominal::map(d, |e| remap(e, |id| {
                        slots.get(id as usize).copied().ok_or(k::Error::Unknown(id))
                    }))?;
                    block = Some(&linked);
                }
                let width = block.and_then(nominal::layout).map_or(1, |(_, n)| n);
                let owned_body;
                let bytes: Option<&[u8]> = if let Some(hot) = hot_snapshot.as_deref() {
                    if let Some(loc) = &body.location {
                        Some(loc.read_from_snapshots(owner.hot_off, hot, owner.cold_off, cold_snapshot.as_deref())?)
                    } else {
                        None
                    }
                } else if sig.reducible() {
                    owned_body = body.read()?;
                    Some(owned_body.as_slice())
                } else {
                    None
                };
                if slots[slots.len() - owner.rows.len() + i] < next {
                    // The canonical copy was checked already. Check the pinned
                    // duplicate body against its canonical fingerprint too.
                    if let Some(data) = bytes {
                        owner.check_body(i, data)?;
                    }
                    i += 1;
                    continue
                }
                let signature = &owner.signatures[body.signature.clone()];
                let rows = &owner.rows[i..i + width];
                let id = add(ReplayRow { module: name, owner, row_start: i, block, rows, signature, body: bytes, slots: &slots, identity })
                    .map_err(|e| invalid((name, &sig.name, e)))?;
                if id != (next..next + width as u32) { return Err(invalid("declaration order")) }
                next = id.end;
                i += width;
            }
        }
        if target.is_none() && seen.len() != self.modules.len() {
            return Err(invalid("incomplete project"))
        }
        Ok(())
    }
}

/// Offline only. Call with exclusive access to a trusted cache directory
/// (no builders, pinned readers or filesystem changes during the sweep).
/// Validate `segments.idx` and any legacy segment headers before unlinking
/// orphaned `.k1r` sidecars or unreferenced `.k1p` pack files.
pub fn prune_registry_sidecars(cache: &Path) -> Result<usize> {
    fn hex(s: &str) -> bool {
        s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    }
    let dir = folder(cache).join("segments");
    for path in dir.ancestors().filter(|p| !p.as_os_str().is_empty()) {
        if !fs::symlink_metadata(path)?.is_dir() { return Err(invalid("expected cache directory")) }
    }
    let (live_hot, live_cold) = pack::live_packs(&dir)?;
    let mut candidates = Vec::new();
    for entry in fs::read_dir(&dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_symlink() { return Err(invalid("cache symlink")) }
        if !kind.is_file() { continue }
        let path = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if let Some(key) = name.strip_suffix(".k1s").map(|s| s.strip_suffix(".old").unwrap_or(s)).filter(|s| hex(s)) {
            let bytes = read_segment(&mut File::open(&path)?)?;
            let db = store::Segment::open(&bytes).map_err(invalid)?;
            let (actual, _, _, _) = module_header(&db)?;
            let actual: String = actual.iter().map(|b| format!("{b:02x}")).collect();
            if actual != key { return Err(invalid("module header")) }
        } else if let Some((key, digest)) = name.strip_suffix(".k1r").and_then(|s| s.split_once('.'))
            && hex(key) && hex(digest)
        {
            candidates.push(path);
        } else if let Some((is_hot, id)) = pack::parse_pack_filename(name) {
            let live = if is_hot { live_hot.contains(&id) } else { live_cold.contains(&id) };
            if !live { candidates.push(path); }
        }
    }
    for path in &candidates { fs::remove_file(path)? }
    Ok(candidates.len())
}

#[test]
fn offline_registry_gc() {
    let root = std::env::temp_dir().join(format!("k1-gc-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir(&root).unwrap();
    let b = build(&root, &[("a", "axiom x: Nat; register native x; theorem t: Nat { x }")]).unwrap();
    let hot_pack = b.modules["a"].path().to_path_buf();
    let (cold_pack, _, _) = b.modules["a"].cold_slice().unwrap();
    assert_eq!(b.modules["a"].load_registry().unwrap(), b.modules["a"].registry_delta);
    drop(b);
    let seg_dir = folder(&root).join("segments");
    let key_hex = "b".repeat(64);
    let stale = seg_dir.join(format!("{key_hex}.{}.k1r", "0".repeat(64)));
    let standalone = seg_dir.join(format!("{key_hex}.k1r"));
    let orphan = seg_dir.join(format!("{0}.{0}.k1r", "a".repeat(64)));
    let dead_hot = seg_dir.join(format!("seg-{}.k1p", "f".repeat(16)));
    let dead_cold = seg_dir.join(format!("proof-{}.k1p", "e".repeat(16)));
    for p in [&stale, &standalone, &orphan, &dead_hot, &dead_cold] { fs::write(p, []).unwrap() }
    #[cfg(unix)] {
        let link = seg_dir.join("link");
        std::os::unix::fs::symlink(&hot_pack, &link).unwrap();
        assert!(prune_registry_sidecars(&root).is_err());
        assert!(stale.exists() && dead_hot.exists());
        fs::remove_file(link).unwrap();
    }
    let broken = orphan.with_extension("").with_extension("k1s");
    fs::write(&broken, b"damaged").unwrap();
    assert!(prune_registry_sidecars(&root).is_err());
    assert!(orphan.exists());
    fs::remove_file(broken).unwrap();
    assert_eq!(prune_registry_sidecars(&root).unwrap(), 4);
    assert!(hot_pack.exists() && cold_pack.exists() && standalone.exists());
    assert!(!stale.exists() && !orphan.exists() && !dead_hot.exists() && !dead_cold.exists());
    assert_eq!(prune_registry_sidecars(&root).unwrap(), 0);
    fs::remove_dir_all(root).unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The elaborator refuses all sources like these. If it ever lets one
    /// through, no segment comes of it.
    #[test]
    fn a_segment_has_each_name_once() {
        for (source, twice) in [("struct P { x: P } fn P::x(p: P) -> P { p }", "P::x"), ("struct P { mk: P }", "P::mk")] {
            let error = expand(&Unit::parse(source).unwrap(), &[], "m", &[]).unwrap_err();
            assert_eq!(error.to_string(), format!("`m` has two declarations with the name `{twice}`"));
        }
    }

    #[test]
    fn encode_rejects_axiom_for_non_axiom_tag() {
        let unit = Unit::parse("fn one -> Nat { 1 }").unwrap();
        let names = names_hash(&[]);
        let mut module = Module::with_interning(true);
        let mut ast = scoped_ast("axiom one: Nat;");
        let root = elaborate(&mut module, &mut ast).unwrap();
        for tag in [1u8, 2, MODULE_OPAQUE, nominal::IND, nominal::COIND, nominal::GENERATED] {
            let rows = vec![("one".to_owned(), tag, [0; 32])];
            let err = encode_from_arena(&module, std::slice::from_ref(&root), &names, &rows, &[[0; 32]], &unit, None, &mut Ok).unwrap_err();
            assert!(err.to_string().contains("declaration kind"), "tag {tag}: {err}");
        }
        let rows = vec![("one".to_owned(), 0, [0; 32])];
        assert!(encode_from_arena(&module, &[root], &names, &rows, &[[0; 32]], &unit, None, &mut Ok).is_ok());
    }

    #[test]
    fn wire_constants_matches_arena_decode() {
        use k::LevelExpr as L;
        let l0 = L::zero();
        let l1 = L::param(0).succ().unwrap();
        let c = |id: u32, ls: Vec<L>| Node::Const(id, ls).expr();
        let n = Node::Nat.expr();
        let z = Node::Zero.expr();
        let v = Node::Var(0).expr();
        let term = Node::ElimNat(
            Node::Lam(n.clone(), Node::Sort(l1.clone()).expr()).expr(),
            Node::Pair(
                Node::Sigma(c(2, vec![l0.clone(), l1.clone()]), Node::Fst(Node::Snd(v.clone()).expr()).expr()).expr(),
                Node::NatBig(vec![1, 2, 3]).expr(),
                Node::NatLit(42).expr(),
            ).expr(),
            Node::ElimSquash(
                Node::Squash(Node::Id(c(7, vec![]), Node::Refl(n.clone(), z.clone()).expr(), Node::Triv(l0.clone()).expr()).expr()).expr(),
                Node::MkSquash(Node::SEq(Node::Unit(l0.clone()).expr(), Node::SRefl(n.clone(), z.clone()).expr(), Node::Empty(l0.clone()).expr()).expr(), c(11, vec![l1.clone()])).expr(),
                Node::J(Node::ElimEmpty(Node::SEmpty(l0.clone()).expr(), Node::ElimSEmpty(Node::UnsquashEmpty(c(19, vec![])).expr(), z.clone()).expr()).expr(), c(5, vec![]), Node::Pi(n.clone(), Node::App(c(3, vec![]), Node::Succ(z).expr()).expr()).expr()).expr(),
            ).expr(),
            c(13, vec![l0]),
        ).expr();
        let bytes = wire::encode(&[Decl::Axiom { univ_params: 1, ty: term }]).unwrap();
        let mut scanned = BTreeSet::new();
        wire_constants(&bytes, &mut scanned).unwrap();
        let mut decoded = BTreeSet::new();
        k1_arena::Arena::new(false).decode_local(&bytes, &mut |id| { decoded.insert(id); Ok(id) }).unwrap();
        assert_eq!(scanned, decoded);
        assert_eq!(scanned, BTreeSet::from([2, 3, 5, 7, 11, 13, 19]));
    }

    #[test]
    fn settled_registry_view_propagates_relocation_error() {
        let dir = std::env::temp_dir().join(format!("k1-settled-reg-err-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let built = build(&dir, &[("dep", "axiom x: Nat; register native x;")]).unwrap();
        let mut bad_delta = built.modules["dep"].registry_delta.clone();
        bad_delta.entries[0].decl_id = 999;
        let dep_node = SettledNode::new(
            "dep".into(),
            Box::new([]),
            Some(Arc::from([])),
            Box::from([symbol("dep", "x")]),
            Box::from([symbol("dep", "x")]),
            false,
            Box::from([PhasePart { roots: 0..1, rows: 0..1, phase: 0 }]),
            Arc::new(bad_delta),
        );
        let root_node = SettledNode::new(
            "client".into(),
            Box::from([dep_node]),
            None,
            Box::new([]),
            Box::new([]),
            false,
            Box::new([]),
            Arc::new(RegistryDelta::default()),
        );
        let lazy = LazyRegistryView::deferred(root_node);
        assert!(lazy.try_arc().is_err());
        assert!(!lazy.is_ready());
        let _ = fs::remove_dir_all(&dir);
    }
}

