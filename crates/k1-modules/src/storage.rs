use super::*;
use heather_k1_store as store;
use std::{fs::File, io::{Cursor, Read, Seek, Write}, path::PathBuf,
    sync::{Mutex, OnceLock, atomic::{AtomicU64, Ordering}}};

#[derive(Debug)]
struct Body {
    location: Option<store::BodyRef>,
    signature: std::ops::Range<usize>,
    decoded: OnceLock<Decl>,
    // For importers: the checked wire bytes, and the constants that occur in
    // the declaration without its body, and in the body.
    bytes: OnceLock<Vec<u8>>,
    constants: [OnceLock<Vec<Symbol>>; 2],
    written: OnceLock<Box<[u8]>>,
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
    path: PathBuf,
    registry_hash: Hash,
    /// Only declarations and directives published by this unit.
    pub registry_delta: RegistryDelta,
    pub registry_reads: RegistryReads,
    /// Deduplicated transitive imports in this segment's slot numbering.
    pub registry_view: RegistryView,
    file: Mutex<File>,
    pub(super) dependencies: Arc<[String]>,
    imports: Vec<String>,
    pub(super) slots: Vec<Symbol>,
    /// What arithmetic its imports install. See `imports` in `lib.rs`.
    pub(super) phase: u8,
    pub(super) hidden: Symbols,
    pub(super) scope: Option<Symbols>,
    public: OnceLock<Symbols>,
    rows: Vec<Signature>,
    names: OnceLock<Hash>,
    pub(super) blocks: BTreeMap<usize, Decl>,
    /// By row, for those that have any.
    pub(super) learned: BTreeMap<usize, Learned>,
    /// What this file writes differently than agreed.
    pub warnings: Vec<Warning>,
    interface: Hash,
    // Packed one-axiom envelopes for direct replay, independent of Signature.ty.
    signatures: Vec<u8>,
    bodies: Vec<Body>,
}

impl Segment {
    fn rows_opaque(&self) -> bool {
        self.rows.iter().any(|row| row.module_opaque)
    }
    pub(super) fn local_symbol(&self, i: usize) -> &Symbol {
        &self.slots[self.slots.len() - self.rows.len() + i]
    }
    /// What a full name in its registrations is about.
    pub(super) fn known_as(&self, name: &str) -> Option<&Symbol> {
        let named = || self.slots.iter().filter(|s| s.name == name);
        named().find(|s| s.module == self.name).or_else(|| named().find(|s| self.scope.as_ref().is_none_or(|scope| scope.contains(s))))
    }
    pub(super) fn import_count(&self) -> usize { self.slots.len() - self.rows.len() }
    /// Its own rows that are instances, in order.
    fn instance_rows(&self) -> BTreeSet<usize> {
        self.registry_delta.instances.iter().filter_map(|r| (r.decl_id as usize).checked_sub(self.import_count())).collect()
    }
    /// How many slots a row takes with those that are generated for it.
    pub(super) fn width(&self, i: usize) -> usize { self.blocks.get(&i).and_then(nominal::layout).map_or(1, |(_, width)| width) }
    /// What an importer had for this row, once one was compared with its content.
    pub(super) fn written(&self, i: usize) -> &OnceLock<Box<[u8]>> { &self.bodies[i].written }
    /// The part of an importer's key for the names that it gets from here: the
    /// rows in `range` without the `dropped` ones. Its instances don't count.
    /// Those have hashes for each class, so that one more changes only the
    /// modules that look for it.
    pub(super) fn offer(&self, range: std::ops::Range<usize>, dropped: &[usize], context: &mut Vec<u8>) {
        let instances = self.instance_rows();
        // One hash for all of them, or every importer would read every name
        // that it can see.
        context.extend(self.names.get_or_init(|| {
            let mut all = Vec::new();
            for i in (0..self.rows.len()).filter(|i| !instances.contains(i)) {
                let sym = self.local_symbol(i);
                field(&mut all, sym.module.as_bytes());
                field(&mut all, sym.name.as_bytes());
            }
            digest(&all)
        }));
        let mut place = |i: usize| context.extend(((i - instances.range(..i).count()) as u64).to_le_bytes());
        place(range.start);
        place(range.end);
        let dropped: Vec<_> = dropped.iter().filter(|i| !instances.contains(i)).collect();
        for &&i in &dropped { place(i); }
        context.extend((dropped.len() as u64).to_le_bytes());
    }
    /// Everything here that importers see, except for its proofs and for what
    /// its own imports offer.
    pub(super) fn outline(&self) -> Vec<u8> {
        let mut bytes = self.interface.to_vec();
        let symbols = |bytes: &mut Vec<u8>, found: &Symbols| {
            let mut found = found.list();
            found.sort_unstable();
            bytes.extend((found.len() as u64).to_le_bytes());
            for sym in found {
                field(bytes, sym.module.as_bytes());
                field(bytes, sym.name.as_bytes());
            }
        };
        symbols(&mut bytes, &self.hidden);
        bytes.push(self.scope.is_some().into());
        if let Some(scope) = &self.scope { symbols(&mut bytes, scope) }
        bytes.extend(self.registry_hash);
        // The interface leaves out instances, which only some importers use.
        for row in &self.rows {
            field(&mut bytes, row.name.as_bytes());
            bytes.extend(row.interface);
        }
        for name in self.dependencies.iter() { field(&mut bytes, name.as_bytes()) }
        bytes
    }
    /// The names that an import can have from here.
    pub(super) fn public(&self) -> &Symbols {
        self.public.get_or_init(|| {
            let mut all: Symbols = self.slots.iter().copied().collect();
            all.remove(&self.hidden);
            all
        })
    }
    pub fn path(&self) -> &Path { &self.path }
    /// Path to the optional registry delta sidecar alongside this segment.
    pub fn registry_path(&self) -> PathBuf { delta_path(&self.path, self.registry_hash) }
    /// Persist a registry delta sidecar atomically beside this segment.
    pub fn write_registry(&self, delta: &RegistryDelta) -> Result<()> {
        let (hash, bytes) = encode_delta(delta)?;
        if self.registry_hash != [0; 32] && hash != self.registry_hash {
            return Err(invalid("immutable registry"))
        }
        write_delta(&self.registry_path(), &bytes)
    }
    /// Require a matching delta when the segment header references one.
    pub fn load_registry(&self) -> Result<RegistryDelta> {
        load_delta(&self.registry_path(), self.registry_hash)
    }
    pub fn imports(&self) -> &[String] { &self.imports }
    pub fn interface(&self) -> Hash { self.interface }
    pub fn declarations(&self) -> &[Signature] { &self.rows }
    pub fn symbol(&self, id: u32) -> Option<&Symbol> { self.slots.get(id as usize) }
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
        let mut file = self.file.lock().map_err(|_| invalid("file lock"))?;
        if let Some(d) = b.decoded.get() { return Ok(Some(d)) }
        let bytes = b.read(&mut *file)?;
        let decl = self.check_body(i, &bytes)?;
        Ok(Some(b.decoded.get_or_init(|| decl)))
    }

    /// The signature of a flat row, as wire bytes.
    pub(super) fn signature_bytes(&self, i: usize) -> &[u8] { &self.signatures[self.bodies[i].signature.clone()] }

    /// A definition with its body, as wire bytes. Many modules import the
    /// same ones, so keep the bytes once they are checked.
    pub(super) fn body_bytes(&self, i: usize) -> Result<&[u8]> {
        let b = &self.bodies[i];
        if let Some(bytes) = b.bytes.get() { return Ok(bytes) }
        let bytes = b.read(&mut *self.file.lock().map_err(|_| invalid("file lock"))?)?;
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
        let mut visit = |id| { ids.insert(id); Ok(id) };
        let mut rows = i..i + 1;
        if let Some(block) = self.blocks.get(&i) {
            nominal::map(block, |e| remap(e, &mut visit))?;
            rows.end = i + nominal::layout(block).ok_or_else(|| invalid("block"))?.1;
        } else {
            let bytes = if body { self.body_bytes(i)? } else { self.signature_bytes(i) };
            k1_arena::Arena::new(false).decode_local(bytes, &mut visit).map_err(invalid)?;
        }
        if !body { for (_, learned) in self.learned.range(rows) { relearn(learned, |e| remap(e, &mut visit))?; } }
        let found = ids.into_iter().map(|id| self.symbol(id).copied().ok_or_else(|| invalid(k::Error::Unknown(id)))).collect::<Result<_>>()?;
        Ok(cell.get_or_init(|| found))
    }

    fn check_body(&self, i: usize, bytes: &[u8]) -> Result<Decl> {
        let decl = decode_one(bytes)?;
        let sig = &self.rows[i];
        match &decl {
            Decl::Def { univ_params, ty, body, reducible }
                if *univ_params == sig.univ_params && *ty == sig.ty && *reducible == sig.reducible()
                && Some(term_hash(body, &self.slots, *univ_params)?.0) == sig.unfolding.or(sig.proof) => {}
            _ => return Err(invalid("body signature")),
        }
        Ok(decl)
    }
}

impl Body {
    fn read(&self, file: &mut (impl Read + Seek)) -> Result<Vec<u8>> {
        self.location.as_ref().ok_or_else(|| invalid("missing body"))?.read(file)
    }
}

fn decode_one(bytes: &[u8]) -> Result<Decl> {
    let mut ds = wire::decode(bytes).map_err(invalid)?;
    if ds.len() != 1 { return Err(invalid("expected one declaration")) }
    Ok(ds.pop().unwrap())
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    input.split_off(..n).ok_or_else(|| invalid("short interface"))
}

fn hash(input: &mut &[u8]) -> Result<Hash> {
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
// producers publish omega, Acc, then order when a root requests both. Pin
// their widths to this cache version and reject partial or repeated blocks.
fn expand(unit: &Unit<'_>, mut layout: &[u8], name: &str, imports: &[Symbol])
    -> Result<(Vec<Row>, Vec<Symbol>)>
{
    const OMEGA: usize = 60;
    const ACC: usize = 7;
    const ORDER: usize = 12;
    let mut rows = unit.rows.clone();
    let mut slots = imports.to_vec();
    let mut installed = BTreeSet::new();
    let mut next = 0;
    while !layout.is_empty() {
        let start = u32::from_le_bytes(take(&mut layout, 4)?.try_into().unwrap()) as usize;
        let width = take(&mut layout, 1)?[0] as usize;
        if start < next || !matches!(rows.get(start), Some((_, 0..=2 | MODULE_OPAQUE, _))) {
            return Err(invalid("helper offset"))
        }
        let mut kinds = take(&mut layout, width)?;
        let mut generated = Vec::with_capacity(width);
        // Acc precedes order, so leave a lone order block intact.
        for (producer, n) in [("omega", OMEGA), ("acc", ACC), ("order", ORDER)] {
            if kinds.len() < n || (producer == "acc" && kinds.len() == ORDER) { continue }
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
        if width == 0 || !kinds.is_empty() { return Err(invalid("helper count")) }
        rows.splice(start..start, generated);
        next = start + width + 1;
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
            "#omega/0" => 1,
            "#order/0" => 2,
            "#acc/0" => 4,
            _ => 0,
        };
        Some(*flags)
    })
}

/// A declaration that the kernel accepts, and that is too deep to be stored.
fn too_deep(unit: &Unit<'_>, rows: &[Row], i: usize) -> std::io::Error {
    let ast = unit.ast();
    // Shared helpers belong to no declaration of the source.
    let mut left = rows[..i].iter().filter(|row| !row.0.starts_with('#')).count();
    let root = unit.widths.iter().position(|&width| { let here = left < width; left = left.saturating_sub(width); here });
    let message = format!("the term that `{}` was elaborated to nests more than {} levels deep, and none that is deeper can be stored. Split it into shorter ones",
        rows[i].0, k::nesting::limit());
    root.map_or_else(|| invalid(&message), |r| refuse(ast[leaf(&ast, ast.roots[r]).1].span, message.as_str()))
}

/// Kind, interface and body of a row.
type Part = (u16, Vec<u8>, Vec<u8>);

/// All rows after the header. Adds the constants in definitions and proofs to
/// those that are `used`.
fn encode(decls: Output, slots: &[Symbol], rows: &[Row], contents: &[Hash], used: &mut BTreeSet<u32>, unit: &Unit<'_>) -> Result<Vec<Part>> {
    if decls.len() != rows.len() || contents.len() != rows.len() { return Err(invalid("declaration count")) }
    let mut parts = Vec::with_capacity(decls.len());
    for (i, (((mut d, block), (_, tag, facts)), content)) in decls.into_iter().zip(rows).zip(contents).enumerate() {
        if *tag == MODULE_OPAQUE && let Decl::Def { reducible, .. } = &mut d {
            *reducible = false;
        }
        let (ty, arity, value) = match &d {
            Decl::Def { ty, univ_params, body, .. } => (ty, *univ_params, Some(body)),
            Decl::Axiom { ty, univ_params } => (ty, *univ_params, None),
            _ => return Err(invalid("unsupported declaration")),
        };
        let stored = if value.is_some() {
            wire::encode(std::slice::from_ref(&d)).map_err(|e| match e {
                k::Error::Wire | k::Error::Depth => too_deep(unit, rows, i),
                e => invalid(e),
            })?
        } else { Vec::new() };
        let mut interface = Vec::with_capacity(128);
        interface.extend(facts);
        interface.extend(content);
        if let Some(body) = value {
            let (hash, constants) = term_hash(body, slots, arity)?;
            interface.extend(hash);
            used.extend(constants);
        }
        let sig = Decl::Axiom { ty: ty.clone(), univ_params: arity };
        let mut envelope = vec![sig];
        envelope.extend(block);
        interface.extend(wire::encode(&envelope).map_err(invalid)?);
        parts.push((u16::from(*tag), interface, stored));
    }
    Ok(parts)
}

fn join(header: &[u8], parts: &[Part], rows: &[Row]) -> Result<Vec<u8>> {
    let mut entries = Vec::with_capacity(parts.len() + 1);
    entries.push(store::Decl { kind: MODULE, flags: 0, interface: header, body: &[] });
    entries.extend(parts.iter().zip(helper_flags(rows)).map(|((kind, interface, body), flags)| store::Decl {
        kind: *kind, flags, interface, body,
    }));
    store::encode(&entries).map_err(invalid)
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

fn module_header<'a>(db: &store::Segment<'a>) -> Result<(Hash, &'a [u8])> {
    let header = db.get(0).ok_or_else(|| invalid("module header"))?;
    let mut data = header.interface().map_err(invalid)?;
    if header.kind != MODULE || header.flags != 0 || !header.body().map_err(invalid)?.is_empty() {
        return Err(invalid("module header"))
    }
    Ok((hash(&mut data)?, data))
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

/// The imports that a module rests on directly, and one hash for what they
/// were. That covers what those rest on in turn.
pub(super) fn write_used(header: &mut Vec<u8>, used: &BTreeSet<u32>, contents: &Contents<'_>) {
    header.extend((used.len() as u32).to_le_bytes());
    for id in used { header.extend(id.to_le_bytes()) }
    header.extend(contents.of(used));
}

/// Whatever the key says, a module is only correct while these are the same.
/// Returns them in the numbering of `slots`.
pub(super) fn read_used(data: &mut &[u8], original: &[Symbol], slots: &[Symbol], contents: &Contents<'_>) -> Result<BTreeSet<u32>> {
    let mut used = (0..number(data)?).map(|_| number(data)).collect::<Result<Vec<_>>>()?;
    if original != slots {
        let places: HashMap<_, _> = slots.iter().zip(0..).collect();
        for id in &mut used {
            *id = *original.get(*id as usize).and_then(|name| places.get(name)).ok_or_else(|| invalid("an import is gone"))?;
        }
    }
    if used.iter().any(|&id| id as usize >= slots.len()) || contents.of(&used) != hash(data)? { return Err(invalid("an import has changed")) }
    Ok(used.into_iter().collect())
}

fn encode_delta(delta: &RegistryDelta) -> Result<(Hash, Vec<u8>)> {
    if delta.is_empty() { return Ok(([0; 32], Vec::new())) }
    let bytes = delta.encode()?;
    Ok((digest(&bytes), bytes))
}

// The unsuffixed path is reserved for optional standalone deltas. Never
// unlink a digest path: a previous segment may still be open in a reader.
fn delta_path(path: &Path, expected: Hash) -> PathBuf {
    if expected == [0; 32] { return path.with_extension("k1r") }
    let hex: String = expected.iter().map(|b| format!("{b:02x}")).collect();
    path.with_extension(format!("{hex}.k1r"))
}

fn write_delta(path: &Path, bytes: &[u8]) -> Result<()> {
    if !bytes.is_empty() { return publish(path, bytes).map(drop) }
    match fs::remove_file(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

fn load_delta(path: &Path, expected: Hash) -> Result<RegistryDelta> {
    // Cache directories are trusted. Reject links (including dangling ones)
    // before opening, and never read devices or pipes as registry data.
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.is_file() => return Err(invalid("non-regular registry")),
        Ok(_) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound && expected == [0; 32] =>
            return Ok(RegistryDelta::default()),
        Err(e) => return Err(e),
    }
    let bytes = read_segment(&mut File::open(path)?)?;
    if expected != [0; 32] && digest(&bytes) != expected { return Err(invalid("stale registry")) }
    RegistryDelta::decode(&bytes)
}

fn number(data: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(take(data, 4)?.try_into().unwrap()))
}

/// What [field] wrote.
fn bytes<'a>(data: &mut &'a [u8]) -> Result<&'a [u8]> {
    let len = u64::from_le_bytes(take(data, 8)?.try_into().unwrap());
    take(data, usize::try_from(len).map_err(invalid)?)
}

fn string(data: &mut &[u8]) -> Result<String> { String::from_utf8(bytes(data)?.to_vec()).map_err(invalid) }

// No helper can start at u32::MAX. Keep the plain header for registry-free files.
const REGISTRY: [u8; 4] = u32::MAX.to_le_bytes();

fn registry_header(header: &mut Vec<u8>, imports: &registry_cache::Imports, slots: &[Symbol],
    registry_hash: Hash, reads: &RegistryReads)
{
    if registry_hash == [0; 32] && reads.is_empty() && imports.instances.is_empty() { return }
    header.extend(REGISTRY);
    header.extend(registry_hash);
    header.extend(imports.stamp(reads));
    header.extend((imports.instances.len() as u32).to_le_bytes());
    for &id in imports.instances.keys() {
        header.extend(id.to_le_bytes());
        let sym = &slots[id as usize];
        field(header, sym.module.as_bytes());
        field(header, sym.name.as_bytes());
    }
}

fn read_registry(data: &mut &[u8], path: &Path, imports: &registry_cache::Imports, slots: &[Symbol])
    -> Result<(RegistryDelta, RegistryReads, Vec<Symbol>, Hash)>
{
    let mut reads = RegistryReads::default();
    let mut old = vec![];
    let mut expected = [0; 32];
    if data.starts_with(&REGISTRY) {
        take(data, 4)?;
        expected = hash(data)?;
        let mut classes = BTreeMap::new();
        let mut tables = BTreeMap::new();
        for (keys, hashes) in [(&mut reads.classes, &mut classes), (&mut reads.tables, &mut tables)] {
            for _ in 0..number(data)? {
                let key = string(data)?;
                if take(data, 1)?[0] != 0 { hashes.insert(key.clone(), hash(data)?); }
                keys.insert(key);
            }
        }
        imports.validate(&reads, &classes, &tables)?;
        for _ in 0..number(data)? { old.push((number(data)? as usize, Symbol::new(&string(data)?, &string(data)?))); }
    }
    // Instances can have moved. All others are where they are now.
    let mut others = Vec::with_capacity(slots.len());
    let mut from = 0;
    for &i in imports.instances.keys() {
        others.extend_from_slice(&slots[from..i as usize]);
        from = i as usize + 1;
    }
    others.extend_from_slice(&slots[from..]);
    let mut original = Vec::with_capacity(others.len() + old.len());
    let mut rest = &others[..];
    for (slot, sym) in old {
        original.extend(slot.checked_sub(original.len()).and_then(|n| rest.split_off(..n)).ok_or_else(|| invalid("instance slot"))?);
        original.push(sym);
    }
    original.extend(rest);
    let delta = if expected == [0; 32] {
        write_delta(&delta_path(path, expected), &[])?;
        RegistryDelta::default()
    } else {
        load_delta(&delta_path(path, expected), expected)?
    };
    Ok((delta, reads, original, expected))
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
            LeftOut::Value(x) => { bytes.push(0); bytes.extend(term_hash(x, slots, arity)?.0); }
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

fn write_learned(header: &mut Vec<u8>, all: &BTreeMap<usize, Learned>, rows: &Output) -> Result<()> {
    header.extend((all.len() as u32).to_le_bytes());
    for (&row, learned) in all {
        let (Decl::Axiom { univ_params, .. } | Decl::Def { univ_params, .. }) = rows[row].0 else { return Err(invalid("unsupported declaration")) };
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

// Adding an unqueried instance can still move Const IDs. Translate a validated
// cache hit once into the new numbering, including lazy bodies and sidecar IDs.
fn rebase(seg: &Segment, imports: &[Symbol], layout: Vec<u8>) -> Result<Compiled> {
    let mut slots = imports.to_vec();
    slots.extend_from_slice(&seg.slots[seg.import_count()..]);
    let mut output = Vec::new();
    for (i, sig) in seg.rows.iter().enumerate() {
        let id = (seg.import_count() + i) as u32;
        let ty = relocate(seg, &slots, &sig.ty)?;
        let univ_params = sig.univ_params;
        let decl = match seg.body(id)? {
            Some(Decl::Def { body, reducible, .. }) => Decl::Def {
                univ_params, ty, body: relocate(seg, &slots, body)?, reducible: *reducible,
            },
            _ => Decl::Axiom { univ_params, ty },
        };
        let block = seg.blocks.get(&i).map(|b| nominal::map(b, |e| relocate(seg, &slots, e))).transpose()?;
        output.push((decl, block));
    }
    let learned = seg.learned.iter().map(|(&i, x)| Ok((i, relearn(x, |e| relocate(seg, &slots, e))?))).collect::<Result<_>>()?;
    let mut delta = seg.registry_delta.clone();
    for id in delta.entries.iter_mut().map(|r| &mut r.decl_id)
        .chain(delta.instances.iter_mut().map(|r| &mut r.decl_id)) {
        let sym = seg.symbol(*id).ok_or_else(|| invalid("registry slot"))?;
        *id = slots.iter().position(|s| s == sym).ok_or_else(|| invalid("removed slot"))? as u32;
    }
    Ok(Compiled { output, layout, warnings: seg.warnings.clone(), delta, reads: seg.registry_reads.clone(), touched: (0..imports.len()).collect(), learned, restarts: 0 })
}

pub(super) fn materialize(dir: &Path, name: &str, unit: &Unit<'_>, context: Vec<u8>,
    contents: &Contents<'_>, (dependencies, imports, targets): (Vec<String>, registry_cache::Imports, BTreeMap<String, Hash>),
    compile: impl FnOnce(&[Symbol], &RegistryView) -> Result<(Compiled, Module)>)
    -> Result<(Segment, bool)>
{
    let slots = contents.names;
    let reading = trace::phase("read cache");
    // Local names are already bound by the token hash. The interface starts
    // with the same context.
    let mut visible = Sha256::new();
    visible.update(&context);
    drop(context);
    let mut input = visible.clone();
    input.update(&unit.tokens);
    let key = input.finish();
    let hex: String = key.iter().map(|b| format!("{b:02x}")).collect();
    let path = dir.join(format!("{hex}.k1s"));
    let open = |mut file: File| -> Result<_> {
        let bytes = read_segment(&mut file)?;
        let db = store::Segment::open(&bytes).map_err(invalid)?;
        let (actual, mut data) = module_header(&db)?;
        if actual != key { return Err(invalid("module header")) }
        let (delta, registry_reads, original, registry_hash) = read_registry(&mut data, &path, &imports, slots)?;
        let used = read_used(&mut data, &original, slots, contents)?;
        if let Some((_, rows)) = &imports.flat {
            for _ in 0..number(&mut data)? {
                let i = number(&mut data)? as usize;
                let row = rows.get(i).ok_or_else(|| invalid("flat read slot"))?;
                if hash(&mut data)? != row.interface { return Err(invalid("imported declaration changed")) }
            }
        }
        let learned = read_learned(&mut data)?;
        let warnings = read_warnings(&mut data)?;
        let layout = data.to_vec();
        let (schema, slots) = expand(unit, data, name, &original)?;
        if db.len() != schema.len() + 1 { return Err(invalid("row count")) }
        let mut exported = visible.clone();
        if let Some((forwarded, _)) = &imports.flat { exported.update(forwarded); }
        exported.update(&imports.stamp(&registry_reads));
        let instance_ids: BTreeSet<_> = delta.instances.iter().map(|r| r.decl_id as usize).collect();
        let mut rows = Vec::with_capacity(schema.len());
        let mut signatures = Vec::new();
        let mut blocks = BTreeMap::new();
        let mut block_end = 0;
        let mut bodies = Vec::with_capacity(schema.len());
        for (i, ((name, tag, facts), flags)) in schema.iter().zip(helper_flags(&schema)).enumerate() {
            let entry = db.get(i + 1).unwrap();
            let mut data = entry.interface().map_err(invalid)?;
            if entry.kind != u16::from(*tag) || entry.flags != flags || hash(&mut data)? != *facts {
                return Err(invalid("frontend facts"))
            }
            // Detect corrupt proofs on warm hits without decoding them.
            let location = entry.body_ref().map_err(invalid)?;
            let has_body = matches!(*tag, 1 | 2 | MODULE_OPAQUE);
            if location.is_some() != has_body { return Err(invalid("body presence")) }
            let content = hash(&mut data)?;
            let value = if has_body { hash(&mut data)? } else { [0; 32] };
            if (i < block_end) != (*tag == nominal::GENERATED) {
                return Err(invalid("block width"))
            }
            let mut envelope = wire::decode(data).map_err(invalid)?;
            if matches!(*tag, nominal::IND | nominal::COIND) {
                let block = envelope.pop().ok_or_else(|| invalid("missing block"))?;
                let (kind, width) = nominal::layout(&block).ok_or_else(|| invalid("block"))?;
                if kind != *tag || width == 0 || width > schema.len() - i {
                    return Err(invalid("block layout"))
                }
                block_end = i + width;
                blocks.insert(i, block);
            }
            if envelope.len() != 1 { return Err(invalid("signature count")) }
            let Decl::Axiom { ty, univ_params } = envelope.pop().unwrap()
                else { return Err(invalid("signature")) };
            let learned_by = learned.get(&i).map(|l| learned_hash(l, &slots, univ_params)).transpose()?;
            let interface = digest(&[&facts[..], &content, learned_by.as_ref().map_or(&[], |l| &l[..])].concat());
            if !instance_ids.contains(&(original.len() + i)) {
                exported.update(&(name.len() as u64).to_le_bytes());
                exported.update(name.as_bytes());
                exported.update(&interface);
            }
            rows.push(Signature { name: name.clone(), univ_params, ty, content, interface,
                unfolding: (*tag == 1).then_some(value), proof: matches!(*tag, 2 | MODULE_OPAQUE).then_some(value),
                module_opaque: *tag == MODULE_OPAQUE });
            let start = signatures.len();
            if i >= block_end { signatures.extend_from_slice(data) }
            let signature = start..signatures.len();
            bodies.push(Body { location, signature, decoded: OnceLock::new(), bytes: OnceLock::new(), constants: Default::default(), written: OnceLock::new() });
        }
        // Check the sidecar against the actual target, even on a warm hit.
        // The module key also pins the complete source and import interfaces.
        for req in &unit.derives {
            let expected = if let Some(hash) = targets.get(&req.target) { *hash } else {
                let index = rows.iter().position(|r| r.name == req.target)
                    .ok_or_else(|| invalid("missing derivation target"))?;
                let Some(Decl::IndBlock(block)) = blocks.get(&index)
                    else { return Err(invalid("expected inductive target")) };
                derive_wire::payload(block).map_err(invalid)?
            };
            let generated = req.name();
            let table = format!("derive::{}", req.kind);
            if !delta.entries.iter().any(|r| r.table == table && r.head == req.target
                && r.payload_hash == expected && slots.get(r.decl_id as usize)
                    .is_some_and(|sym| sym.name == generated && sym.module == name))
            { return Err(invalid("stale derivation")) }
        }
        let phase = slots[..slots.len() - rows.len()].iter().map(|s| phase_of(&s.name)).max().unwrap_or(0);
        Ok((Segment { name: name.into(), private: unit.private.clone(), hydrated: 0, restarts: 0, source: unit.source.into(), path: path.clone(), registry_hash, file: Mutex::new(file), dependencies: dependencies.clone().into(),
            imports: unit.imports.clone(), hidden: Symbols::new(), scope: None, public: OnceLock::new(), slots, phase, rows, names: OnceLock::new(), blocks, learned, warnings, interface: exported.finish(), signatures,
            bodies, registry_delta: delta, registry_reads, registry_view: RegistryView::default() }, layout, used))
    };
    let kept = if trace::rechecks(name) { Err(invalid("watched")) } else { File::open(&path).and_then(open) };
    let translated = match kept {
        Ok((mut seg, layout, used)) => {
            if seg.slots[..seg.import_count()] == *slots {
                seg.registry_view = imports.view;
                return Ok((seg, false))
            }
            // Recompile on relocation so local block hashes never retain old IDs.
            if unit.derives.is_empty() {
                rebase(&seg, slots, layout).ok().map(|same| (same, seg.rows.iter().map(|row| row.content).collect(), used))
            } else { None }
        }
        Err(_) => None,
    };
    drop(reading);
    let (compiled, known) = match translated {
        Some((compiled, rows, used)) => (compiled, Ok((rows, used))),
        None => {
            let (compiled, module) = compile(slots, &imports.view)?;
            (compiled, Err(module))
        }
    };
    let _writing = trace::phase("write cache");
    let (schema, all) = expand(unit, &compiled.layout, name, slots)?;
    let checked = known.is_err();
    let (rows, mut used) = known.or_else(|module| contents.own(&module, &all, &schema))?;
    let mut learned = Vec::new();
    write_learned(&mut learned, &compiled.learned, &compiled.output)?;
    write_warnings(&mut learned, &compiled.warnings);
    let parts = encode(compiled.output, &all, &schema, &rows, &mut used, unit)?;
    used.retain(|&id| (id as usize) < slots.len());
    let hydrated = compiled.touched.len();
    let restarts = compiled.restarts;
    let mut header = key.to_vec();
    let (registry_hash, delta) = encode_delta(&compiled.delta)?;
    registry_header(&mut header, &imports, slots, registry_hash, &compiled.reads);
    write_used(&mut header, &used, contents);
    if let Some((_, rows)) = &imports.flat {
        header.extend((compiled.touched.len() as u32).to_le_bytes());
        for i in compiled.touched {
            header.extend((i as u32).to_le_bytes());
            header.extend(rows[i].interface);
        }
    }
    header.extend(learned);
    header.extend(compiled.layout);
    let bytes = join(&header, &parts, &schema)?;
    drop(parts);
    // Publish the dependency first. Validate our own inode even if another
    // builder immediately replaces this key with a different slot layout.
    write_delta(&delta_path(&path, registry_hash), &delta)?;
    let file = publish(&path, &bytes)?;
    drop(bytes);
    let mut segment = open(file)?.0;
    segment.registry_view = imports.view;
    if checked { (segment.hydrated, segment.restarts) = (hydrated, restarts); }
    Ok((segment, checked))
}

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
        let mut terms: Vec<Expr> = Vec::new();
        let mut seen = HashSet::default();
        while let Some(id) = pending.pop() {
            let i = starts.partition_point(|&start| start <= id).checked_sub(1).ok_or_else(|| invalid(id))?;
            if std::mem::replace(&mut kept[i], true) { continue }
            let decl = &self.decls[i];
            match decl {
                Decl::Def { ty, body, .. } => terms.extend([ty.clone(), body.clone()]),
                Decl::Axiom { ty, .. } => terms.push(ty.clone()),
                block => { nominal::map(block, |term| { terms.push(term.clone()); Ok(term.clone()) })?; }
            }
            // A measured function is followed by two theorems that say what it
            // computes. Code generation looks for them there. In a group the
            // name of its equation finds it.
            if matches!(decl, Decl::Def { reducible: true, .. }) {
                pending.extend((starts[i] + 1..=starts[i] + 2).filter(|&id| id < next
                    && self.symbols[id as usize].name.starts_with(&self.symbols[starts[i] as usize].name)))
            }
            while let Some(term) = terms.pop() {
                if !seen.insert(term.clone()) { continue }
                if let Node::Const(id, _) = &*term { pending.push(*id) }
                term.map(&mut terms, |terms, part, _| { terms.push(part.clone()); Ok(part.clone()) },
                    |_, level| Ok(level.clone())).map_err(invalid)?;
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
    block: Option<&'a Decl>,
    rows: &'a [Signature],
    signature: &'a [u8],
    body: Option<&'a [u8]>,
    slots: &'a [u32],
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
        for (id, sig) in ids.clone().zip(self.rows) {
            if !matches(id, sig.univ_params, &self.link(&sig.ty)?)? {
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
        let (imports, own) = seg.slots.split_at(seg.import_count());
        if let Some(sym) = own.iter().find(|s| s.name == name) { return Ok(Some(*sym)) }
        let open: Vec<_> = imports.iter().filter(|s| s.name == name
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
            seg.dependencies.iter().map(String::as_str).chain([name]).collect()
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
            let mut expected = heather_k1::hash::HashSet::default();
            for dep in owner.dependencies.iter() {
                let module = segment(dep)?;
                for i in 0..module.rows.len() {
                    expected.insert(module.local_symbol(i));
                }
            }
            let mut slots = Vec::with_capacity(owner.slots.len());
            for sym in &owner.slots[..owner.slots.len() - owner.rows.len()] {
                if !expected.remove(sym) {
                    return Err(invalid(("slot mismatch", sym)))
                }
                slots.push(*ids.get(sym).ok_or_else(|| invalid(("missing slot", sym)))?);
            }
            if !expected.is_empty() { return Err(invalid(("missing slots", name))) }
            let mut end = next;
            for (i, sig) in owner.rows.iter().enumerate() {
                let sym = owner.local_symbol(i);
                if let Some(&id) = ids.get(sym) {
                    let prior = helpers.get(sig.name.as_str()).ok_or_else(|| invalid("duplicate slot"))?;
                    if (prior.interface, prior.unfolding, prior.proof) != (sig.interface, sig.unfolding, sig.proof) {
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
            let identity = slots.iter().copied().eq(0..end);
            let local = target.is_none_or(|t| t == name);
            let mut file = owner.file.lock().map_err(|_| invalid("file lock"))?;
            // A full pass needs every body. Amortize file seeks across a
            // segment while still checking each originally pinned BodyRef.
            // Imported segments keep sparse reads to skip opaque proofs.
            let mut snapshot = local.then(|| read_segment(&mut file).map(Cursor::new)).transpose()?;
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
                let bytes = match &mut snapshot {
                    Some(data) if body.location.is_some() => Some(body.read(data)?),
                    None if sig.reducible() => Some(body.read(&mut *file)?),
                    _ => None,
                };
                if slots[slots.len() - owner.rows.len() + i] < next {
                    // The canonical copy was checked already. Check the pinned
                    // duplicate body against its canonical fingerprint too.
                    if let Some(data) = bytes.as_deref() {
                        owner.check_body(i, data)?;
                    }
                    i += 1;
                    continue
                }
                let signature = &owner.signatures[body.signature.clone()];
                let rows = &owner.rows[i..i + width];
                let id = add(ReplayRow { module: name, block, rows, signature, body: bytes.as_deref(), slots: &slots, identity })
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
/// Validate all segment headers before unlinking any digest sidecar.
pub fn prune_registry_sidecars(cache: &Path) -> Result<usize> {
    fn hex(s: &str) -> bool {
        s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    }
    let dir = folder(cache).join("segments");
    for path in dir.ancestors().filter(|p| !p.as_os_str().is_empty()) {
        if !fs::symlink_metadata(path)?.is_dir() { return Err(invalid("expected cache directory")) }
    }
    let mut live = BTreeSet::new();
    let mut candidates = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_symlink() { return Err(invalid("cache symlink")) }
        if !kind.is_file() { continue }
        let path = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if let Some(key) = name.strip_suffix(".k1s").filter(|s| hex(s)) {
            let bytes = read_segment(&mut File::open(&path)?)?;
            let db = store::Segment::open(&bytes).map_err(invalid)?;
            let (actual, data) = module_header(&db)?;
            let actual: String = actual.iter().map(|b| format!("{b:02x}")).collect();
            if actual != key { return Err(invalid("module header")) }
            if let Some(mut rest) = data.strip_prefix(&REGISTRY) {
                live.insert(delta_path(&path, hash(&mut rest)?));
            }
        } else if let Some((key, digest)) = name.strip_suffix(".k1r").and_then(|s| s.split_once('.'))
            && hex(key) && hex(digest)
        {
            candidates.push(path);
        }
    }
    candidates.retain(|p| !live.contains(p));
    for path in &candidates { fs::remove_file(path)? }
    Ok(candidates.len())
}

#[test]
fn offline_registry_gc() {
    let root = std::env::temp_dir().join(format!("k1-gc-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let b = build(&root, &[("a", "axiom x: Nat; register native x;")]).unwrap();
    let live = b.modules["a"].registry_path();
    drop(b);
    let segment = live.with_extension("").with_extension("k1s");
    let stale = segment.with_extension(format!("{}.k1r", "0".repeat(64)));
    let standalone = segment.with_extension("k1r");
    let orphan = folder(&root).join("segments").join(format!("{0}.{0}.k1r", "a".repeat(64)));
    for p in [&stale, &standalone, &orphan] { fs::write(p, []).unwrap() }
    #[cfg(unix)] {
        let link = folder(&root).join("segments/link");
        std::os::unix::fs::symlink(&live, &link).unwrap();
        assert!(prune_registry_sidecars(&root).is_err());
        assert!(stale.exists());
        fs::remove_file(link).unwrap();
    }
    let broken = orphan.with_extension("").with_extension("k1s");
    fs::write(&broken, b"damaged").unwrap();
    assert!(prune_registry_sidecars(&root).is_err());
    assert!(orphan.exists());
    fs::remove_file(broken).unwrap();
    assert_eq!(prune_registry_sidecars(&root).unwrap(), 2);
    assert!(live.exists() && standalone.exists() && !stale.exists() && !orphan.exists());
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
}
