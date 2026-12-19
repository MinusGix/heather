use super::*;
use heather_k1_store as store;
use std::{fs::File, io::{Read, Write}, path::PathBuf,
    sync::{Mutex, OnceLock, atomic::{AtomicU64, Ordering}}};

#[derive(Debug)]
struct Body {
    location: Option<store::BodyRef>,
    decoded: OnceLock<Decl>,
}

#[derive(Debug)]
pub struct Segment {
    path: PathBuf,
    file: Mutex<File>,
    pub(super) dependencies: Vec<String>,
    imports: Vec<String>,
    slots: Vec<Symbol>,
    rows: Vec<Signature>,
    interface: Hash,
    bodies: Vec<Body>,
}

impl Segment {
    pub fn path(&self) -> &Path { &self.path }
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
    pub fn body(&self, id: u32) -> Result<Option<&Decl>> {
        let i = (id as usize).wrapping_sub(self.slots.len() - self.rows.len());
        let b = self.bodies.get(i).ok_or_else(|| invalid(("not local", id)))?;
        if b.location.is_none() { return Ok(None) }
        if let Some(d) = b.decoded.get() { return Ok(Some(d)) }
        let mut file = self.file.lock().map_err(|_| invalid("file lock"))?;
        if let Some(d) = b.decoded.get() { return Ok(Some(d)) }
        let bytes = b.read(&mut file)?;
        let decl = decode_one(&bytes)?;
        let sig = &self.rows[i];
        match &decl {
            Decl::Def { univ_params, ty, body, reducible }
                if *univ_params == sig.univ_params && *ty == sig.ty && *reducible == sig.reducible()
                && Some(term_hash(body, &self.slots, *univ_params)?) == sig.unfolding.or(sig.proof) => {}
            _ => return Err(invalid("body signature")),
        }
        Ok(Some(b.decoded.get_or_init(|| decl)))
    }
}

impl Body {
    fn read(&self, file: &mut File) -> Result<Vec<u8>> {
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
// canonical type hash, optional value hash, then a one-axiom wire signature.
// Bound temporary memory per worker while validating a complete segment.
const MAX_BYTES: u64 = 512 << 20;
const MODULE: u16 = u16::MAX;

fn encode(key: &Hash, decls: Vec<Decl>, slots: &[Symbol], unit: &Unit<'_>) -> Result<Vec<u8>> {
    if decls.len() != unit.rows.len() { return Err(invalid("declaration count")) }
    let mut parts = Vec::with_capacity(decls.len());
    for (d, (_, tag, facts)) in decls.into_iter().zip(&unit.rows) {
        let (ty, arity, value) = match &d {
            Decl::Def { ty, univ_params, body, .. } => (ty, *univ_params, Some(body)),
            Decl::Axiom { ty, univ_params } => (ty, *univ_params, None),
            _ => return Err(invalid("unsupported declaration")),
        };
        let mut interface = Vec::with_capacity(128);
        interface.extend(facts);
        interface.extend(term_hash(ty, slots, arity)?);
        let body = if let Some(body) = value {
            interface.extend(term_hash(body, slots, arity)?);
            wire::encode(std::slice::from_ref(&d)).map_err(invalid)?
        } else {
            Vec::new()
        };
        let sig = Decl::Axiom { ty: ty.clone(), univ_params: arity };
        interface.extend(wire::encode(&[sig]).map_err(invalid)?);
        parts.push((u16::from(*tag), interface, body));
    }
    let mut entries = Vec::with_capacity(parts.len() + 1);
    entries.push(store::Decl { kind: MODULE, flags: 0, interface: key, body: &[] });
    entries.extend(parts.iter().map(|(kind, interface, body)| store::Decl {
        kind: *kind, flags: 0, interface, body,
    }));
    store::encode(&entries).map_err(invalid)
}

fn publish(path: &Path, bytes: &[u8]) -> Result<()> {
    if bytes.len() as u64 > MAX_BYTES { return Err(invalid("segment size")) }
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let tmp = path.with_extension(format!("{}.{}.tmp", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let mut f = File::create_new(&tmp)?;
    let result = (|| {
        f.write_all(bytes)?;
        f.sync_all()?;
        fs::rename(&tmp, path)
    })();
    if result.is_err() { let _ = fs::remove_file(tmp); }
    result
}

pub(super) fn materialize(dir: &Path, unit: &Unit<'_>, mut context: Vec<u8>,
    slots: Vec<Symbol>, dependencies: Vec<String>, compile: impl FnOnce(&[Symbol]) -> Result<Vec<Decl>>)
    -> Result<(Segment, bool)>
{
    context.extend((slots.len() as u64).to_le_bytes());
    for sym in &slots {
        field(&mut context, sym.module.as_bytes());
        field(&mut context, sym.name.as_bytes());
    }
    context.extend((unit.rows.len() as u64).to_le_bytes());
    let mut input = Sha256::new();
    input.update(&context);
    input.update(&unit.tokens);
    let key = input.finish();
    let hex: String = key.iter().map(|b| format!("{b:02x}")).collect();
    let path = dir.join(format!("{hex}.k1s"));
    let open = || -> Result<_> {
        let mut file = File::open(&path)?;
        // Bound allocation even for a damaged or concurrently grown file.
        let size = file.metadata()?.len();
        if size > MAX_BYTES { return Err(invalid("segment size")) }
        let mut bytes = Vec::with_capacity(size as usize + 1);
        Read::by_ref(&mut file).take(size + 1).read_to_end(&mut bytes)?;
        if bytes.len() as u64 != size { return Err(invalid("segment changed")) }
        let db = store::Segment::open(&bytes).map_err(invalid)?;
        if db.len() != unit.rows.len() + 1 { return Err(invalid("row count")) }
        let header = db.get(0).unwrap();
        if header.kind != MODULE || header.flags != 0 || header.interface().map_err(invalid)? != key
            || !header.body().map_err(invalid)?.is_empty()
        { return Err(invalid("module header")) }
        let mut exported = Sha256::new();
        exported.update(&context);
        let mut rows = Vec::with_capacity(unit.rows.len());
        let mut bodies = Vec::with_capacity(unit.rows.len());
        for (i, (name, tag, facts)) in unit.rows.iter().enumerate() {
            let entry = db.get(i + 1).unwrap();
            let mut data = entry.interface().map_err(invalid)?;
            if entry.kind != u16::from(*tag) || entry.flags != 0 || hash(&mut data)? != *facts {
                return Err(invalid("frontend facts"))
            }
            // Detect corrupt proofs on warm hits without decoding them.
            let location = entry.body_ref().map_err(invalid)?;
            if location.is_none() != (*tag == 0) { return Err(invalid("body presence")) }
            let ty_hash = hash(&mut data)?;
            let value = if *tag == 0 { [0; 32] } else { hash(&mut data)? };
            let Decl::Axiom { ty, univ_params } = decode_one(data)?
                else { return Err(invalid("signature")) };
            if ty_hash != term_hash(&ty, &slots, univ_params)? { return Err(invalid("type hash")) }
            let interface = digest(&[facts.as_slice(), &ty_hash].concat());
            exported.update(&interface);
            if *tag == 1 { exported.update(&value) }
            rows.push(Signature { name: name.clone(), univ_params, ty, interface,
                unfolding: (*tag == 1).then_some(value), proof: (*tag == 2).then_some(value) });
            bodies.push(Body { location, decoded: OnceLock::new() });
        }
        Ok((file, rows, bodies, exported.finish()))
    };
    let mut checked = false;
    let (file, rows, bodies, interface) = match open() {
        Ok(hit) => hit,
        Err(_) => {
            checked = true;
            let bytes = encode(&key, compile(&slots)?, &slots, unit)?;
            publish(&path, &bytes)?;
            drop(bytes);
            open()?
        }
    };
    Ok((Segment { path, file: Mutex::new(file), dependencies, imports: unit.imports.clone(),
        slots, rows, interface, bodies }, checked))
}

impl Build {
    /// Check a segment in its linked namespace, with fuel per declaration.
    /// Imported theorems contribute only their signatures. Local proofs and
    /// transparent bodies are read from the pinned file without filling OnceLock.
    pub fn verify_segment_arena(&self, name: &str, fuel: u64) -> Result<()> {
        use k1_arena::{Arena, check::Decl as Local};

        let segment = |key: &str| self.modules.get(key).ok_or_else(|| invalid(("missing", key)));
        let target = segment(name)?;
        let ids: HashMap<_, _> = target.slots.iter().enumerate()
            .map(|(i, s)| ((s.module.as_str(), s.name.as_str()), i as u32)).collect();
        let mut db = Arena::new(true);
        for module in target.dependencies.iter().map(String::as_str).chain([name]) {
            let owner = segment(module)?;
            let slots = owner.slots.iter().map(|s| {
                ids.get(&(s.module.as_str(), s.name.as_str())).copied().ok_or_else(|| invalid(s))
            }).collect::<Result<Vec<_>>>()?;
            for (sig, body) in owner.rows.iter().zip(&owner.bodies) {
                // Reuse the wire relocation path for already loaded signatures.
                let params = sig.univ_params;
                let bytes = wire::encode(&[Decl::Axiom {
                    univ_params: params, ty: sig.ty.clone(),
                }]).map_err(invalid)?;
                let (_, Local::Axiom(ty)) = db.decode_local(&bytes, &slots).map_err(invalid)?
                    else { return Err(invalid("signature")) };
                let decl = if sig.reducible() || (module == name && sig.is_theorem()) {
                    let mut file = owner.file.lock().map_err(|_| invalid("file lock"))?;
                    let bytes = body.read(&mut file)?;
                    drop(file);
                    let (arity, d) = db.decode_local(&bytes, &slots).map_err(invalid)?;
                    let actual = match d {
                        Local::Def(t, _) if sig.reducible() => t,
                        Local::Theorem(t, _) if sig.is_theorem() => t,
                        _ => return Err(invalid("body kind")),
                    };
                    if arity != params || !db.equal(actual, ty) {
                        return Err(invalid("body signature"))
                    }
                    d
                } else {
                    Local::Axiom(ty)
                };
                let id = db.add(params, decl, fuel).map_err(invalid)?;
                if ids.get(&(module, sig.name.as_str())) != Some(&id) {
                    return Err(invalid("declaration order"))
                }
            }
        }
        Ok(())
    }
}
