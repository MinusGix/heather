use super::*;
use std::{fs::File, io::{Read, Seek, SeekFrom, Write}, path::PathBuf,
    sync::{Mutex, OnceLock, atomic::{AtomicU64, Ordering}}};

#[derive(Debug)]
struct Body {
    offset: u64,
    len: usize,
    checksum: Hash,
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
        if b.len == 0 { return Ok(None) }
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
        file.seek(SeekFrom::Start(self.offset))?;
        let mut bytes = vec![0; self.len];
        file.read_exact(&mut bytes)?;
        if digest(&bytes) != self.checksum { return Err(invalid("body checksum")) }
        Ok(bytes)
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

fn length(input: &mut &[u8]) -> Result<usize> {
    usize::try_from(u64::from_le_bytes(take(input, 8)?.try_into().unwrap())).map_err(invalid)
}

fn encode(decls: Vec<Decl>, slots: &[Symbol], unit: &Unit<'_>) -> Result<(Vec<u8>, Vec<u8>)> {
    let mut table = Vec::new();
    let mut bodies = Vec::new();
    for (d, (_, tag, facts)) in decls.into_iter().zip(&unit.rows) {
        let (ty, arity, value) = match &d {
            Decl::Def { ty, univ_params, body, .. } => (ty, *univ_params, Some(body)),
            Decl::Axiom { ty, univ_params } => (ty, *univ_params, None),
            _ => return Err(invalid("unsupported declaration")),
        };
        table.push(*tag);
        table.extend(facts);
        let sig = Decl::Axiom { ty: ty.clone(), univ_params: arity };
        field(&mut table, &wire::encode(&[sig]).map_err(invalid)?);
        table.extend(term_hash(ty, slots, arity)?);
        if let Some(body) = value {
            table.extend(term_hash(body, slots, arity)?);
            let bytes = wire::encode(&[d]).map_err(invalid)?;
            table.extend((bytes.len() as u64).to_le_bytes());
            table.extend(digest(&bytes));
            bodies.extend(bytes);
        }
    }
    Ok((table, bodies))
}

// Fixed header: magic/version, input key, table length, SHA-256(key ||
// length || table || bodies). Validate in bounded space before wire parsing.
fn read_table(file: &mut File, key: Hash, prefix: &[u8]) -> Result<Vec<u8>> {
    let mut header = [0; 76];
    file.read_exact(&mut header)?;
    if &header[..4] != b"K1S1" || header[4..36] != key { return Err(invalid("header")) }
    let n = length(&mut &header[36..44])?;
    if n > 64 << 20 || n as u64 > file.metadata()?.len() { return Err(invalid("table size")) }
    let mut table = vec![0; n];
    file.read_exact(&mut table)?;
    let mut h = Sha256::new();
    h.update(&header[4..44]);
    h.update(&table);
    let mut buf = [0; 16384];
    loop {
        let count = file.read(&mut buf)?;
        if count == 0 { break }
        h.update(&buf[..count]);
    }
    if h.finish() != header[44..] || !table.starts_with(prefix) {
        return Err(invalid("segment checksum or context"))
    }
    Ok(table)
}

fn publish(path: &Path, key: Hash, table: &[u8], bodies: &[u8]) -> Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let tmp = path.with_extension(format!("{}.{}.tmp", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    let mut header = b"K1S1".to_vec();
    header.extend(key);
    header.extend((table.len() as u64).to_le_bytes());
    let mut h = Sha256::new();
    h.update(&header[4..]);
    h.update(table);
    h.update(bodies);
    header.extend(h.finish());
    let mut f = File::create_new(&tmp)?;
    let result = (|| {
        f.write_all(&header)?;
        f.write_all(table)?;
        f.write_all(bodies)?;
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
        let table = read_table(&mut file, key, &context)?;
        let mut data = &table[context.len()..];
        let mut offset = 76 + table.len() as u64;
        let mut exported = Sha256::new();
        exported.update(&context);
        let mut rows = Vec::new();
        let mut bodies = Vec::new();
        for (name, tag, facts) in &unit.rows {
            if take(&mut data, 1)? != [*tag] || hash(&mut data)? != *facts {
                return Err(invalid("frontend facts"))
            }
            let n = length(&mut data)?;
            let Decl::Axiom { ty, univ_params } = decode_one(take(&mut data, n)?)?
                else { return Err(invalid("signature")) };
            let ty_hash = hash(&mut data)?;
            if ty_hash != term_hash(&ty, &slots, univ_params)? { return Err(invalid("type hash")) }
            let interface = digest(&[facts.as_slice(), &ty_hash].concat());
            exported.update(&interface);
            let (value, len, checksum) = if *tag == 0 { ([0;32], 0, [0;32]) } else {
                let value = hash(&mut data)?;
                let len = length(&mut data)?;
                if len == 0 { return Err(invalid("empty body")) }
                (value, len, hash(&mut data)?)
            };
            if *tag == 1 { exported.update(&value) }
            rows.push(Signature { name: name.clone(), univ_params, ty, interface,
                unfolding: (*tag == 1).then_some(value), proof: (*tag == 2).then_some(value) });
            bodies.push(Body { offset, len, checksum, decoded: OnceLock::new() });
            offset = offset.checked_add(len as u64).ok_or_else(|| invalid("offset"))?;
        }
        if !data.is_empty() || offset != file.metadata()?.len() { return Err(invalid("length")) }
        Ok((file, rows, bodies, exported.finish()))
    };
    let mut checked = false;
    let (file, rows, bodies, interface) = match open() {
        Ok(hit) => hit,
        Err(_) => {
            checked = true;
            let (rows, bodies) = encode(compile(&slots)?, &slots, unit)?;
            let mut table = context.clone();
            table.extend(rows);
            publish(&path, key, &table, &bodies)?;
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
