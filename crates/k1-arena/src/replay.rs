//! K1 v2 declaration wire (distinct from the K1A1 arena snapshot).
//! The node table is topological. Keep wire indices separate from arena
//! IDs so decoding also works after imports and with interning enabled.
use super::*;
use check::{CoIndDecl, CtorDecl, Decl, FieldDecl, IndBlock, IndDecl};
use k1::{LevelExpr, wire::Limits};

/// Check a complete K1 wire file, returning (published entries, axioms).
/// The fuel budget spans the file. Operation costs are checker-specific.
pub fn replay(bytes: &[u8], limits: Limits) -> Result<(usize, usize)> {
    // Wire indices already share syntax. The private checker only needs
    // exact operand keys when it starts sharing generated syntax too.
    let mut db = Arena { skip_hashes: true, no_fact_cache: true, ..Arena::default() };
    let axioms = check_wire(bytes, limits, &mut db, true)?;
    Ok((db.prefix.len(), axioms))
}

/// Select expression interning explicitly for a complete wire replay.
pub fn replay_with_interning(bytes: &[u8], limits: Limits, intern: bool) -> Result<(usize, usize)> {
    let mut db = Arena::new(intern);
    db.skip_hashes = !intern;
    db.no_fact_cache = true;
    let axioms = check_wire(bytes, limits, &mut db, false)?;
    Ok((db.prefix.len(), axioms))
}

/// Check a file for a test, and work out every remembered type and call again
/// wherever it comes up in another context. Panics if one is different there.
/// Returns how many it compared.
pub fn replay_doubting(bytes: &[u8], limits: Limits) -> Result<Doubts> {
    let mut db = Arena::new(true);
    db.skip_hashes = true;
    db.no_fact_cache = true;
    db.doubts = Some(Doubts::default());
    check_wire(bytes, limits, &mut db, false)?;
    Ok(db.doubts.unwrap_or_default())
}

enum DeferredBody {
    Expr(k1::Expr),
    Wire { bytes: Vec<u8>, slots: Arc<[u32]> },
}

struct DeferredTheorem {
    slot: u32,
    univ_params: u16,
    ty: ExprId,
    body: DeferredBody,
}

/// Check declarations with [Arena::doubts] active, rewinding each theorem's
/// proof nodes after checking it and verifying theorem proofs in parallel.
/// Every declaration is checked against the exact prefix preceding its slot.
/// This test helper never exposes the underlying [Arena].
pub struct Doubting {
    base: Arena,
    fuel: Fuel,
    theorems: Vec<DeferredTheorem>,
}

impl Default for Doubting {
    fn default() -> Self {
        Self::new()
    }
}

impl Doubting {
    pub fn new() -> Self {
        let mut base = Arena::new(true);
        base.skip_hashes = true;
        base.no_fact_cache = true;
        base.doubts = Some(Doubts::default());
        Self { base, fuel: Fuel::new(u64::MAX), theorems: Vec::new() }
    }

    fn import_fields(db: &mut Arena, fields: &[k1::FieldDecl]) -> Result<Vec<FieldDecl>> {
        fields.iter().map(|f| match f {
            k1::FieldDecl::Plain(ty) => Ok(FieldDecl::Plain(db.import(ty)?)),
            k1::FieldDecl::Rec { member, tele, indices } => Ok(FieldDecl::Rec {
                member: *member,
                tele: tele.iter().map(|e| db.import(e)).collect::<Result<_>>()?,
                indices: indices.iter().map(|e| db.import(e)).collect::<Result<_>>()?,
            }),
        }).collect()
    }

    pub fn add_nominal(&mut self, block: &k1::Decl) -> Result<std::ops::Range<u32>> {
        match block {
            k1::Decl::IndBlock(b) => {
                let params = b.params.iter().map(|e| self.base.import(e)).collect::<Result<_>>()?;
                let members = b.members.iter().map(|m| {
                    let indices = m.indices.iter().map(|e| self.base.import(e)).collect::<Result<_>>()?;
                    let ctors = m.ctors.iter().map(|c| {
                        let fields = Self::import_fields(&mut self.base, &c.fields)?;
                        let result_indices = c.result_indices.iter().map(|e| self.base.import(e)).collect::<Result<_>>()?;
                        Ok(CtorDecl { fields, result_indices })
                    }).collect::<Result<_>>()?;
                    Ok(IndDecl { indices, sort: m.sort.clone(), ctors })
                }).collect::<Result<_>>()?;
                self.base.add_ind_metered(&IndBlock { eta: b.eta, univ_params: b.univ_params, params, members }, &mut self.fuel)
            }
            k1::Decl::CoInd(b) => {
                let params = b.params.iter().map(|e| self.base.import(e)).collect::<Result<_>>()?;
                let indices = b.indices.iter().map(|e| self.base.import(e)).collect::<Result<_>>()?;
                let fields = Self::import_fields(&mut self.base, &b.fields)?;
                self.base.add_coind_metered(&CoIndDecl { univ_params: b.univ_params, params, indices, sort: b.sort.clone(), fields }, &mut self.fuel)
            }
            _ => Err(Error::Wire),
        }
    }

    pub fn decl_type_matches(&mut self, id: u32, ty: &k1::Expr) -> Result<bool> {
        let actual = self.base.decl_type(id)?;
        let advertised = self.base.import(ty)?;
        Ok(self.base.equal(actual, advertised))
    }

    pub fn add_k1(&mut self, decl: &k1::Decl) -> Result<std::ops::Range<u32>> {
        match decl {
            k1::Decl::Axiom { univ_params, ty } => {
                let ty = self.base.import(ty)?;
                let id = self.base.add_metered(*univ_params, Decl::Axiom(ty), &mut self.fuel)?;
                Ok(id..id + 1)
            }
            k1::Decl::Def { univ_params, ty, body, reducible: true } => {
                let ty = self.base.import(ty)?;
                let body = self.base.import(body)?;
                let id = self.base.add_metered(*univ_params, Decl::Def(ty, body), &mut self.fuel)?;
                Ok(id..id + 1)
            }
            k1::Decl::Def { univ_params, ty, body, reducible: false } => {
                let ty_id = self.base.import(ty)?;
                let slot = self.base.add_metered(*univ_params, Decl::Axiom(ty_id), &mut self.fuel)?;
                self.theorems.push(DeferredTheorem {
                    slot,
                    univ_params: *univ_params,
                    ty: ty_id,
                    body: DeferredBody::Expr(body.clone()),
                });
                Ok(slot..slot + 1)
            }
            k1::Decl::IndBlock(_) | k1::Decl::CoInd(_) => self.add_nominal(decl),
        }
    }

    /// Decode a wire-encoded local declaration into the prefix, deferring opaque
    /// theorem proof bodies until [Self::finish].
    pub fn add_local(
        &mut self,
        signature: &[u8],
        body: Option<Vec<u8>>,
        slots: &Arc<[u32]>,
        reducible: bool,
        module_opaque: bool,
    ) -> Result<u32> {
        let mut local = |id: u32| slots.get(id as usize).copied().ok_or(Error::Unknown(id));
        let (params, Decl::Axiom(ty)) = self.base.decode_local(signature, &mut local)?
            else { return Err(Error::Wire) };
        match body {
            None => self.base.add_metered(params, Decl::Axiom(ty), &mut self.fuel),
            Some(bytes) if reducible || module_opaque => {
                let (arity, d) = self.base.decode_local(&bytes, &mut local)?;
                let (actual, b) = match d {
                    Decl::Def(t, b) if reducible => (t, b),
                    Decl::Theorem(t, b) if module_opaque => (t, b),
                    _ => return Err(Error::Wire),
                };
                if arity != params || !self.base.equal(actual, ty) {
                    return Err(Error::Mismatch);
                }
                self.base.add_metered(params, Decl::Def(ty, b), &mut self.fuel)
            }
            Some(bytes) => {
                let slot = self.base.add_metered(params, Decl::Axiom(ty), &mut self.fuel)?;
                self.theorems.push(DeferredTheorem {
                    slot,
                    univ_params: params,
                    ty,
                    body: DeferredBody::Wire { bytes, slots: Arc::clone(slots) },
                });
                Ok(slot)
            }
        }
    }

    pub fn finish(self, threads: usize) -> Result<Doubts> {
        let Self { mut base, theorems, .. } = self;
        let mut total = base.doubts.unwrap_or_default();
        if theorems.is_empty() {
            return Ok(total);
        }
        let workers = threads.max(1).min(theorems.len());
        base.vm_open_code.clear();
        base.vm_open_max = 0;
        let mut arenas: Vec<Arena> = (1..workers).map(|_| {
            let mut db = base.copy();
            db.doubts = Some(Doubts::default());
            db
        }).collect();
        base.doubts = Some(Doubts::default());
        arenas.insert(0, base);
        let results: Vec<Result<Doubts>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for (w, mut db) in arenas.into_iter().enumerate() {
                let theorems = &theorems;
                handles.push(k1::nesting::spawn(scope, move || {
                    let mut fuel = Fuel::new(u64::MAX);
                    // Iterate strided theorems in reverse so `slot` decreases monotonically,
                    // allowing O(1) prefix truncation to match the exact prior-slot view.
                    for thm in theorems.iter().skip(w).step_by(workers).rev() {
                        db.prefix.truncate(thm.slot as usize);
                        db.vm_code.retain(|&id, _| (id as usize) < thm.slot as usize);
                        db.vm_open_code.clear();
                        db.vm_open_max = 0;
                        let cp = db.checkpoint();
                        let res = match &thm.body {
                            DeferredBody::Expr(expr) => db.import(expr).and_then(|body_id| {
                                db.check_theorem_body(thm.univ_params, thm.ty, body_id, &mut fuel)
                            }),
                            DeferredBody::Wire { bytes, slots } => {
                                let mut local = |id: u32| slots.get(id as usize).copied().ok_or(Error::Unknown(id));
                                db.decode_local(bytes, &mut local).and_then(|(arity, d)| match d {
                                    Decl::Theorem(actual, body_id)
                                        if arity == thm.univ_params && db.equal(actual, thm.ty) =>
                                    {
                                        db.check_theorem_body(thm.univ_params, thm.ty, body_id, &mut fuel)
                                    }
                                    Decl::Theorem(..) => Err(Error::Mismatch),
                                    _ => Err(Error::Wire),
                                })
                            }
                        };
                        db.rewind(cp)?;
                        res?;
                    }
                    Ok(db.doubts.unwrap_or_default())
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
        });
        for res in results {
            let d = res?;
            total.types += d.types;
            total.calls += d.calls;
            total.computed += d.computed;
            total.unfinished += d.unfinished;
            total.vm_checks += d.vm_checks;
        }
        Ok(total)
    }
}

/// Check a slice of K1 declarations with [Arena::doubts] active, rewinding each
/// theorem's proof nodes after checking it and verifying theorem proofs in
/// parallel across `threads` workers.
pub fn check_decls_doubting(decls: &[k1::Decl], threads: usize) -> Result<Doubts> {
    let mut doubting = Doubting::new();
    for decl in decls {
        doubting.add_k1(decl)?;
    }
    doubting.finish(threads)
}


impl Arena {
    /// Replay into a fresh arena, retaining the checked prefix for queries.
    pub fn from_wire(bytes: &[u8], limits: Limits, intern: bool) -> Result<Self> {
        let mut db = Self::new(intern);
        db.no_fact_cache = true;
        check_wire(bytes, limits, &mut db, false)?;
        Ok(db)
    }
}

fn check_wire(bytes: &[u8], limits: Limits, db: &mut Arena, adaptive: bool) -> Result<usize> {
    let mut r = Reader::new(bytes, limits, db, None, adaptive)?;
    let n = r.declarations()? as usize;
    let mut items = Vec::with_capacity(n.min(4096));
    for _ in 0..n {
        items.push(r.decl()?);
    }
    r.finish()?;
    let mut fuel = Fuel::new(limits.fuel);
    let mut axioms = 0;
    for item in items {
        match item {
            Item::Simple(params, d) => {
                axioms += usize::from(matches!(d, Decl::Axiom(_)));
                db.add_metered(params, d, &mut fuel)?;
            }
            Item::Ind(b) => {
                db.add_ind_metered(&b, &mut fuel)?;
            }
            Item::CoInd(b) => {
                db.add_coind_metered(&b, &mut fuel)?;
            }
        }
    }
    Ok(axioms)
}

impl Arena {
    /// Decode one untrusted module declaration, relocating Const IDs through
    /// `slot`. Call add after checking the pinned signature.
    pub fn decode_local(&mut self, bytes: &[u8], slot: &mut dyn FnMut(u32) -> Result<u32>) -> Result<(u16, Decl)> {
        let mut r = Reader::new(bytes, Limits::default(), self, Some(slot), false)?;
        if r.declarations()? != 1 {
            return Err(Error::Wire);
        }
        let Item::Simple(params, d) = r.decl()? else {
            return Err(Error::Wire);
        };
        r.finish()?;
        Ok((params, d))
    }
}

enum Item {
    Simple(u16, Decl),
    Ind(IndBlock),
    CoInd(CoIndDecl),
}

struct Reader<'a> {
    data: &'a [u8],
    limits: Limits,
    nodes: Vec<(ExprId, u32)>,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], limits: Limits, db: &mut Arena, mut slot: Option<&mut dyn FnMut(u32) -> Result<u32>>, mut adaptive: bool) -> Result<Self> {
        let mut r = Self {
            data: bytes.strip_prefix(b"K1\0\x02").ok_or(Error::Wire)?,
            limits,
            nodes: Vec::new(),
        };
        let count = r.u32()?;
        if count > limits.nodes {
            return Err(Error::Wire);
        }
        r.nodes.reserve(count as usize);
        let mut args_buf = Vec::new();
        for _ in 0..count {
            // Tag::ALL follows the K1 v2 discriminants.
            let tag = *Tag::ALL.get(r.byte()? as usize).ok_or(Error::Wire)?;
            // Sorts and eliminators signal instantiation, substitution and
            // reduction work. Stay flat on simple opaque application DAGs.
            // Earlier nodes remain valid: a missed duplicate only loses a
            // cache hit. This partial index never escapes private replay.
            if adaptive && matches!(tag, Sort | ElimNat | J) {
                db.intern = Some(HashMap::default());
                adaptive = false;
            }
            let mut depth = 1;
            let id = match tag {
                Var => db.var(r.u32()?)?,
                NatLit => db.literal(r.u64()?)?,
                NatBig => {
                    let words = r.list(Self::u64)?;
                    if words.len() < 2 { return Err(Error::Wire); }
                    db.number(&words)?
                }
                Const => {
                    let mut id = r.u32()?;
                    if let Some(slot) = &mut slot { id = slot(id)?; }
                    let n = r.count()? as usize;
                    args_buf.clear();
                    for _ in 0..n {
                        let lvl = r.level()?;
                        args_buf.push(db.intern_level(&lvl)?.0);
                    }
                    db.push(Const, [id, 0, 0, 0], &args_buf)?
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    let level = db.intern_level(&r.level()?)?;
                    db.at_level(tag, level)?
                }
                _ => {
                    let mut row = [0; 4];
                    for slot in &mut row[..tag.arity()] {
                        let (child, d) = r.reference()?;
                        depth = depth.max(d + 1);
                        *slot = child.0;
                    }
                    // Match k1::wire, including unreachable nodes.
                    if depth as usize > k1::nesting::limit() {
                        return Err(Error::Wire);
                    }
                    db.push(tag, row, &[])?
                }
            };
            r.nodes.push((id, depth));
        }
        Ok(r)
    }

    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (value, tail) = self.data.split_first_chunk().ok_or(Error::Wire)?;
        self.data = tail;
        Ok(*value)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take::<1>()?[0])
    }
    fn u16(&mut self) -> Result<u16> {
        Ok(u16::from_le_bytes(self.take()?))
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn finish(self) -> Result<()> {
        if self.data.is_empty() {
            Ok(())
        } else {
            Err(Error::Wire)
        }
    }
    fn count(&mut self) -> Result<u32> {
        let n = self.u32()?;
        self.limits.elements = self.limits.elements.checked_sub(n).ok_or(Error::Wire)?;
        Ok(n)
    }
    fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = Vec::new();
        for _ in 0..self.count()? {
            out.push(read(self)?);
        }
        Ok(out)
    }
    fn level(&mut self) -> Result<LevelExpr> {
        let floor = self.u64()?;
        let n = self.count()?;
        if n == 0 {
            return Ok(LevelExpr::constant(floor));
        }
        let mut last = None;
        let mut rows = Vec::with_capacity(n as usize);
        for _ in 0..n {
            self.limits.offsets = self.limits.offsets.checked_sub(1).ok_or(Error::Wire)?;
            let p = self.u16()?;
            let k = self.u64()?;
            if p == u16::MAX || k > floor || last.is_some_and(|prev| prev >= p) {
                return Err(Error::Level);
            }
            last = Some(p);
            rows.push([u32::from(p), 0, k as u32, (k >> 32) as u32]);
        }
        wire::decode_level(&rows, floor).ok_or(Error::Level)
    }
    fn reference(&mut self) -> Result<(ExprId, u32)> {
        let id = self.u32()?;
        self.nodes.get(id as usize).copied().ok_or(Error::Wire)
    }
    fn expr(&mut self) -> Result<ExprId> {
        Ok(self.reference()?.0)
    }
    fn fields(&mut self) -> Result<Vec<FieldDecl>> {
        self.list(|r| match r.byte()? {
            0 => Ok(FieldDecl::Plain(r.expr()?)),
            1 => Ok(FieldDecl::Rec {
                member: r.u16()?,
                tele: r.list(Self::expr)?,
                indices: r.list(Self::expr)?,
            }),
            _ => Err(Error::Wire),
        })
    }
    fn declarations(&mut self) -> Result<u32> {
        let n = self.count()?;
        if n > self.limits.declarations {
            return Err(Error::Wire);
        }
        Ok(n)
    }
    fn decl(&mut self) -> Result<Item> {
        let tag = self.byte()?;
        let univ_params = self.u16()?;
        Ok(match tag {
            0 => Item::Simple(univ_params, Decl::Axiom(self.expr()?)),
            1 => {
                let ty = self.expr()?;
                let body = self.expr()?;
                Item::Simple(
                    univ_params,
                    match self.byte()? {
                        0 => Decl::Theorem(ty, body),
                        1 => Decl::Def(ty, body),
                        _ => return Err(Error::Wire),
                    },
                )
            }
            2 => Item::Ind(IndBlock {
                eta: match self.byte()? { 0 => false, 1 => true, _ => return Err(Error::Wire) },
                univ_params,
                params: self.list(Self::expr)?,
                members: self.list(|r| {
                    Ok(IndDecl {
                        indices: r.list(Self::expr)?,
                        sort: r.level()?,
                        ctors: r.list(|r| {
                            Ok(CtorDecl {
                                fields: r.fields()?,
                                result_indices: r.list(Self::expr)?,
                            })
                        })?,
                    })
                })?,
            }),
            3 => Item::CoInd(CoIndDecl {
                univ_params,
                params: self.list(Self::expr)?,
                indices: self.list(Self::expr)?,
                sort: self.level()?,
                fields: self.fields()?,
            }),
            _ => return Err(Error::Wire),
        })
    }
}

#[test]
fn adaptive_index_is_private_and_preserves_rejection() {
    use k1::Node as N;
    let n = N::Nat.expr();
    let plain = k1::Decl::Def {
        univ_params: 0,
        ty: n.clone(),
        body: N::Zero.expr(),
        reducible: false,
    };
    let mut ds = vec![plain.clone()];
    for indexed in [false, true] {
        if indexed {
            ds.push(k1::Decl::Def {
                univ_params: 0,
                ty: N::Sort(LevelExpr::zero()).expr(),
                body: n.clone(),
                reducible: true,
            });
            ds.push(plain.clone());
        }
        let bytes = k1::wire::encode(&ds).unwrap();
        let limits = Limits::default();
        let mut db = Arena { skip_hashes: true, ..Arena::default() };
        assert_eq!(check_wire(&bytes, limits, &mut db, true), Ok(0));
        assert_eq!(db.intern.is_some(), indexed);
        assert!(db.hashes.is_empty());
        let retained = Arena::from_wire(&bytes, limits, false).unwrap();
        assert!(retained.intern.is_none());
        assert_eq!(retained.nodes.len(), retained.hashes.len());
        assert_eq!(replay(&bytes, limits), Ok((ds.len(), 0)));
    }
    ds.push(k1::Decl::Def {
        univ_params: 0,
        ty: n.clone(),
        body: n,
        reducible: false,
    });
    let bytes = k1::wire::encode(&ds).unwrap();
    let limits = Limits::default();
    assert!(k1::wire::replay(&bytes, limits).is_err());
    assert_eq!(replay(&bytes, limits), Err(Error::Mismatch));
}

#[test]
fn doubting_enforces_exact_prefix_and_rejects_bad_proofs() {
    use k1::Node as N;
    let nat = N::Nat.expr();
    let zero = N::Zero.expr();
    let one = N::Succ(zero.clone()).expr();
    let v0 = N::Var(0).expr();
    let id_fn = N::Lam(nat.clone(), v0.clone()).expr();
    let eq_zero = N::Id(nat.clone(), N::App(id_fn.clone(), zero.clone()).expr(), zero.clone()).expr();
    let thm_ok = k1::Decl::Def {
        univ_params: 0,
        ty: eq_zero.clone(),
        body: N::Refl(nat.clone(), zero.clone()).expr(),
        reducible: false,
    };
    let def_one = k1::Decl::Def {
        univ_params: 0,
        ty: nat.clone(),
        body: one.clone(),
        reducible: true,
    };
    // Valid sequence: two theorems separated by a def, checked on multiple threads.
    let valid = vec![
        thm_ok.clone(),
        def_one.clone(),
        k1::Decl::Def {
            univ_params: 0,
            ty: N::Id(nat.clone(), N::Const(1, vec![]).expr(), one.clone()).expr(),
            body: N::Refl(nat.clone(), one.clone()).expr(),
            reducible: false,
        },
    ];
    let doubts = check_decls_doubting(&valid, 2).unwrap();
    assert_eq!(doubts.unfinished, 0);

    // Forward reference: slot 0's theorem proof cannot reference slot 1!
    let forward = vec![
        k1::Decl::Def {
            univ_params: 0,
            ty: nat.clone(),
            body: N::Const(1, vec![]).expr(),
            reducible: false,
        },
        def_one.clone(),
    ];
    assert_eq!(check_decls_doubting(&forward, 2), Err(Error::Unknown(1)));

    // Bad proof in wire-streaming mode must be rejected.
    let mut d = Doubting::new();
    let sig = k1::wire::encode(&[k1::Decl::Axiom { univ_params: 0, ty: nat.clone() }]).unwrap();
    let bad = k1::wire::encode(&[k1::Decl::Def {
        univ_params: 0,
        ty: nat.clone(),
        body: nat,
        reducible: false,
    }]).unwrap();
    let slots: Arc<[u32]> = Arc::from([]);
    d.add_local(&sig, Some(bad), &slots, false, false).unwrap();
    assert_eq!(d.finish(2), Err(Error::Mismatch));
}

