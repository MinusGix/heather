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
    db.no_fact_cache = true;
    db.doubts = Some(Doubts::default());
    check_wire(bytes, limits, &mut db, false)?;
    Ok(db.doubts.unwrap_or_default())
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
    let mut fuel = Fuel::new(limits.fuel);
    let mut axioms = 0;
    for _ in 0..r.declarations()? {
        match r.decl()? {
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
    r.finish()?;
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
                    let args = r.list(|r| Ok(db.intern_level(&r.level()?)?.0))?;
                    db.push(Const, [id, 0, 0, 0], &args)?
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
        let mut last = None;
        let rows = self.list(|r| {
            r.limits.offsets = r.limits.offsets.checked_sub(1).ok_or(Error::Wire)?;
            let p = r.u16()?;
            let k = r.u64()?;
            if p == u16::MAX || k > floor || last.is_some_and(|prev| prev >= p) {
                return Err(Error::Level);
            }
            last = Some(p);
            Ok([u32::from(p), 0, k as u32, (k >> 32) as u32])
        })?;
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
