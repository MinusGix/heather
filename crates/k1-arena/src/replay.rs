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
    let mut db = Arena { skip_hashes: true, ..Arena::default() };
    let axioms = check_wire(bytes, limits, &mut db, true)?;
    Ok((db.prefix.len(), axioms))
}

/// Select expression interning explicitly for a complete wire replay.
pub fn replay_with_interning(bytes: &[u8], limits: Limits, intern: bool) -> Result<(usize, usize)> {
    let mut db = Arena::new(intern);
    db.skip_hashes = !intern;
    let axioms = check_wire(bytes, limits, &mut db, false)?;
    Ok((db.prefix.len(), axioms))
}

/// Temporary: the outcome and time of one declaration under each evaluator.
pub struct Compared {
    pub entry: usize,
    pub old: (Option<Error>, std::time::Duration),
    pub lazy: (Option<Error>, std::time::Duration),
}
/// Temporary: check every declaration twice, with `fuel` each time. Stops at
/// the first one the old evaluator refuses, since later ones depend on it.
pub fn compare(bytes: &[u8], limits: Limits, each: u64, mut report: impl FnMut(Compared)) -> Result<()> {
    let mut dbs = [Arena::new(true), Arena::new(true)];
    (dbs[0].lazy, dbs[1].lazy) = (false, true);
    let [a, b] = &mut dbs;
    let mut left = Reader::new(bytes, limits, a, None, false)?;
    let mut right = Reader::new(bytes, limits, b, None, false)?;
    right.declarations()?;
    for entry in 0..left.declarations()? {
        let run = |r: &mut Reader<'_>, db: &mut Arena| -> Result<(Option<Error>, std::time::Duration)> {
            let item = r.decl()?;
            let start = std::time::Instant::now();
            let e = match &item {
                Item::Simple(params, d) => db.add(*params, *d, each).map(|_| ()),
                Item::Ind(b) => db.add_ind(b, each).map(|_| ()),
                Item::CoInd(b) => db.add_coind(b, each).map(|_| ()),
            }.err();
            let time = start.elapsed();
            // Assume the statement so that later declarations keep their slots.
            if e.is_some() && let Item::Simple(params, Decl::Def(t, _) | Decl::Theorem(t, _)) = item {
                db.add(params, Decl::Axiom(t), u64::MAX)?;
            }
            Ok((e, time))
        };
        let old = run(&mut left, a)?;
        let lazy = run(&mut right, b)?;
        report(Compared { entry: entry as usize, old, lazy });
    }
    Ok(())
}

/// Temporary: damage each declaration `count` times and compare verdicts.
/// Reports (entry, attempt, old, lazy). Nothing damaged is ever published.
pub fn compare_damaged(
    bytes: &[u8], limits: Limits, each: u64, count: u64, seed: u64,
    mut report: impl FnMut(usize, u64, Option<Error>, Option<Error>),
) -> Result<()> {
    let mut dbs = [Arena::new(true), Arena::new(true)];
    (dbs[0].lazy, dbs[1].lazy) = (false, true);
    let [a, b] = &mut dbs;
    let mut left = Reader::new(bytes, limits, a, None, false)?;
    let mut right = Reader::new(bytes, limits, b, None, false)?;
    right.declarations()?;
    for entry in 0..left.declarations()? {
        let run = |r: &mut Reader<'_>, db: &mut Arena| -> Result<Vec<Option<Error>>> {
            let mut out = vec![];
            match r.decl()? {
                Item::Simple(params, d) => {
                    if let Decl::Def(ty, body) | Decl::Theorem(ty, body) = d {
                        for k in 0..count {
                            let mut rng = Rng((seed ^ (u64::from(entry) << 32 | k)).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
                            let cp = db.checkpoint();
                            let (mut t, mut b) = (ty, body);
                            let spare = if rng.below(2) == 0 { ty } else { body };
                            let spare = db.pick(spare, &mut rng);
                            if rng.below(4) == 0 { t = db.damage(t, spare, &mut rng)?; } else { b = db.damage(b, spare, &mut rng)?; }
                            let verdict = if (t, b) == (ty, body) { None } else {
                                db.verdict(params, t, b, each)
                            };
                            db.rewind(cp)?;
                            out.push(verdict);
                        }
                    }
                    db.add(params, d, u64::MAX)?;
                }
                Item::Ind(b) => { db.add_ind(&b, u64::MAX)?; }
                Item::CoInd(b) => { db.add_coind(&b, u64::MAX)?; }
            }
            Ok(out)
        };
        let (old, lazy) = (run(&mut left, a)?, run(&mut right, b)?);
        for (k, (x, y)) in old.into_iter().zip(lazy).enumerate() { report(entry as usize, k as u64, x, y); }
    }
    Ok(())
}
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}
impl Arena {
    fn pick(&self, mut e: ExprId, rng: &mut Rng) -> ExprId {
        loop {
            let kids: Vec<_> = self.node(e).children().collect();
            if kids.is_empty() || rng.below(6) == 0 { return e; }
            e = kids[rng.below(kids.len() as u64) as usize];
        }
    }
    fn damage(&mut self, e: ExprId, spare: ExprId, rng: &mut Rng) -> Result<ExprId> {
        let mut n = self.node(e);
        let k = n.tag.arity();
        if k > 0 && rng.below(8) != 0 {
            // Prefer the last operand, so long spines are reached in depth.
            let i = rng.below(k as u64) as usize;
            n.operands[i] = self.damage(ExprId(n.operands[i]), spare, rng)?.0;
            return self.push(n.tag, n.operands, &[]);
        }
        match (n.tag, rng.below(4)) {
            (Var, 0 | 1) => return self.var(n.operands[0] + 1),
            (Var, 2) if n.operands[0] > 0 => return self.var(n.operands[0] - 1),
            (Zero, 0 | 1) => return self.literal(1),
            (NatLit, 0..=2) => return self.literal(wide(n.operands[0], n.operands[1]) + 1),
            (Const, 0..=2) => {
                let args = self.arguments(n).to_vec();
                let step = if rng.below(2) == 0 { 1 } else { u32::MAX };
                return self.push(Const, [n.operands[0].wrapping_add(step), 0, 0, 0], &args);
            }
            (_, 0) if k > 0 => return Ok(ExprId(n.operands[rng.below(k as u64) as usize])),
            (_, 1) if k > 1 => {
                let (i, j) = (rng.below(k as u64) as usize, rng.below(k as u64) as usize);
                n.operands.swap(i, j);
                return self.push(n.tag, n.operands, &[]);
            }
            _ => {}
        }
        Ok(spare)
    }
}

impl Arena {
    /// Replay into a fresh arena, retaining the checked prefix for queries.
    pub fn from_wire(bytes: &[u8], limits: Limits, intern: bool) -> Result<Self> {
        let mut db = Self::new(intern);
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
    /// the owner's slot map. Call add after checking the pinned signature.
    pub fn decode_local(&mut self, bytes: &[u8], slots: &[u32]) -> Result<(u16, Decl)> {
        let mut r = Reader::new(bytes, Limits::default(), self, Some(slots), false)?;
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
    nodes: Vec<(ExprId, u8)>,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], limits: Limits, db: &mut Arena, slots: Option<&[u32]>, mut adaptive: bool) -> Result<Self> {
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
                db.intern = Some(HashMap::new());
                adaptive = false;
            }
            let mut depth = 1;
            let id = match tag {
                Var => db.var(r.u32()?)?,
                NatLit => db.literal(r.u64()?)?,
                Const => {
                    let mut id = r.u32()?;
                    if let Some(map) = slots {
                        id = *map.get(id as usize).ok_or(Error::Unknown(id))?;
                    }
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
                    // Match k1::expr::MAX_DEPTH, including unreachable nodes.
                    if depth > 160 {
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
    fn reference(&mut self) -> Result<(ExprId, u8)> {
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
