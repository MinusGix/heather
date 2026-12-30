//! Exact-structural process-wide table of declarations checked by any `Arena`.
//!
//! When a module imports a declaration or nominal block that another `Arena`
//! in this process already checked, the kernel can accept and publish it
//! without repeating type checking, provided:
//! - The canonical syntax DAG of the declaration (including universe parameter
//!   arity, declaration kind, and level expressions) matches byte-for-byte.
//! - Every referenced `Const` slot is strictly before the destination slot,
//!   is non-vacant, and carries the exact same [`FactRef`] as when checked.
//! - Distinct `Const` slots stay distinct and shared `Const` slots stay shared
//!   (a strict bijection between referenced slots, enforced by numbering each
//!   distinct slot in order of first appearance).
//! - The caller's remaining `Fuel` is at least the step count taken by the
//!   original check, and the same steps are charged to `fuel` and `Arena::steps`.
//! - Neither `Arena::doubts` nor `tally` is active.
//!
//! Hashes select the shard and bucket only; lookup compares full canonical
//! bytes and dependency `FactRef` arrays for exact equality.
use super::*;
use k1::LevelExpr;
use std::sync::{
    OnceLock, RwLock,
    atomic::{AtomicU64, AtomicUsize, Ordering},
};

const SHARDS: usize = 64;
const END: u8 = u8::MAX;
const KIND_AXIOM: u8 = 0;
const KIND_DEF: u8 = 1;
const KIND_THEOREM: u8 = 2;
const KIND_IND: u8 = 3;
const KIND_COIND: u8 = 4;

/// Skip caching giant theorem proof bodies (imports almost always take the
/// theorem's `Axiom` signature, which is still cached separately).
const MAX_THEOREM_BYTES: usize = 16 << 10;
const MAX_ENTRY_BYTES: usize = 2 << 20;
const MAX_TABLE_BYTES: usize = 256 << 20;

/// Fast arithmetic or word shortcut justified for a `Def`, relative to its
/// canonical constant numbering (`scratch.constants`).
#[derive(Clone, Copy)]
enum CanonOp {
    None,
    Mul,
    Pow,
    DivMod,
    Digit,
    Word { family_place: u32, op: check::words::WordOp },
}

/// Exact structural identity of a published declaration entry (or member of a
/// nominal block) within this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::arena) struct FactRef {
    pub id: u64,
    pub offset: u16,
}

#[derive(Default)]
pub(in crate::arena) struct FactScratch {
    bytes: Vec<u8>,
    places: Vec<u32>,
    base: u32,
    next: u32,
    constants: Vec<u32>,
    deps: Vec<FactRef>,
    listed: HashMap<u32, u32>,
    pending: Vec<E>,
}

struct StoredFact {
    bytes: Box<[u8]>,
    deps: Box<[FactRef]>,
    id: u64,
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
}

struct FactTable {
    next_id: AtomicU64,
    stored_bytes: AtomicUsize,
    shards: [RwLock<HashMap<u64, Vec<StoredFact>>>; SHARDS],
}

static TABLE: OnceLock<FactTable> = OnceLock::new();

fn table() -> &'static FactTable {
    TABLE.get_or_init(|| FactTable {
        next_id: AtomicU64::new(1),
        stored_bytes: AtomicUsize::new(0),
        shards: std::array::from_fn(|_| RwLock::new(HashMap::default())),
    })
}

fn fresh_id() -> u64 {
    table().next_id.fetch_add(1, Ordering::Relaxed)
}

fn bucket_hash(bytes: &[u8], deps: &[FactRef]) -> u64 {
    let mut h = k1::hash::Fixed::default();
    bytes.hash(&mut h);
    deps.hash(&mut h);
    h.finish()
}

struct LookupHit {
    id: u64,
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
}

fn lookup(bytes: &[u8], deps: &[FactRef]) -> Option<LookupHit> {
    let t = table();
    let h = bucket_hash(bytes, deps);
    let shard = &t.shards[(h as usize) & (SHARDS - 1)];
    let guard = shard.read().ok()?;
    let list = guard.get(&h)?;
    list.iter()
        .find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps)
        .map(|f| LookupHit { id: f.id, steps: f.steps, op: f.op, block: f.block.clone() })
}

fn insert(
    bytes: &[u8],
    deps: &[FactRef],
    steps: u64,
    op: Option<CanonOp>,
    block: Option<Arc<BlockTemplate>>,
) -> u64 {
    let t = table();
    let size = bytes.len() + std::mem::size_of_val(deps) + block.as_ref().map_or(0, |b| b.approx_bytes());
    if size > MAX_ENTRY_BYTES {
        return fresh_id();
    }
    let h = bucket_hash(bytes, deps);
    let shard = &t.shards[(h as usize) & (SHARDS - 1)];
    // Fast read check before taking the write lock.
    if let Ok(guard) = shard.read()
        && let Some(list) = guard.get(&h)
        && let Some(found) = list.iter().find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps)
    {
        return found.id;
    }
    if t.stored_bytes.load(Ordering::Relaxed) + size > MAX_TABLE_BYTES {
        return fresh_id();
    }
    let Ok(mut guard) = shard.write() else {
        return fresh_id();
    };
    let list = guard.entry(h).or_default();
    if let Some(found) = list.iter().find(|f| f.bytes.as_ref() == bytes && f.deps.as_ref() == deps) {
        return found.id;
    }
    let id = fresh_id();
    t.stored_bytes.fetch_add(size, Ordering::Relaxed);
    list.push(StoredFact {
        bytes: bytes.into(),
        deps: deps.into(),
        id,
        steps,
        op,
        block,
    });
    id
}

#[derive(Clone)]
struct CanonNode {
    tag: Tag,
    operands: [u32; 4],
    is_inside: bool,
    arg_start: u32,
    arg_len: u32,
}

#[derive(Clone)]
enum CanonField {
    Plain(u32),
    Rec {
        member: u16,
        tele: Vec<u32>,
        indices: Vec<u32>,
    },
}

#[derive(Clone)]
enum CanonKind {
    Ind,
    Struct { params: usize, fields: usize },
    StructProj { ctor_off: u32, params: usize, field: usize },
    CoInd,
    Ctor { rec_off: u32, minor: usize, fields: Vec<CanonField> },
    Rec { first_off: u32, params: usize, prefix: usize, indices: usize },
    Corec { params: usize, fields: usize },
    Proj { corec_off: u32, target: usize, field: usize, shape: CanonField },
}

#[derive(Clone)]
struct CanonEntry {
    params: u16,
    ty: u32,
    kind: CanonKind,
}

struct BlockTemplate {
    levels: Vec<LevelExpr>,
    nodes: Vec<CanonNode>,
    args: Vec<u32>,
    entries: Vec<CanonEntry>,
}

impl BlockTemplate {
    fn approx_bytes(&self) -> usize {
        self.levels.len() * 32
            + self.nodes.len() * size_of::<CanonNode>()
            + self.args.len() * 4
            + self.entries.len() * 64
    }
}

/// Captures the canonical form of a declaration or nominal block relative to an
/// arena's committed prefix before `limit`.
struct Encoder<'a> {
    db: &'a Arena,
    limit: u32,
    max_bytes: usize,
    scratch: &'a mut FactScratch,
}

impl<'a> Encoder<'a> {
    fn start(db: &'a Arena, scratch: &'a mut FactScratch, limit: u32, max_bytes: usize) -> Self {
        scratch.bytes.clear();
        scratch.constants.clear();
        scratch.deps.clear();
        scratch.listed.clear();
        scratch.pending.clear();
        if scratch.places.len() < db.nodes.len() {
            scratch.places.resize(db.nodes.len(), 0);
        }
        scratch.base = scratch.base.wrapping_add(std::mem::take(&mut scratch.next));
        if scratch.base.checked_add(db.nodes.len() as u32 + 1).is_none() {
            scratch.places.fill(0);
            scratch.base = 0;
        }
        Self { db, limit, max_bytes, scratch }
    }

    fn number(&mut self, n: impl Into<u64>) {
        let mut n = n.into();
        while n > 127 {
            self.scratch.bytes.push(n as u8 | 128);
            n >>= 7;
        }
        self.scratch.bytes.push(n as u8);
    }

    fn level_expr(&mut self, l: &LevelExpr) {
        self.number(l.floor());
        self.number(l.offsets().len() as u64);
        for &(p, k) in l.offsets() {
            self.number(p);
            self.number(k);
        }
    }

    fn level(&mut self, l: u32) -> bool {
        let Some(l) = self.db.levels.get(l as usize) else { return false };
        self.level_expr(l);
        true
    }

    fn place(&self, e: E) -> Option<u32> {
        self.scratch.places[e.0 as usize]
            .checked_sub(self.scratch.base)
            .filter(|&n| n > 0)
    }

    fn term(&mut self, root: E) -> bool {
        self.scratch.pending.push(root);
        while let Some(&e) = self.scratch.pending.last() {
            if self.scratch.bytes.len() > self.max_bytes {
                self.scratch.pending.clear();
                return false;
            }
            if self.place(e).is_some() {
                self.scratch.pending.pop();
                continue;
            }
            let node = self.db.node(e);
            let waiting = self.scratch.pending.len();
            for x in node.children() {
                if self.place(x).is_none() {
                    self.scratch.pending.push(x);
                }
            }
            if self.scratch.pending.len() != waiting {
                continue;
            }
            self.scratch.pending.pop();
            self.scratch.next += 1;
            self.scratch.bytes.push(node.tag as u8);
            let [a, b, ..] = node.operands;
            match node.tag {
                Var => self.number(a),
                NatLit => self.number(wide(a, b)),
                Const => {
                    if a >= self.limit {
                        self.scratch.pending.clear();
                        return false;
                    }
                    let place = match self.scratch.listed.get(&a) {
                        Some(&p) => p,
                        None => {
                            let Some(entry) = self.db.prefix.get(a as usize) else {
                                self.scratch.pending.clear();
                                return false;
                            };
                            let Some(fact) = entry.fact else {
                                self.scratch.pending.clear();
                                return false;
                            };
                            let p = self.scratch.constants.len() as u32;
                            self.scratch.listed.insert(a, p);
                            self.scratch.constants.push(a);
                            self.scratch.deps.push(fact);
                            p
                        }
                    };
                    let levels = self.db.arguments(node);
                    self.number(place);
                    self.number(levels.len() as u64);
                    for &l in levels {
                        if !self.level(l) {
                            self.scratch.pending.clear();
                            return false;
                        }
                    }
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.number(words.len() as u64);
                    for &w in words {
                        self.number(w);
                    }
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    if !self.level(a) {
                        self.scratch.pending.clear();
                        return false;
                    }
                }
                _ => {
                    for x in node.children() {
                        let back = self.scratch.next - self.place(x).unwrap();
                        self.number(back);
                    }
                }
            }
            self.scratch.places[e.0 as usize] = self.scratch.base + self.scratch.next;
        }
        self.scratch.bytes.push(END);
        let back = self.scratch.next - self.place(root).unwrap();
        self.number(back);
        self.scratch.bytes.len() <= self.max_bytes
    }

    fn terms(&mut self, xs: &[E]) -> bool {
        self.number(xs.len() as u64);
        xs.iter().all(|&x| self.term(x))
    }

    fn fields(&mut self, fields: &[check::FieldDecl]) -> bool {
        self.number(fields.len() as u64);
        for f in fields {
            match f {
                check::FieldDecl::Plain(ty) => {
                    self.scratch.bytes.push(0);
                    if !self.term(*ty) { return false; }
                }
                check::FieldDecl::Rec { member, tele, indices } => {
                    self.scratch.bytes.push(1);
                    self.number(*member);
                    if !self.terms(tele) || !self.terms(indices) { return false; }
                }
            }
        }
        true
    }

    fn simple(&mut self, params: u16, decl: check::Decl) -> bool {
        let kind = match decl {
            check::Decl::Axiom(_) => KIND_AXIOM,
            check::Decl::Def(..) => KIND_DEF,
            check::Decl::Theorem(..) => KIND_THEOREM,
        };
        self.scratch.bytes.push(kind);
        self.number(params);
        match decl {
            check::Decl::Axiom(ty) => self.term(ty),
            check::Decl::Def(ty, body) | check::Decl::Theorem(ty, body) => {
                self.term(ty) && self.term(body)
            }
        }
    }

    fn ind(&mut self, b: &check::IndBlock) -> bool {
        self.scratch.bytes.push(KIND_IND);
        self.scratch.bytes.push(u8::from(b.eta));
        self.number(b.univ_params);
        if !self.terms(&b.params) { return false; }
        self.number(b.members.len() as u64);
        for m in &b.members {
            if !self.terms(&m.indices) { return false; }
            self.level_expr(&m.sort);
            self.number(m.ctors.len() as u64);
            for c in &m.ctors {
                if !self.fields(&c.fields) || !self.terms(&c.result_indices) { return false; }
            }
        }
        self.scratch.bytes.len() <= self.max_bytes
    }

    fn coind(&mut self, b: &check::CoIndDecl) -> bool {
        self.scratch.bytes.push(KIND_COIND);
        self.number(b.univ_params);
        if !self.terms(&b.params) || !self.terms(&b.indices) { return false; }
        self.level_expr(&b.sort);
        self.fields(&b.fields) && self.scratch.bytes.len() <= self.max_bytes
    }
}

struct BlockCapture<'a> {
    db: &'a Arena,
    start: u32,
    end: u32,
    const_places: &'a HashMap<u32, u32>,
    level_map: HashMap<u32, u32>,
    node_map: HashMap<E, u32>,
    levels: Vec<LevelExpr>,
    nodes: Vec<CanonNode>,
    args: Vec<u32>,
}

impl<'a> BlockCapture<'a> {
    fn level(&mut self, l: u32) -> Option<u32> {
        if let Some(&i) = self.level_map.get(&l) {
            return Some(i);
        }
        let expr = self.db.levels.get(l as usize)?.clone();
        let i = self.levels.len() as u32;
        self.levels.push(expr);
        self.level_map.insert(l, i);
        Some(i)
    }

    fn expr(&mut self, root: E) -> Option<u32> {
        if let Some(&i) = self.node_map.get(&root) {
            return Some(i);
        }
        let mut stack = vec![root];
        while let Some(&e) = stack.last() {
            if self.node_map.contains_key(&e) {
                stack.pop();
                continue;
            }
            let node = self.db.node(e);
            let before = stack.len();
            for child in node.children() {
                if !self.node_map.contains_key(&child) {
                    stack.push(child);
                }
            }
            if stack.len() != before {
                continue;
            }
            stack.pop();
            let mut operands = [0; 4];
            let mut is_inside = false;
            let arg_start = self.args.len() as u32;
            let mut arg_len = 0u32;
            match node.tag {
                Var => operands[0] = node.operands[0],
                NatLit => {
                    operands[0] = node.operands[0];
                    operands[1] = node.operands[1];
                }
                NatBig => {
                    let words = self.db.arguments(node);
                    self.args.extend_from_slice(words);
                    arg_len = words.len() as u32;
                }
                Const => {
                    let id = node.operands[0];
                    if id >= self.start && id < self.end {
                        is_inside = true;
                        operands[0] = id - self.start;
                    } else {
                        operands[0] = *self.const_places.get(&id)?;
                    }
                    let ls = self.db.arguments(node);
                    for &l in ls {
                        let mapped = self.level(l)?;
                        self.args.push(mapped);
                    }
                    arg_len = ls.len() as u32;
                }
                Sort | Unit | Triv | Empty | SEmpty => {
                    operands[0] = self.level(node.operands[0])?;
                }
                _ => {
                    for (slot, child) in operands.iter_mut().zip(node.children()) {
                        *slot = self.node_map[&child];
                    }
                }
            }
            let idx = self.nodes.len() as u32;
            self.nodes.push(CanonNode { tag: node.tag, operands, is_inside, arg_start, arg_len });
            self.node_map.insert(e, idx);
        }
        self.node_map.get(&root).copied()
    }

    fn field(&mut self, f: &check::FieldDecl) -> Option<CanonField> {
        Some(match f {
            check::FieldDecl::Plain(ty) => CanonField::Plain(self.expr(*ty)?),
            check::FieldDecl::Rec { member, tele, indices } => CanonField::Rec {
                member: *member,
                tele: tele.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
                indices: indices.iter().map(|&e| self.expr(e)).collect::<Option<_>>()?,
            },
        })
    }

    fn capture(db: &'a Arena, range: std::ops::Range<u32>, const_places: &'a HashMap<u32, u32>) -> Option<Arc<BlockTemplate>> {
        let mut cap = Self {
            db,
            start: range.start,
            end: range.end,
            const_places,
            level_map: HashMap::default(),
            node_map: HashMap::default(),
            levels: Vec::new(),
            nodes: Vec::new(),
            args: Vec::new(),
        };
        let mut entries = Vec::with_capacity((range.end - range.start) as usize);
        for id in range.clone() {
            let entry = db.prefix.get(id as usize)?;
            if entry.body.is_some() { return None; }
            let ty = cap.expr(entry.ty)?;
            let kind = match db.kinds.get(&id)? {
                check::Kind::Ind => CanonKind::Ind,
                &check::Kind::Struct { params, fields } => CanonKind::Struct { params, fields },
                &check::Kind::StructProj { ctor, params, field } => CanonKind::StructProj {
                    ctor_off: ctor.checked_sub(range.start)?,
                    params,
                    field,
                },
                check::Kind::CoInd => CanonKind::CoInd,
                check::Kind::Ctor { rec, minor, fields } => CanonKind::Ctor {
                    rec_off: rec.checked_sub(range.start)?,
                    minor: *minor,
                    fields: fields.iter().map(|f| cap.field(f)).collect::<Option<_>>()?,
                },
                &check::Kind::Rec { first, params, prefix, indices } => CanonKind::Rec {
                    first_off: first.checked_sub(range.start)?,
                    params,
                    prefix,
                    indices,
                },
                &check::Kind::Corec { params, fields } => CanonKind::Corec { params, fields },
                check::Kind::Proj { corec, target, field, shape } => CanonKind::Proj {
                    corec_off: corec.checked_sub(range.start)?,
                    target: *target,
                    field: *field,
                    shape: cap.field(shape)?,
                },
            };
            entries.push(CanonEntry { params: entry.params, ty, kind });
        }
        Some(Arc::new(BlockTemplate {
            levels: cap.levels,
            nodes: cap.nodes,
            args: cap.args,
            entries,
        }))
    }
}

impl Arena {
    fn facts_allowed(&self) -> bool {
        !self.no_fact_cache && self.doubts.is_none() && !crate::tally::active()
    }

    /// Try to accept `decl` from the exact-structural process table without
    /// re-checking it. Returns `Ok(Some(id))` on a verified hit, `Ok(None)` on
    /// a miss (meaning the caller must run the full checker), or `Err(...)` if
    /// publishing at the next slot is impossible (e.g. gap full).
    pub(super) fn try_take_over_simple(
        &mut self,
        params: u16,
        decl: check::Decl,
        fuel: &mut Fuel,
    ) -> Result<Option<u32>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let id = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        id.checked_add(1).ok_or(Error::Overflow)?;
        let max_bytes = if matches!(decl, check::Decl::Theorem(..)) {
            MAX_THEOREM_BYTES
        } else {
            MAX_ENTRY_BYTES
        };
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, id, max_bytes).simple(params, decl);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let resolved_op = found.as_ref().and_then(|hit| hit.op).map(|op| match op {
            CanonOp::None => None,
            CanonOp::Mul => Some(check::fast::Op::Mul),
            CanonOp::Pow => Some(check::fast::Op::Pow),
            CanonOp::DivMod => Some(check::fast::Op::DivMod),
            CanonOp::Digit => Some(check::fast::Op::Digit),
            CanonOp::Word { family_place, op } => {
                Some(check::fast::Op::Word(scratch.constants[family_place as usize], op))
            }
        });
        self.fact_scratch = scratch;
        let Some(hit) = found else {
            return Ok(None);
        };
        if fuel.remaining() < hit.steps {
            return Ok(None);
        }
        if !self.prefix.fits(1) {
            return Err(Error::InvalidBlock);
        }
        let charge = usize::try_from(hit.steps).map_err(|_| Error::Fuel)?;
        fuel.charge(charge)?;
        let (ty, body, entry_fact) = match decl {
            check::Decl::Axiom(ty) => (ty, None, FactRef { id: hit.id, offset: 0 }),
            check::Decl::Def(ty, b) => (ty, Some(b), FactRef { id: hit.id, offset: 0 }),
            check::Decl::Theorem(ty, _) => {
                // Published theorems have identical semantics to `Axiom(ty)` (`body: None`).
                // Assign the `Axiom(ty)` entry fact so importers of `Axiom(ty)` share it.
                let ax_id = self.record_axiom_fact(id, params, ty, hit.steps);
                (ty, None, FactRef { id: ax_id, offset: 0 })
            }
        };
        self.prefix.push(check::Entry { params, ty, body, fact: Some(entry_fact) })?;
        self.steps += hit.steps;
        self.checkpoint = None;
        self.undo = None;
        if body.is_some() {
            match resolved_op {
                None => self.recognize(id),
                Some(None) => {}
                Some(Some(op)) => {
                    if let check::fast::Op::Word(family, wop) = op {
                        self.register_word_op(id, family, wop);
                    } else {
                        self.fast.insert(id, op);
                    }
                }
            }
        }
        Ok(Some(id))
    }

    /// Record an accepted `Axiom(ty)` fact and return its `FactId`.
    fn record_axiom_fact(&mut self, limit: u32, params: u16, ty: E, sort_steps: u64) -> u64 {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, limit, MAX_ENTRY_BYTES)
            .simple(params, check::Decl::Axiom(ty));
        let id = if ok {
            insert(&scratch.bytes, &scratch.deps, sort_steps, None, None)
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        id
    }

    /// Record a freshly checked simple declaration in the process table and
    /// attach its [`FactRef`] to `prefix[id]`.
    pub(super) fn record_simple(
        &mut self,
        id: u32,
        params: u16,
        decl: check::Decl,
        sort_steps: u64,
        total_steps: u64,
    ) {
        let fact_id = match decl {
            check::Decl::Axiom(ty) => self.record_axiom_fact(id, params, ty, total_steps),
            check::Decl::Def(..) => {
                let mut scratch = std::mem::take(&mut self.fact_scratch);
                let ok = Encoder::start(self, &mut scratch, id, MAX_ENTRY_BYTES)
                    .simple(params, decl);
                let canon_op = match self.fast.get(&id).copied() {
                    None => Some(CanonOp::None),
                    Some(check::fast::Op::Mul) => Some(CanonOp::Mul),
                    Some(check::fast::Op::Pow) => Some(CanonOp::Pow),
                    Some(check::fast::Op::DivMod) => Some(CanonOp::DivMod),
                    Some(check::fast::Op::Digit) => Some(CanonOp::Digit),
                    Some(check::fast::Op::Word(family, op)) => scratch
                        .listed
                        .get(&family)
                        .map(|&family_place| CanonOp::Word { family_place, op }),
                };
                let fid = if ok {
                    insert(&scratch.bytes, &scratch.deps, total_steps, canon_op, None)
                } else {
                    fresh_id()
                };
                self.fact_scratch = scratch;
                fid
            }
            check::Decl::Theorem(ty, _) => {
                // Optionally cache small theorem proofs for live-tactic importers.
                let mut scratch = std::mem::take(&mut self.fact_scratch);
                let ok = Encoder::start(self, &mut scratch, id, MAX_THEOREM_BYTES)
                    .simple(params, decl);
                if ok {
                    let _ = insert(&scratch.bytes, &scratch.deps, total_steps, None, None);
                }
                self.fact_scratch = scratch;
                // The published entry is opaque (`body: None`), identical to `Axiom(ty)`.
                self.record_axiom_fact(id, params, ty, sort_steps)
            }
        };
        if let Some(entry) = self.prefix.get_mut(id as usize) {
            entry.fact = Some(FactRef { id: fact_id, offset: 0 });
        }
    }

    /// Try to accept an `IndBlock` or `CoIndDecl` from the process table.
    pub(super) fn try_take_over_ind(
        &mut self,
        b: &check::IndBlock,
        fuel: &mut Fuel,
    ) -> Result<Option<std::ops::Range<u32>>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let start = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, start, MAX_ENTRY_BYTES).ind(b);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let res = match found {
            Some(LookupHit { id: fact_id, steps, block: Some(template), .. })
                if fuel.remaining() >= steps =>
            {
                self.instantiate_block(start, fact_id, steps, &template, &scratch.constants, fuel)
                    .map(Some)
            }
            _ => Ok(None),
        };
        self.fact_scratch = scratch;
        res
    }

    pub(super) fn try_take_over_coind(
        &mut self,
        b: &check::CoIndDecl,
        fuel: &mut Fuel,
    ) -> Result<Option<std::ops::Range<u32>>> {
        if !self.facts_allowed() {
            return Ok(None);
        }
        let start = u32::try_from(self.prefix.len()).map_err(|_| Error::Overflow)?;
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, start, MAX_ENTRY_BYTES).coind(b);
        let found = if ok { lookup(&scratch.bytes, &scratch.deps) } else { None };
        let res = match found {
            Some(LookupHit { id: fact_id, steps, block: Some(template), .. })
                if fuel.remaining() >= steps =>
            {
                self.instantiate_block(start, fact_id, steps, &template, &scratch.constants, fuel)
                    .map(Some)
            }
            _ => Ok(None),
        };
        self.fact_scratch = scratch;
        res
    }

    fn instantiate_block(
        &mut self,
        start: u32,
        fact_id: u64,
        steps: u64,
        template: &BlockTemplate,
        constants: &[u32],
        fuel: &mut Fuel,
    ) -> Result<std::ops::Range<u32>> {
        let width = template.entries.len();
        let width_u32 = u32::try_from(width).map_err(|_| Error::Overflow)?;
        let end = start.checked_add(width_u32).ok_or(Error::Overflow)?;
        end.checked_add(1).ok_or(Error::Overflow)?;
        if !self.prefix.fits(width) {
            return Err(Error::InvalidBlock);
        }
        let charge = usize::try_from(steps).map_err(|_| Error::Fuel)?;
        // Snapshot node/level state so an allocation overflow leaves the arena untouched.
        let saved_undo = self.undo.take();
        let snap_nodes = self.nodes.len();
        let snap_levels = self.levels.len();
        let snap_offsets = self.offsets;
        let snap_args = self.args.len();
        self.undo = Some(Vec::new());
        let built = (|| -> Result<Vec<(u16, E, check::Kind)>> {
            let mut lvl_map = Vec::with_capacity(template.levels.len());
            for l in &template.levels {
                lvl_map.push(self.intern_level(l)?);
            }
            let mut node_map: Vec<E> = Vec::with_capacity(template.nodes.len());
            let mut ls_buf = Vec::new();
            for cn in &template.nodes {
                let id = match cn.tag {
                    Var => self.push(Var, [cn.operands[0], 0, 0, 0], &[])?,
                    NatLit => self.push(NatLit, [cn.operands[0], cn.operands[1], 0, 0], &[])?,
                    NatBig => {
                        let s = cn.arg_start as usize;
                        let e = s + cn.arg_len as usize;
                        self.push(NatBig, [0; 4], &template.args[s..e])?
                    }
                    Const => {
                        let cid = if cn.is_inside {
                            start + cn.operands[0]
                        } else {
                            constants[cn.operands[0] as usize]
                        };
                        let s = cn.arg_start as usize;
                        let e = s + cn.arg_len as usize;
                        ls_buf.clear();
                        ls_buf.extend(template.args[s..e].iter().map(|&li| lvl_map[li as usize].0));
                        self.push(Const, [cid, 0, 0, 0], &ls_buf)?
                    }
                    Sort | Unit | Triv | Empty | SEmpty => {
                        self.push(cn.tag, [lvl_map[cn.operands[0] as usize].0, 0, 0, 0], &[])?
                    }
                    _ => {
                        let mut row = [0; 4];
                        for (slot, &child) in row.iter_mut().zip(&cn.operands[..cn.tag.arity()]) {
                            *slot = node_map[child as usize].0;
                        }
                        self.push(cn.tag, row, &[])?
                    }
                };
                node_map.push(id);
            }
            let field = |cf: &CanonField| match cf {
                CanonField::Plain(t) => check::FieldDecl::Plain(node_map[*t as usize]),
                CanonField::Rec { member, tele, indices } => check::FieldDecl::Rec {
                    member: *member,
                    tele: tele.iter().map(|&t| node_map[t as usize]).collect(),
                    indices: indices.iter().map(|&t| node_map[t as usize]).collect(),
                },
            };
            let mut entries = Vec::with_capacity(width);
            for ce in &template.entries {
                let kind = match &ce.kind {
                    CanonKind::Ind => check::Kind::Ind,
                    &CanonKind::Struct { params, fields } => check::Kind::Struct { params, fields },
                    &CanonKind::StructProj { ctor_off, params, field } => {
                        check::Kind::StructProj { ctor: start + ctor_off, params, field }
                    }
                    CanonKind::CoInd => check::Kind::CoInd,
                    CanonKind::Ctor { rec_off, minor, fields } => check::Kind::Ctor {
                        rec: start + *rec_off,
                        minor: *minor,
                        fields: fields.iter().map(field).collect(),
                    },
                    &CanonKind::Rec { first_off, params, prefix, indices } => {
                        check::Kind::Rec { first: start + first_off, params, prefix, indices }
                    }
                    &CanonKind::Corec { params, fields } => check::Kind::Corec { params, fields },
                    CanonKind::Proj { corec_off, target, field: f, shape } => check::Kind::Proj {
                        corec: start + *corec_off,
                        target: *target,
                        field: *f,
                        shape: field(shape),
                    },
                };
                entries.push((ce.params, node_map[ce.ty as usize], kind));
            }
            Ok(entries)
        })();
        let entries = match built {
            Ok(entries) => entries,
            Err(e) => {
                let undo = self.undo.take().unwrap();
                self.reset_scratch(snap_nodes, snap_levels, snap_offsets, snap_args, undo);
                self.undo = saved_undo;
                return Err(e);
            }
        };
        fuel.charge(charge)?;
        self.steps += steps;
        self.checkpoint = None;
        self.undo = None;
        for (off, (params, ty, kind)) in entries.into_iter().enumerate() {
            let slot = start + off as u32;
            let fact = u16::try_from(off).ok().map(|offset| FactRef { id: fact_id, offset });
            self.prefix.push(check::Entry { params, ty, body: None, fact })?;
            self.kinds.insert(slot, kind);
        }
        Ok(start..end)
    }

    pub(super) fn record_ind(
        &mut self,
        b: &check::IndBlock,
        range: std::ops::Range<u32>,
        steps: u64,
    ) {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, range.start, MAX_ENTRY_BYTES).ind(b);
        let fact_id = if ok
            && let Some(template) = BlockCapture::capture(self, range.clone(), &scratch.listed)
        {
            insert(&scratch.bytes, &scratch.deps, steps, None, Some(template))
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        self.stamp_block_facts(range, fact_id);
    }

    pub(super) fn record_coind(
        &mut self,
        b: &check::CoIndDecl,
        range: std::ops::Range<u32>,
        steps: u64,
    ) {
        let mut scratch = std::mem::take(&mut self.fact_scratch);
        let ok = Encoder::start(self, &mut scratch, range.start, MAX_ENTRY_BYTES).coind(b);
        let fact_id = if ok
            && let Some(template) = BlockCapture::capture(self, range.clone(), &scratch.listed)
        {
            insert(&scratch.bytes, &scratch.deps, steps, None, Some(template))
        } else {
            fresh_id()
        };
        self.fact_scratch = scratch;
        self.stamp_block_facts(range, fact_id);
    }

    fn stamp_block_facts(&mut self, range: std::ops::Range<u32>, fact_id: u64) {
        for (off, slot) in range.enumerate() {
            if let Some(entry) = self.prefix.get_mut(slot as usize) {
                entry.fact = u16::try_from(off).ok().map(|offset| FactRef { id: fact_id, offset });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use check::{CtorDecl, Decl, FieldDecl, IndBlock, IndDecl};

    const FUEL: u64 = 100_000;

    fn unit_ind() -> IndBlock {
        IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![CtorDecl { fields: vec![], result_indices: vec![] }],
            }],
        }
    }

    #[test]
    fn distinct_identical_inductives_are_never_aliased_by_transfer() {
        // Arena 1 defines one inductive T and an identity function T -> T.
        let mut a1 = Arena::new(true);
        let b1 = unit_ind();
        let r1 = a1.add_ind(&b1, FUEL).unwrap();
        let t0 = a1.constant(r1.start, &[]).unwrap();
        let ty_same = a1.make(Pi, &[t0, t0]).unwrap();
        let v0 = a1.var(0).unwrap();
        let id_fn = a1.make(Lam, &[t0, v0]).unwrap();
        a1.add(0, Decl::Def(ty_same, id_fn), FUEL).unwrap();

        // Arena 2 defines TWO separate copies of the identical inductive T0 and T1.
        // `λ (x: T0) => x` MUST NOT be accepted at type `T0 -> T1`!
        let mut a2 = Arena::new(true);
        let b2 = unit_ind();
        let r_a = a2.add_ind(&b2, FUEL).unwrap();
        let r_b = a2.add_ind(&b2, FUEL).unwrap();
        let ta = a2.constant(r_a.start, &[]).unwrap();
        let tb = a2.constant(r_b.start, &[]).unwrap();
        let ty_diff = a2.make(Pi, &[ta, tb]).unwrap();
        let v0 = a2.var(0).unwrap();
        let bad_fn = a2.make(Lam, &[ta, v0]).unwrap();
        assert_eq!(a2.add(0, Decl::Def(ty_diff, bad_fn), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn axiom_never_authorizes_unproved_theorem_or_def() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let one = a1.make(Succ, &[zero]).unwrap();
        let eq_01 = a1.make(Id, &[nat, zero, one]).unwrap();
        // Accept `0 == 1` as an Axiom in arena 1.
        a1.add(0, Decl::Axiom(eq_01), FUEL).unwrap();

        // Arena 2 tries to prove `0 == 1` with `Refl(Nat, 0)` as a Theorem or Def — MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        let one = a2.make(Succ, &[zero]).unwrap();
        let eq_01 = a2.make(Id, &[nat, zero, one]).unwrap();
        let bad = a2.make(Refl, &[nat, zero]).unwrap();
        assert_eq!(a2.add(0, Decl::Theorem(eq_01, bad), FUEL), Err(Error::Mismatch));
        assert_eq!(a2.add(0, Decl::Def(eq_01, bad), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn axiom_vs_def_dependency_is_never_confused() {
        // Arena 1 defines `c = 0` (Def) and proves `c == 0` by `Refl(Nat, 0)`.
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let c = a1.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        let c_expr = a1.constant(c, &[]).unwrap();
        let eq = a1.make(Id, &[nat, c_expr, zero]).unwrap();
        let pf = a1.make(Refl, &[nat, zero]).unwrap();
        a1.add(0, Decl::Theorem(eq, pf), FUEL).unwrap();

        // Arena 2 declares `c : Nat` as an opaque Axiom (does not unfold to 0!).
        // Proving `c == 0` by `Refl(Nat, 0)` MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        let c = a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        let c_expr = a2.constant(c, &[]).unwrap();
        let eq = a2.make(Id, &[nat, c_expr, zero]).unwrap();
        let pf = a2.make(Refl, &[nat, zero]).unwrap();
        assert_eq!(a2.add(0, Decl::Theorem(eq, pf), FUEL), Err(Error::Mismatch));
    }

    #[test]
    fn forward_and_vacant_slots_are_still_rejected() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let c = a1.add(0, Decl::Def(nat, zero), FUEL).unwrap();
        let c_expr = a1.constant(c, &[]).unwrap();
        a1.add(0, Decl::Def(nat, c_expr), FUEL).unwrap();

        // Arena 2 leaves slot 0 vacant, publishes `c = 0` at slot 1, then opens slot 0
        // and tries to reference slot 1 (forward reference!) — MUST fail!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let zero = a2.make(Zero, &[]).unwrap();
        a2.leave(1);
        assert_eq!(a2.add(0, Decl::Def(nat, zero), FUEL), Ok(1));
        let fwd = a2.constant(1, &[]).unwrap();
        a2.open(0).unwrap();
        assert_eq!(a2.add(0, Decl::Def(nat, fwd), FUEL), Err(Error::Unknown(1)));
        a2.close().unwrap();
    }

    #[test]
    fn tight_fuel_limit_still_fails_after_another_arena_checked_it() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let zero = a1.make(Zero, &[]).unwrap();
        let ty = a1.make(Pi, &[nat, nat]).unwrap();
        let v0 = a1.var(0).unwrap();
        let body = a1.make(Lam, &[nat, v0]).unwrap();
        a1.add(0, Decl::Def(ty, body), FUEL).unwrap();
        let steps_used = a1.steps;
        assert!(steps_used > 1);

        // Arena 2 gives less fuel than `steps_used` — MUST fail with Error::Fuel!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let ty = a2.make(Pi, &[nat, nat]).unwrap();
        let v0 = a2.var(0).unwrap();
        let body = a2.make(Lam, &[nat, v0]).unwrap();
        assert_eq!(a2.add(0, Decl::Def(ty, body), 1), Err(Error::Fuel));
        // With sufficient fuel, it succeeds and reports the same step count for this call.
        let _ = zero;
        let before = a2.steps;
        assert_eq!(a2.add(0, Decl::Def(ty, body), FUEL), Ok(0));
        assert_eq!(a2.steps - before, steps_used);
    }

    #[test]
    fn nominal_block_transfer_preserves_recursor_and_gap_bounds() {
        let mut a1 = Arena::new(true);
        let nat = a1.make(Nat, &[]).unwrap();
        let b1 = IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl { fields: vec![FieldDecl::Plain(nat)], result_indices: vec![] },
                ],
            }],
        };
        let r1 = a1.add_ind(&b1, FUEL).unwrap();
        assert_eq!(r1.len(), 4);

        // Arena 2 has a vacant gap of only 2 slots — width-4 block MUST be refused!
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        a2.leave(2);
        a2.add(0, Decl::Axiom(nat), FUEL).unwrap();
        a2.open(0).unwrap();
        let b2 = IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![
                    CtorDecl { fields: vec![], result_indices: vec![] },
                    CtorDecl { fields: vec![FieldDecl::Plain(nat)], result_indices: vec![] },
                ],
            }],
        };
        assert_eq!(a2.add_ind(&b2, FUEL), Err(Error::InvalidBlock));
        a2.close().unwrap();

        // Now add it at the end of Arena 2 (shifted by 3 slots!) and verify types match.
        let r2 = a2.add_ind(&b2, FUEL).unwrap();
        assert_eq!(r2, 3..7);
        for off in 0..4u32 {
            assert!(a2.decl_type(r2.start + off).is_ok());
        }
    }

    #[test]
    fn transferred_def_preserves_shortcut_and_rejects_non_shortcut() {
        let make_mul = |db: &mut Arena| {
            let nat = db.make(Nat, &[]).unwrap();
            let zero = db.make(Zero, &[]).unwrap();
            let v0 = db.var(0).unwrap();
            let v1 = db.var(1).unwrap();
            let v2 = db.var(2).unwrap();
            let s0 = db.make(Succ, &[v0]).unwrap();
            let motive = db.make(Lam, &[nat, nat]).unwrap();
            let add_step = db.make(Lam, &[nat, s0]).unwrap();
            let add_step = db.make(Lam, &[nat, add_step]).unwrap();
            let add = db.make(ElimNat, &[motive, v0, add_step, v2]).unwrap();
            let mul_step = db.make(Lam, &[nat, add]).unwrap();
            let mul_step = db.make(Lam, &[nat, mul_step]).unwrap();
            let mul = db.make(ElimNat, &[motive, zero, mul_step, v1]).unwrap();
            let body = db.make(Lam, &[nat, mul]).unwrap();
            let body = db.make(Lam, &[nat, body]).unwrap();
            let ty = db.make(Pi, &[nat, nat]).unwrap();
            let ty = db.make(Pi, &[nat, ty]).unwrap();
            Decl::Def(ty, body)
        };
        let mut a1 = Arena::new(true);
        let d1 = make_mul(&mut a1);
        let m1 = a1.add(0, d1, FUEL).unwrap();
        assert!(a1.shortcut(m1));

        // Shift slot by 1 in Arena 2; transferred mul keeps its shortcut, and a constant fn does not.
        let mut a2 = Arena::new(true);
        let nat = a2.make(Nat, &[]).unwrap();
        let seven = a2.literal(7).unwrap();
        let ty = a2.make(Pi, &[nat, nat]).unwrap();
        let ty = a2.make(Pi, &[nat, ty]).unwrap();
        let c7 = a2.make(Lam, &[nat, seven]).unwrap();
        let c7 = a2.make(Lam, &[nat, c7]).unwrap();
        let k = a2.add(0, Decl::Def(ty, c7), FUEL).unwrap();
        assert!(!a2.shortcut(k));
        let d2 = make_mul(&mut a2);
        let m2 = a2.add(0, d2, FUEL).unwrap();
        assert_eq!(m2, 1);
        assert!(a2.shortcut(m2));
        let f = a2.constant(m2, &[]).unwrap();
        let n6 = a2.literal(6).unwrap();
        let n7 = a2.literal(7).unwrap();
        let n42 = a2.literal(42).unwrap();
        let app = a2.make(App, &[f, n6]).unwrap();
        let app = a2.make(App, &[app, n7]).unwrap();
        assert_eq!(a2.def_eq(0, app, n42, FUEL), Ok(true));
    }
}
